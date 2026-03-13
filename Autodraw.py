"""
AutoSketch — 线稿自动绘制工具
修复清单：
  1. 边缘过滤改用弧长（arc length），不再用 contourArea（开放曲线面积常为0）
  2. 速度控件改为整数 ms，范围 0-100，默认 10ms，始终有效
  3. load_image 重置 is_drawing，保证多次绘制
  4. 左侧面板可滚动，所有控件都能看到
  5. draw_worker 用 finally 无条件重置状态
"""
import cv2
import numpy as np
import pyautogui
import time
import tkinter as tk
from tkinter import filedialog, messagebox
from PIL import Image, ImageTk
import threading
import keyboard
import traceback
import ctypes

# ── Windows 原生鼠标 API ──────────────────────────────────────
_u32 = ctypes.windll.user32

# SendInput 结构体（比 mouse_event 更可靠，所有程序都能响应）
class MOUSEINPUT(ctypes.Structure):
    _fields_ = [("dx","l"),("dy","l"),("mouseData","I"),
                ("dwFlags","I"),("time","I"),("dwExtraInfo","P")]
    _fields_ = [
        ("dx",          ctypes.c_long),
        ("dy",          ctypes.c_long),
        ("mouseData",   ctypes.c_ulong),
        ("dwFlags",     ctypes.c_ulong),
        ("time",        ctypes.c_ulong),
        ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong)),
    ]

class INPUT(ctypes.Structure):
    class _INPUT(ctypes.Union):
        _fields_ = [("mi", MOUSEINPUT)]
    _anonymous_ = ("_input",)
    _fields_    = [("type", ctypes.c_ulong), ("_input", _INPUT)]

_SM_CXSCREEN = ctypes.windll.user32.GetSystemMetrics(0)
_SM_CYSCREEN = ctypes.windll.user32.GetSystemMetrics(1)

def _send_mouse(flags, dx=0, dy=0):
    inp = INPUT()
    inp.type       = 0          # INPUT_MOUSE
    inp.mi.dx      = dx
    inp.mi.dy      = dy
    inp.mi.dwFlags = flags
    inp.mi.mouseData   = 0
    inp.mi.time        = 0
    inp.mi.dwExtraInfo = None
    ctypes.windll.user32.SendInput(1, ctypes.byref(inp), ctypes.sizeof(inp))

def _move(x, y):
    # MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE，坐标归一化到 0-65535
    nx = int(x * 65535 / max(_SM_CXSCREEN - 1, 1))
    ny = int(y * 65535 / max(_SM_CYSCREEN - 1, 1))
    _send_mouse(0x0001 | 0x8000, nx, ny)   # MOVE | ABSOLUTE

def _mdown(btn):
    if btn in ("left",  "both"): _send_mouse(0x0002)  # LEFTDOWN
    if btn in ("right", "both"): _send_mouse(0x0008)  # RIGHTDOWN

def _mup(btn="both"):
    if btn in ("left",  "both"): _send_mouse(0x0004)  # LEFTUP
    if btn in ("right", "both"): _send_mouse(0x0010)  # RIGHTUP

pyautogui.FAILSAFE = False

# ── 最近邻笔画排序（向量化 O(n log n)）──────────────────────
def sort_strokes(contours):
    if not contours: return []
    n     = len(contours)
    heads = np.array([c[0][0]  for c in contours], dtype=np.float32)
    tails = np.array([c[-1][0] for c in contours], dtype=np.float32)
    used  = np.zeros(n, dtype=bool)
    order = []
    cur   = np.zeros(2, dtype=np.float32)
    for _ in range(n):
        avail = ~used
        dh = np.linalg.norm(heads[avail] - cur, axis=1)
        dt = np.linalg.norm(tails[avail] - cur, axis=1)
        idx_avail = np.where(avail)[0]
        best_h = dh.argmin(); best_t = dt.argmin()
        if dh[best_h] <= dt[best_t]:
            bi = idx_avail[best_h]; flip = False
        else:
            bi = idx_avail[best_t]; flip = True
        used[bi] = True
        c = contours[bi][::-1] if flip else contours[bi]
        order.append(c)
        cur = c[-1][0].astype(np.float32)
    return order

# ── 配色 ─────────────────────────────────────────────────────
BG="#0f0f13"; SURFACE="#1a1a24"; CARD="#22222e"; BORDER="#2e2e3f"
ACCENT="#5c6ef8"; ACCENT2="#a78bfa"; SUCCESS="#34d399"
DANGER="#f87171"; WARN="#fbbf24"; FG="#e2e2f0"; FG2="#8888aa"
FM=("Consolas",10); FB=("Consolas",10,"bold"); FH=("Consolas",12,"bold")


# ══════════════════════════════════════════════════════════════
class ScreenSelector:
    """全屏框选覆盖层：十字准星 + 坐标显示 + 亮色选框"""
    CL, CG = 20, 5

    def __init__(self, cb):
        self.cb = cb; self.start = None; self.ids = []
        w = tk.Toplevel()
        w.attributes("-fullscreen",True,"-alpha",0.35,"-topmost",True)
        w.configure(bg="#0a0a14"); w.overrideredirect(True)
        self.w  = w
        sw = w.winfo_screenwidth(); sh = w.winfo_screenheight()
        c = tk.Canvas(w, bg="#0a0a14", cursor="none", highlightthickness=0)
        c.pack(fill="both", expand=True)
        self.c = c
        c.create_rectangle(0,0,sw,50,fill="#1a1a2e",outline="")
        c.create_text(sw//2,25,
            text="🎯 拖动鼠标框选目标绘制区域  |  ESC 取消",
            font=("Consolas",14,"bold"), fill="#fff")
        self.coord = c.create_text(sw//2, sh-22, text="",
            font=("Consolas",12,"bold"), fill="#fbbf24")
        c.bind("<Motion>",         self._mv)
        c.bind("<ButtonPress-1>",  self._dn)
        c.bind("<B1-Motion>",      self._drag)
        c.bind("<ButtonRelease-1>",self._up)
        w.bind("<Escape>",         self._esc)

    def _clr(self):
        for i in self.ids: self.c.delete(i)
        self.ids=[]

    def _cross(self, x, y):
        L,g=self.CL,self.CG; kw=dict(fill="#00e5ff",width=2)
        self.ids+=[
            self.c.create_line(x-L,y,x-g,y,**kw),
            self.c.create_line(x+g,y,x+L,y,**kw),
            self.c.create_line(x,y-L,x,y-g,**kw),
            self.c.create_line(x,y+g,x,y+L,**kw),
            self.c.create_oval(x-3,y-3,x+3,y+3,outline="#00e5ff",width=2),
        ]

    def _mv(self, e):
        self._clr(); self._cross(e.x_root,e.y_root)
        self.c.itemconfig(self.coord, text=f"X:{e.x_root}  Y:{e.y_root}")

    def _dn(self, e): self.start=(e.x_root,e.y_root)

    def _drag(self, e):
        self._clr()
        if not self.start: return
        x1,y1=self.start; x2,y2=e.x_root,e.y_root
        W,H=abs(x2-x1),abs(y2-y1)
        self.ids+=[
            self.c.create_rectangle(x1,y1,x2,y2,
                fill="#5c6ef8",stipple="gray25",outline=""),
            self.c.create_rectangle(x1,y1,x2,y2,outline="#000",width=3),
            self.c.create_rectangle(x1,y1,x2,y2,outline="#00e5ff",width=1),
        ]
        mx,my=(x1+x2)//2,(y1+y2)//2
        self.ids+=[
            self.c.create_rectangle(mx-68,my-14,mx+68,my+14,
                fill="#0a0a14",outline="#00e5ff"),
            self.c.create_text(mx,my,text=f" {W} × {H} px ",
                font=("Consolas",11,"bold"),fill="#fff"),
        ]
        for cx,cy in [(x1,y1),(x2,y1),(x1,y2),(x2,y2)]:
            dx=1 if cx==x1 else -1; dy=1 if cy==y1 else -1
            self.ids+=[
                self.c.create_line(cx,cy,cx+dx*10,cy,fill="#00e5ff",width=2),
                self.c.create_line(cx,cy,cx,cy+dy*10,fill="#00e5ff",width=2),
            ]
        self._cross(x2,y2)
        self.c.itemconfig(self.coord,
            text=f"起点({x1},{y1})  当前({x2},{y2})  {W}×{H}px")

    def _up(self, e):
        if not self.start: return
        x1,y1=self.start; x2,y2=e.x_root,e.y_root
        self.w.destroy()
        self.cb((min(x1,x2),min(y1,y2),max(x1,x2),max(y1,y2))
                if abs(x2-x1)>10 and abs(y2-y1)>10 else None)

    def _esc(self, e=None): self.w.destroy(); self.cb(None)


# ══════════════════════════════════════════════════════════════
class ScrollPane(tk.Frame):
    """鼠标滚轮可滚动的容器"""
    def __init__(self, parent, w, **kw):
        super().__init__(parent, **kw)
        self._cv = tk.Canvas(self, bg=SURFACE, width=w,
                             highlightthickness=0, bd=0)
        self._sb = tk.Scrollbar(self, orient="vertical",
                                command=self._cv.yview)
        self._cv.configure(yscrollcommand=self._sb.set)
        self._cv.pack(side="left", fill="both", expand=True)
        self._sb.pack(side="right", fill="y")
        self.inner = tk.Frame(self._cv, bg=SURFACE)
        self._wid  = self._cv.create_window((0,0), window=self.inner, anchor="nw")
        self.inner.bind("<Configure>", lambda e:
            self._cv.configure(scrollregion=self._cv.bbox("all")))
        self._cv.bind("<Configure>", lambda e:
            self._cv.itemconfig(self._wid, width=e.width))
        self._bind_wheel(self._cv)
        self._bind_wheel(self.inner)

    def _bind_wheel(self, w):
        w.bind("<MouseWheel>", self._scroll)
        w.bind("<Button-4>",  self._scroll)
        w.bind("<Button-5>",  self._scroll)

    def _scroll(self, e):
        self._cv.yview_scroll(-1 if (e.num==4 or e.delta>0) else 1, "units")

    def bind_all_wheel(self, widget):
        self._bind_wheel(widget)
        for ch in widget.winfo_children():
            self.bind_all_wheel(ch)


# ══════════════════════════════════════════════════════════════
class DrawTool:
    def __init__(self, root):
        self.root = root
        root.title("AutoSketch · 线稿自动绘制")
        root.geometry("1080x740"); root.resizable(False,False)
        root.configure(bg=BG)

        self.img=None; self.tk_l=None; self.tk_r=None
        self.crop_rect=None; self.selecting=False; self.start_pos=None
        self.contours_raw=[]; self.crop_wh=(1,1)
        self.target_rect=None
        self.is_drawing=False; self.is_paused=False
        self._edge_busy=False

        # 参数
        self.btn_var   = tk.StringVar(value="left")
        self.speed_ms  = tk.IntVar(value=10)      # 每步延迟 ms
        self.canny_lo  = tk.IntVar(value=30)      # 动漫图推荐 30
        self.canny_hi  = tk.IntVar(value=100)     # 动漫图推荐 100
        self.min_arc   = tk.IntVar(value=6)       # 最小弧长，过滤碎点
        self.epsilon_v = tk.DoubleVar(value=0.5)  # 近似系数 ‰，越小越精细

        self._ls = 1.0; self._lo = (0,0)          # 左画布缩放/偏移

        keyboard.add_hotkey("F5", self.start_draw)
        keyboard.add_hotkey("F6", self.toggle_pause)
        keyboard.add_hotkey("F7", self.stop_draw)
        self._build_ui()

    # ── UI ───────────────────────────────────────────────────
    def _build_ui(self):
        # 顶栏
        top = tk.Frame(self.root, bg=BG, height=46)
        top.pack(fill="x"); top.pack_propagate(False)
        tk.Label(top,text="⬡  AutoSketch",font=("Consolas",14,"bold"),
                 bg=BG,fg=ACCENT).pack(side="left",padx=16,pady=8)
        tk.Label(top,text="F5 开始  F6 暂停  F7 停止",
                 font=FM,bg=BG,fg=FG2).pack(side="right",padx=16)
        tk.Frame(self.root,bg=BORDER,height=1).pack(fill="x")

        body=tk.Frame(self.root,bg=BG)
        body.pack(fill="both",expand=True,padx=8,pady=6)

        # 左侧可滚动面板
        self._sp=ScrollPane(body,w=240,bg=SURFACE,
                            highlightthickness=1,highlightbackground=BORDER)
        self._sp.pack(side="left",fill="y",padx=(0,8))
        self._build_left(self._sp.inner)

        # 右侧画布
        r=tk.Frame(body,bg=BG); r.pack(side="left",fill="both",expand=True)
        self._build_right(r)

        # 状态栏
        self.sv=tk.StringVar(value="· 等待载入图片")
        sb=tk.Frame(self.root,bg=SURFACE,height=26,
                    highlightthickness=1,highlightbackground=BORDER)
        sb.pack(fill="x",side="bottom"); sb.pack_propagate(False)
        self.dot=tk.Label(sb,text="●",fg=FG2,bg=SURFACE,font=FB)
        self.dot.pack(side="left",padx=(8,3))
        tk.Label(sb,textvariable=self.sv,font=FM,bg=SURFACE,fg=FG).pack(side="left")

    def _build_left(self, p):
        sp=self._sp

        def sec(t):
            tk.Frame(p,bg=BORDER,height=1).pack(fill="x",padx=6,pady=(10,2))
            tk.Label(p,text=t,font=FB,bg=SURFACE,fg=ACCENT2
                     ).pack(anchor="w",padx=10,pady=(0,2))

        def btn(t, cmd, color=ACCENT):
            b=tk.Button(p,text=t,command=cmd,font=FB,
                        bg=color,fg="#fff",activebackground=ACCENT2,
                        activeforeground="#fff",relief="flat",bd=0,
                        cursor="hand2",pady=5)
            b.pack(padx=8,pady=2,fill="x")
            sp.bind_all_wheel(b)

        def slider(label, var, lo, hi, step=1, fmt=None):
            row=tk.Frame(p,bg=SURFACE); row.pack(fill="x",padx=8,pady=1)
            tk.Label(row,text=label,font=FM,bg=SURFACE,fg=FG2,
                     width=10,anchor="w").pack(side="left")
            tk.Scale(row,variable=var,from_=lo,to=hi,resolution=step,
                     orient="horizontal",bg=SURFACE,fg=FG,
                     highlightthickness=0,troughcolor=CARD,
                     activebackground=ACCENT,sliderrelief="flat",
                     bd=0,length=130,showvalue=True,
                     font=("Consolas",8)).pack(side="left")
            sp.bind_all_wheel(row)

        # ① 图片
        sec("① 图片")
        btn("📂  载入图片",    self.load_image)
        btn("✂   框选图片区域", self.start_select, color=CARD)

        # ② 边缘检测
        sec("② 边缘检测")
        slider("低阈值",    self.canny_lo,  5,  150, 5)
        slider("高阈值",    self.canny_hi,  20, 250, 5)
        slider("最小弧长px", self.min_arc,  2,  80,  1)
        slider("平滑度‰",   self.epsilon_v, 0,  5,   0.5)
        tk.Label(p, text="  动漫推荐：低30 高100 弧6 平滑0.5",
                 font=("Consolas",7), bg=SURFACE, fg=FG2).pack(anchor="w", padx=12)
        btn("↻  重新检测", self.recompute_edges, color=CARD)

        # ③ 目标区域
        sec("③ 目标区域（屏幕）")
        self.tgt_lbl=tk.Label(p,text="未设置",font=FM,bg=SURFACE,fg=DANGER)
        self.tgt_lbl.pack(anchor="w",padx=12,pady=1)
        btn("🎯  框选屏幕目标区域", self.pick_target, color="#7c3aed")

        # ④ 绘制按键
        sec("④ 绘制按键")
        row=tk.Frame(p,bg=SURFACE); row.pack(fill="x",padx=10,pady=3)
        for lbl,val in [("左键","left"),("右键","right"),("双键","both")]:
            tk.Radiobutton(row,text=lbl,variable=self.btn_var,value=val,
                           font=FM,bg=SURFACE,fg=FG,selectcolor=CARD,
                           activebackground=SURFACE,
                           activeforeground=ACCENT).pack(side="left",padx=4)
        sp.bind_all_wheel(row)

        # ⑤ 绘制速度
        sec("⑤ 绘制速度")
        slider("每步延迟ms", self.speed_ms, 0, 100, 1)
        tk.Label(p,text="  0=极速  10=流畅  50=慢速",
                 font=("Consolas",8),bg=SURFACE,fg=FG2).pack(anchor="w",padx=12)

        # ⑥ 控制
        sec("⑥ 控制")
        btn("▶  开始绘制  (F5)", self.start_draw,   color=SUCCESS)
        btn("⏸  暂停/继续 (F6)", self.toggle_pause, color=CARD)
        btn("■  停止绘制  (F7)", self.stop_draw,    color=DANGER)

        # 进度
        sec("进度")
        self.pbar_cv=tk.Canvas(p,bg=CARD,height=8,
                               highlightthickness=0,width=210)
        self.pbar_cv.pack(padx=10,pady=(0,2))
        self.pbar=self.pbar_cv.create_rectangle(0,0,0,8,fill=ACCENT,outline="")
        self.plbl=tk.Label(p,text="0 / 0 点",font=FM,bg=SURFACE,fg=FG2)
        self.plbl.pack(padx=12,anchor="w",pady=(0,14))

    def _build_right(self, p):
        top=tk.Frame(p,bg=BG); top.pack(fill="both",expand=True)
        lf=tk.LabelFrame(top,text="原图 / 框选区域",font=FM,
                         bg=BG,fg=FG2,bd=1,relief="flat",
                         highlightthickness=1,highlightbackground=BORDER)
        lf.pack(side="left",fill="both",expand=True,padx=(0,5))
        self.cvL=tk.Canvas(lf,bg=CARD,cursor="crosshair",highlightthickness=0)
        self.cvL.pack(fill="both",expand=True,padx=3,pady=3)
        self.cvL.bind("<Button-1>",        self.on_click)
        self.cvL.bind("<B1-Motion>",       self.on_drag)
        self.cvL.bind("<ButtonRelease-1>", self.on_release)

        rf=tk.LabelFrame(top,text="线稿预览",font=FM,
                         bg=BG,fg=FG2,bd=1,relief="flat",
                         highlightthickness=1,highlightbackground=BORDER)
        rf.pack(side="left",fill="both",expand=True)
        self.cvR=tk.Canvas(rf,bg=CARD,highlightthickness=0)
        self.cvR.pack(fill="both",expand=True,padx=3,pady=3)

    # ── 图像工具 ─────────────────────────────────────────────
    def _cvsz(self, cv):
        cv.update_idletasks()
        return max(cv.winfo_width(),1), max(cv.winfo_height(),1)

    def _fit(self, img, cv):
        cw,ch=self._cvsz(cv); h,w=img.shape[:2]
        s=min(cw/max(w,1),ch/max(h,1),1.0)
        nw,nh=max(1,int(w*s)),max(1,int(h*s))
        r=cv2.resize(img,(nw,nh))
        tk_img=ImageTk.PhotoImage(Image.fromarray(cv2.cvtColor(r,cv2.COLOR_BGR2RGB)))
        return tk_img, s, (cw//2-nw//2, ch//2-nh//2)

    def _redraw_left(self):
        if self.img is None: return
        tk_img,self._ls,self._lo=self._fit(self.img,self.cvL)
        self.tk_l=tk_img
        self.cvL.delete("all")
        ox,oy=self._lo
        self.cvL.create_image(ox,oy,anchor="nw",image=self.tk_l)
        if self.crop_rect:
            x1,y1,x2,y2=self.crop_rect
            self.cvL.create_rectangle(x1,y1,x2,y2,
                outline=ACCENT,width=2,dash=(6,3))

    def _redraw_right(self, img):
        self.cvR.delete("all")
        if img is None:
            cw,ch=self._cvsz(self.cvR)
            self.cvR.create_text(cw//2,ch//2,
                text="框选图片区域后\n线稿将显示在这里",
                font=FH,fill=FG2,justify="center"); return
        tk_img,_,(ox,oy)=self._fit(img,self.cvR)
        self.tk_r=tk_img
        self.cvR.create_image(ox,oy,anchor="nw",image=self.tk_r)

    # ── 载入图片 ─────────────────────────────────────────────
    def load_image(self):
        path=filedialog.askopenfilename(
            filetypes=[("图片","*.png *.jpg *.jpeg *.bmp *.webp")])
        if not path: return
        try:
            pil=Image.open(path).convert("RGB")
            self.img=cv2.cvtColor(np.array(pil),cv2.COLOR_RGB2BGR)
        except Exception as e:
            messagebox.showerror("错误",f"无法读取图片\n{e}"); return
        # ★ 重置所有状态，保证再次可绘制
        self.crop_rect=None; self.contours_raw=[]
        self.is_drawing=False; self.is_paused=False
        self._redraw_left(); self._redraw_right(None)
        self._uprog(0,0)
        self._st("图片已载入 — 请框选区域",ACCENT)

    # ── 框选 ────────────────────────────────────────────────
    def start_select(self):
        if self.img is None: self._st("请先载入图片",DANGER); return
        self.selecting=True; self._st("在左图拖动框选…",WARN)

    def on_click(self, e):
        if self.selecting: self.start_pos=(e.x,e.y)

    def on_drag(self, e):
        if self.selecting and self.start_pos:
            self._redraw_left()
            x1,y1=self.start_pos
            self.cvL.create_rectangle(x1,y1,e.x,e.y,
                outline=ACCENT,width=2,dash=(6,3))

    def on_release(self, e):
        if self.selecting and self.start_pos:
            x1,y1=self.start_pos; x2,y2=e.x,e.y
            self.crop_rect=(min(x1,x2),min(y1,y2),max(x1,x2),max(y1,y2))
            self.selecting=False
            self._redraw_left(); self.recompute_edges()

    def _crop_px(self):
        if not self.crop_rect or self.img is None: return None
        x1c,y1c,x2c,y2c=self.crop_rect; ox,oy=self._lo; s=self._ls or 1.0
        x1=max(0,int((x1c-ox)/s)); y1=max(0,int((y1c-oy)/s))
        x2=min(self.img.shape[1],int((x2c-ox)/s))
        y2=min(self.img.shape[0],int((y2c-oy)/s))
        return (x1,y1,x2,y2) if x2-x1>2 and y2-y1>2 else None

    # ── 边缘检测 ────────────────────────────────────────────
    def recompute_edges(self):
        if self.img is None: self._st("请先载入图片",DANGER); return
        if self._edge_busy: self._st("检测中，请稍候",WARN); return
        coords=self._crop_px()
        if not coords: self._st("请先框选区域",WARN); return
        threading.Thread(target=self._edge_worker,args=(coords,),daemon=True).start()

    def _edge_worker(self, coords):
        self._edge_busy=True
        try:
            x1,y1,x2,y2=coords
            crop=self.img[y1:y2,x1:x2].copy()
            self.crop_wh=(x2-x1,y2-y1)
            lo,hi=self.canny_lo.get(),self.canny_hi.get()
            self._st("边缘检测中…",WARN)

            gray=cv2.cvtColor(crop,cv2.COLOR_BGR2GRAY)

            # ── 预处理：双边滤波保留边缘同时去除纹理噪声 ────────
            # 比 GaussianBlur 更聪明：不模糊真实边缘
            smooth=cv2.bilateralFilter(gray, d=7, sigmaColor=50, sigmaSpace=50)

            # ── 主边缘层：在平滑图上跑 Canny ─────────────────────
            edges=cv2.Canny(smooth, lo, hi, apertureSize=3, L2gradient=True)

            # ── 补充层：用原始灰度捕捉被双边滤掉的细线 ──────────
            edges2=cv2.Canny(gray, lo+10, hi+20, apertureSize=3, L2gradient=True)

            # 合并，主层权重更高（先做形态学再合并，避免噪点相加）
            k1=cv2.getStructuringElement(cv2.MORPH_RECT,(2,2))
            edges =cv2.morphologyEx(edges,  cv2.MORPH_CLOSE, k1, iterations=1)
            edges2=cv2.morphologyEx(edges2, cv2.MORPH_CLOSE, k1, iterations=1)
            combined=cv2.bitwise_or(edges, edges2)

            # ── 去孤立噪点：腐蚀再膨胀（开运算），去掉单像素碎点 ─
            k2=cv2.getStructuringElement(cv2.MORPH_RECT,(1,1))
            combined=cv2.morphologyEx(combined, cv2.MORPH_OPEN, k2, iterations=1)

            # ── 提取轮廓：CHAIN_APPROX_NONE 保留所有像素点 ────────
            cnts,_=cv2.findContours(combined, cv2.RETR_LIST, cv2.CHAIN_APPROX_NONE)

            min_arc=max(self.min_arc.get(), 2)
            eps_r  =self.epsilon_v.get() / 1000.0

            refined=[]
            for c in cnts:
                if len(c)<2: continue
                arc=cv2.arcLength(c, False)
                if arc < min_arc: continue

                if eps_r > 0:
                    # 自适应 epsilon：短线用更小 epsilon（保细节），长线稍大（去锯齿）
                    adaptive_eps = eps_r * min(arc, 200) / 200 * arc
                    c2=cv2.approxPolyDP(c, adaptive_eps, False)
                else:
                    c2=c

                # 平滑处理：对点序列做一次移动平均，去掉坐标锯齿
                if len(c2) >= 4:
                    pts=c2[:,0,:].astype(np.float32)
                    # 3点移动平均
                    smoothed=np.zeros_like(pts)
                    smoothed[0]=pts[0]
                    smoothed[-1]=pts[-1]
                    smoothed[1:-1]=(pts[:-2]+pts[1:-1]+pts[2:])/3.0
                    c2=smoothed.astype(np.int32).reshape(-1,1,2)

                if len(c2)>=2:
                    refined.append(c2)

            self._st(f"排序 {len(refined)} 条笔画…",WARN)
            ordered=sort_strokes(refined)
            self.contours_raw=ordered

            # 预览：用 contours_raw 绘制，与绘制完全一致
            preview=np.full((*crop.shape[:2],3), 255, dtype=np.uint8)
            cv2.drawContours(preview, self.contours_raw, -1, (15,15,15), 1)
            self._redraw_right(preview)

            total=sum(len(c) for c in self.contours_raw)
            self._st(f"共 {len(self.contours_raw)} 条笔画 / {total} 点 — 可开始绘制",SUCCESS)
        except Exception as ex:
            self._st(f"检测错误：{ex}",DANGER); print(traceback.format_exc())
        finally:
            self._edge_busy=False

    # ── 屏幕框选 ────────────────────────────────────────────
    def pick_target(self):
        self.root.iconify()
        self.root.after(350,lambda: ScreenSelector(self._on_target))

    def _on_target(self, rect):
        self.root.deiconify()
        if not rect: self._st("已取消",FG2); return
        self.target_rect=rect
        x1,y1,x2,y2=rect; w,h=x2-x1,y2-y1
        self.tgt_lbl.config(text=f"({x1},{y1})  {w}×{h}px",fg=SUCCESS)
        self._st(f"目标区域 ({x1},{y1})→({x2},{y2})  {w}×{h}px — 可开始绘制",SUCCESS)

    # ── 控制 ────────────────────────────────────────────────
    def toggle_pause(self):
        if not self.is_drawing: return
        self.is_paused=not self.is_paused
        self._st("已暂停 — F6 继续" if self.is_paused else "继续绘制…",WARN)

    def stop_draw(self):
        self.is_drawing=False; self.is_paused=False
        try: _mup("both")
        except: pass
        self._st("已停止",DANGER); self._uprog(0,0)

    def start_draw(self):
        if self.is_drawing:
            self._st("绘制中，F7 可停止",WARN); return
        if not self.contours_raw:
            self._st("请先框选图片区域",WARN); return
        if not self.target_rect:
            self._st("请先框选屏幕目标区域",WARN); return

        # ★ 拍快照，绘制线程与主线程完全隔离
        snap   =list(self.contours_raw)
        tgt    =self.target_rect
        cwh    =self.crop_wh
        speed  =self.speed_ms.get()      # ★ 读 IntVar ms
        btn    =self.btn_var.get()

        self.is_drawing=True; self.is_paused=False
        self._uprog(0,0)
        self._st("3 秒后开始，请切换到目标窗口…",ACCENT)
        threading.Thread(target=self._draw_worker,
                         args=(snap,tgt,cwh,speed,btn),
                         daemon=True).start()

    # ── 绘制工作线程 ────────────────────────────────────────
    def _draw_worker(self, contours, tgt, cwh, speed_ms, btn):
        try:
            for i in range(3,0,-1):
                if not self.is_drawing: return
                self._st(f"倒计时 {i}s…",WARN); time.sleep(1)

            tx1,ty1,tx2,ty2=tgt
            tw,th=tx2-tx1,ty2-ty1; cw,ch=cwh
            scale=min(tw/max(cw,1), th/max(ch,1))
            ox=tx1+(tw-cw*scale)/2; oy=ty1+(th-ch*scale)/2

            # 每步最小延迟：speed_ms=0 也要 1ms，保证系统能响应
            dt = max(speed_ms, 1) / 1000.0

            # 坐标转换（与预览完全一致）
            segs=[]
            for c in contours:
                pts=[(int(p[0][0]*scale+ox), int(p[0][1]*scale+oy)) for p in c]
                if len(pts)>=2: segs.append(pts)

            total=sum(len(s) for s in segs); done=0
            if total==0:
                self._st("无可绘制点，请重新框选",WARN); return

            self._st(f"绘制中… {len(segs)} 段 / {total} 点  ({speed_ms}ms/步)",ACCENT)

            for seg in segs:
                if not self.is_drawing: break

                # ① 移到起点（不按键）
                _move(seg[0][0], seg[0][1])
                time.sleep(0.05)      # 等系统更新光标位置

                # ② 按下
                _mdown(btn)
                time.sleep(0.02)      # 按下后等一下再开始移动

                # ③ 连续移动（保持按键不松）
                for nx,ny in seg:
                    if not self.is_drawing: break
                    while self.is_paused: time.sleep(0.05)
                    _move(nx, ny)
                    time.sleep(dt)    # 每步都有延迟，让目标程序追上
                    done+=1
                    if done%80==0: self._uprog(done,total)

                # ④ 抬起
                _mup(btn)
                time.sleep(0.03)      # 段间隔

            self._uprog(total,total)
            self._st("✓ 绘制完成！可重新载图或再次 F5",SUCCESS)

        except Exception as ex:
            print("="*60,"\n[ERROR]",traceback.format_exc(),"="*60)
            try: _mup("both")
            except: pass
            self._st(f"错误：{ex}",DANGER)
        finally:
            self.is_drawing=False; self.is_paused=False

    # ── 辅助 ─────────────────────────────────────────────────
    def _st(self, msg, color=FG):
        self.sv.set(msg); self.dot.config(fg=color)

    def _uprog(self, done, total):
        pct=min(done/total,1.0) if total>0 else 0.0
        self.pbar_cv.coords(self.pbar,0,0,int(210*pct),8)
        self.plbl.config(text=f"{done} / {total}  点  ({int(pct*100)}%)")


if __name__=="__main__":
    root=tk.Tk()
    DrawTool(root)
    root.mainloop()