import customtkinter as ctk
import sys
import threading
import datetime
import calendar
import os
import io
import gc
import time
import re
import json
import multiprocessing
from tkinter import filedialog
import tkinter as tk
import tkinter.font as tkfont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.utils import ImageReader
import fitz as pymupdf
import tempfile

if getattr(sys, 'frozen', False):
    os.chdir(sys._MEIPASS)

try:
    from PIL import Image, ImageTk, ImageDraw, ImageFont, ImageOps, ImageChops
except ImportError:
    pass

# --- THEME SETUP ---
ctk.set_appearance_mode("Light")
ctk.set_default_color_theme("blue")

# --- MODERN DESKTOP UI DESIGN SYSTEM ---
# UI-only styling helpers. These do not participate in planner generation.
UI_FONT_FAMILY = "Segoe UI"

# Cover & Colors section: both cover layouts (Full Banners / Boxed Labels)
# use Montserrat SemiBold only, everywhere else in the app keeps UI_FONT_FAMILY.
COVER_FONT_FAMILY = "Montserrat SemiBold"


def _register_cover_font_for_tk():
    """Best-effort, install-free registration of Montserrat SemiBold so Tk/CTk
    widgets in the Covers & Colors preview can render it. Falls back silently
    (the UI font is used instead) if the .ttf can't be found or loaded."""
    try:
        base_dir = os.path.dirname(os.path.abspath(__file__))
        ttf_path = os.path.join(base_dir, "Montserrat-SemiBold.ttf")
        if not os.path.exists(ttf_path):
            return
        if sys.platform.startswith("win"):
            import ctypes
            FR_PRIVATE = 0x10
            ctypes.windll.gdi32.AddFontResourceExW(str(ttf_path), FR_PRIVATE, 0)
        elif sys.platform == "darwin":
            try:
                import importlib
                CoreText = importlib.import_module("CoreText")
                Foundation = importlib.import_module("Foundation")
                url = Foundation.NSURL.fileURLWithPath_(ttf_path)
                CoreText.CTFontManagerRegisterFontsForURL(
                    url, CoreText.kCTFontManagerScopeProcess, None
                )
            except Exception:
                pass
        # On Linux this relies on Montserrat SemiBold already being installed;
        # there is no reliable install-free private-load API to fall back to.
    except Exception:
        pass


_register_cover_font_for_tk()

def ui_font(**kwargs):
    kwargs.setdefault("family", UI_FONT_FAMILY)
    return ctk.CTkFont(**kwargs)

# Consistent visual defaults for the desktop UI. Explicit values already present
# in the application always win, so behavior and control configuration remain intact.
def _ui_factory(widget_cls, **defaults):
    def _factory(*args, **kwargs):
        for key, value in defaults.items():
            kwargs.setdefault(key, value)
        return widget_cls(*args, **kwargs)
    return _factory

ctk.CTkButton = _ui_factory(
    ctk.CTkButton, corner_radius=3, height=34,
    font=(UI_FONT_FAMILY, 12), border_width=0
)
ctk.CTkEntry = _ui_factory(
    ctk.CTkEntry, height=34, corner_radius=3,
    border_width=1, border_color="#C5CAD3",
    fg_color="#FFFFFF"
)
ctk.CTkOptionMenu = _ui_factory(
    ctk.CTkOptionMenu, height=34, corner_radius=8,
    fg_color="#FFFFFF", button_color="#FFFFFF",
    button_hover_color="#F3F4F6", text_color="#111827",
    dropdown_fg_color="#FFFFFF", dropdown_hover_color="#EFF6FF",
    dropdown_text_color="#111827"
)
ctk.CTkSegmentedButton = _ui_factory(
    ctk.CTkSegmentedButton, height=32, corner_radius=3,
    selected_color="#5B87B0", selected_hover_color="#4E789E",
    unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8",
    text_color="#1A2B3C",
    border_width=1, fg_color="#E2E6EC"
)
ctk.CTkSwitch = _ui_factory(
    ctk.CTkSwitch, progress_color="#2F5F86",
    button_color="#D1D5DB", button_hover_color="#9CA3AF"
)
ctk.CTkProgressBar = _ui_factory(
    ctk.CTkProgressBar, height=6, corner_radius=2,
    progress_color="#2F5F86"
)


# --- Modern select (title + subtitle rows, solid chevron, no CTk arrow speckles) ---
class ModernSelect(ctk.CTkFrame):
    """Modern dropdown — list matches closed-field width; compact rows."""

    def __init__(self, master, items, command=None, variable=None, height=34, **kwargs):
        super().__init__(master, fg_color="transparent", **kwargs)
        self._command = command
        self._variable = variable
        self._items = []
        for it in items:
            if isinstance(it, dict):
                self._items.append({
                    "value": it.get("value", it.get("label")),
                    "label": it.get("label", str(it.get("value", ""))),
                    "subtitle": it.get("subtitle") or None,
                })
            else:
                self._items.append({"value": it, "label": str(it), "subtitle": None})
        self._value = self._items[0]["value"] if self._items else ""
        self._popup = None
        self._shade = None
        self._outside_click_root = None
        self._outside_click_id = None
        self._focusout_root = None
        self._focusout_id = None
        self._focusout_after_id = None
        self._escape_root = None
        self._escape_id = None

        self._field = ctk.CTkFrame(
            self, fg_color="#FFFFFF", corner_radius=4, height=height,
            border_width=1, border_color="#D0D5DD")
        self._field.pack(fill="x")
        self._field.pack_propagate(False)

        inner = ctk.CTkFrame(self._field, fg_color="transparent")
        inner.pack(fill="both", expand=True, padx=(12, 6), pady=0)

        self._label = ctk.CTkLabel(
            inner, text=self._items[0]["label"] if self._items else "",
            font=(UI_FONT_FAMILY, 13), text_color="#1A2B3C", anchor="w")
        self._label.pack(side="left", fill="x", expand=True)

        self._arrow = ctk.CTkLabel(
            inner, text="▾", font=(UI_FONT_FAMILY, 16),
            text_color="#111827", width=22, anchor="center")
        self._arrow.pack(side="right", padx=(4, 2))

        # Bind once on the field and mirror to children; handlers return "break"
        # so a single click cannot fire open+close on nested widgets.
        self._open_guard_until = 0.0
        for w in (self._field, inner, self._label, self._arrow):
            w.bind("<Button-1>", self._toggle)
            try:
                w.configure(cursor="hand2")
            except Exception:
                pass
        self._field.bind("<Enter>", lambda e: self._field.configure(border_color="#9CA3AF"))
        self._field.bind("<Leave>", lambda e: self._field.configure(border_color="#D0D5DD"))

        if variable is not None:
            try:
                self.set(variable.get())
                variable.trace_add("write", lambda *_: self._on_var_write())
            except Exception:
                pass

        # If this widget is torn down (e.g. its parent page/frame is rebuilt)
        # while its dropdown popup/shade is open, those are separate
        # Toplevels parented to the root window, not to this frame — so they
        # would otherwise survive and stay on top, invisibly blocking clicks
        # wherever they were positioned. Close them whenever we go away.
        self.bind("<Destroy>", self._on_self_destroy, add="+")

    def _on_self_destroy(self, event=None):
        # Only react to the ModernSelect frame's own destruction, not any
        # child widget's (CTkFrame propagates <Destroy> from children too).
        if event is not None and event.widget is not self:
            return
        self._close()

    def _on_var_write(self):
        if self._variable is None:
            return
        try:
            self.set(self._variable.get())
        except Exception:
            pass

    def get(self):
        return self._value

    def set(self, value):
        for it in self._items:
            if it["value"] == value or it["label"] == value:
                self._value = it["value"]
                self._label.configure(text=it["label"])
                return
        self._value = value
        self._label.configure(text=str(value) if value is not None else "")

    def configure(self, **kwargs):
        if "values" in kwargs:
            vals = kwargs.pop("values")
            self._items = []
            for it in vals:
                if isinstance(it, dict):
                    self._items.append({
                        "value": it.get("value", it.get("label")),
                        "label": it.get("label", str(it.get("value", ""))),
                        "subtitle": it.get("subtitle") or None,
                    })
                else:
                    self._items.append({"value": it, "label": str(it), "subtitle": None})
            self.set(self._value)
        if "command" in kwargs:
            self._command = kwargs.pop("command")
        if "variable" in kwargs:
            self._variable = kwargs.pop("variable")
            if self._variable is not None:
                try:
                    self.set(self._variable.get())
                    if id(self._variable) not in getattr(self, "_traced_var_ids", set()):
                        if not hasattr(self, "_traced_var_ids"):
                            self._traced_var_ids = set()
                        self._variable.trace_add("write", lambda *_: self._on_var_write())
                        self._traced_var_ids.add(id(self._variable))
                except Exception:
                    pass
        if kwargs:
            super().configure(**kwargs)

    def _toggle(self, event=None):
        """Open or close on a single click. Return break so nested binds do not re-fire."""
        import time as _time
        now = _time.time()
        if now < getattr(self, "_open_guard_until", 0):
            return "break"
        try:
            open_now = self._popup is not None and self._popup.winfo_exists()
        except Exception:
            open_now = False
        if open_now:
            self._close()
        else:
            self._open()
        return "break"

    def _close(self):
        # Release any pointer grab left over from the popup, if any (safety
        # net only - the popup is no longer grabbed during normal use).
        if self._popup is not None:
            try:
                self._popup.grab_release()
            except Exception:
                pass
        if self._outside_click_root is not None and self._outside_click_id is not None:
            try:
                self._outside_click_root.unbind("<Button-1>", self._outside_click_id)
            except Exception:
                pass
            self._outside_click_root = None
            self._outside_click_id = None
        if self._focusout_root is not None and self._focusout_id is not None:
            try:
                self._focusout_root.unbind("<FocusOut>", self._focusout_id)
            except Exception:
                pass
            self._focusout_root = None
            self._focusout_id = None
        if self._focusout_after_id is not None:
            try:
                self.winfo_toplevel().after_cancel(self._focusout_after_id)
            except Exception:
                pass
            self._focusout_after_id = None
        if self._escape_root is not None and self._escape_id is not None:
            try:
                self._escape_root.unbind("<Escape>", self._escape_id)
            except Exception:
                pass
            self._escape_root = None
            self._escape_id = None
        if self._popup is not None:
            try:
                self._popup.destroy()
            except Exception:
                pass
            self._popup = None

    def _open(self):
        import time as _time
        self._close()
        # Ignore the rest of the opening click so it cannot dismiss via shade
        self._open_guard_until = _time.time() + 0.20
        self.update_idletasks()

        try:
            root_w = max(self.winfo_toplevel().winfo_width(), 400)
        except Exception:
            root_w = 2000
        fw = min(max(int(self._field.winfo_width()), 120), root_w)
        fh = min(max(int(self._field.winfo_height()), 18), 120)
        fx = int(self._field.winfo_rootx())
        fy = int(self._field.winfo_rooty() + fh + 2)

        root = self.winfo_toplevel()

        # --- Outside-click detection (toplevel-level binding, not an overlay
        # window) ---
        # This used to be an "invisible" black Toplevel covering the whole
        # app window, made invisible via the -alpha window attribute set to
        # 0.01. That attribute is not reliably supported on Linux window
        # managers (many ignore per-window alpha without a compositor
        # running), so the "invisible" shade rendered as a solid opaque
        # black rectangle over the whole app whenever a dropdown was open.
        # Binding directly on the toplevel instead needs no transparency at
        # all: Button-1 clicks on any descendant widget also reach the
        # toplevel's own binding (it's part of every widget's default
        # bindtag chain), firing *after* the click's own widget-level
        # handling (e.g. row selection, or the field's open/close toggle),
        # so it only needs to close the dropdown for genuine outside clicks.
        def _outside_click(event=None):
            import time as _time
            if _time.time() < getattr(self, "_open_guard_until", 0):
                return
            if self._popup is None:
                return
            w = getattr(event, "widget", None)
            try:
                # Click landed inside the popup itself (row hover/selection
                # already handled it at the widget level) - leave it alone.
                if w is not None and str(w).startswith(str(self._popup)):
                    return
            except Exception:
                pass
            try:
                # Click on the field/trigger itself - _toggle already
                # handles open/close for that.
                if w is self._field or (w is not None and str(w).startswith(str(self._field))):
                    return
            except Exception:
                pass
            self._close()

        self._outside_click_id = root.bind("<Button-1>", _outside_click, add="+")
        self._outside_click_root = root

        def _on_focus_out(event=None):
            self._focusout_after_id = root.after(150, _check_focus_out)

        def _check_focus_out():
            self._focusout_after_id = None
            # root.focus_get() returns the currently-focused widget anywhere
            # in THIS application (including the popup/shade Toplevels, since
            # they belong to the same Tk interpreter) or None if a different
            # application now has OS-level focus. Opening the popup itself
            # moves focus from root to the popup and fires a same-app
            # FocusOut, which must NOT close the dropdown - only a genuine
            # switch to another application should.
            try:
                still_focused_in_app = root.focus_get() is not None
            except Exception:
                still_focused_in_app = True
            if not still_focused_in_app:
                self._close()

        self._focusout_id = root.bind("<FocusOut>", _on_focus_out, add="+")
        self._focusout_root = root

        # --- Popup list ---
        # Override-redirect Toplevels are unreliable for mouse clicks on
        # macOS Aqua/Cocoa Tk. Use an in-window Frame instead.
        pop = tk.Frame(root, bg="#D0D5DD", highlightthickness=0)
        self._popup = pop

        body = tk.Frame(pop, bg="#FFFFFF", width=fw - 2)
        body.pack(padx=1, pady=1)
        body.pack_propagate(False)

        ROW = max(fh, 28)

        ref_family = UI_FONT_FAMILY
        ref_size = None
        try:
            inner_label = self._label._label
            real_font = tkfont.Font(font=inner_label.cget("font"))
            ref_family = real_font.actual("family")
            ref_size = real_font.actual("size")
            if not ref_size or not (6 <= abs(ref_size) <= 40):
                ref_size = None
        except Exception:
            ref_size = None

        if ref_size:
            item_font = tkfont.Font(family=ref_family, size=ref_size)
            sub_size = int(round(ref_size * 0.80)) or (-10 if ref_size < 0 else 10)
            sub_font = tkfont.Font(family=ref_family, size=sub_size)
        else:
            item_px = max(int(round(ROW * 0.42)), 12)
            item_font = tkfont.Font(family=ref_family, size=-item_px)
            sub_px = max(int(round(item_px * 0.80)), 10)
            sub_font = tkfont.Font(family=ref_family, size=-sub_px)

        item_lh = item_font.metrics("linespace")
        sub_lh = sub_font.metrics("linespace")
        pad = max(int(round(ROW * 0.14)), 3)
        SUB_ROW = item_lh + sub_lh + pad * 3

        total_h = 2
        for it in self._items:
            is_sel = it["value"] == self._value
            bg = "#EFF6FF" if is_sel else "#FFFFFF"
            rh = SUB_ROW if it["subtitle"] else ROW
            total_h += rh

            row = tk.Frame(body, bg=bg, width=fw - 2, height=rh, cursor="hand2")
            row.pack(side="top", fill="x")
            row.pack_propagate(False)

            label_w = max(fw - 2 - 24, 40)
            if it["subtitle"]:
                title = tk.Label(
                    row, text=it["label"], font=item_font,
                    fg="#1A2B3C", bg=bg, anchor="w")
                title.place(x=12, y=pad, width=label_w, height=item_lh)
                sub = tk.Label(
                    row, text=it["subtitle"], font=sub_font,
                    fg="#6B7280", bg=bg, anchor="w")
                sub.place(x=12, y=pad * 2 + item_lh, width=label_w, height=sub_lh)
                widgets = [row, title, sub]
            else:
                title = tk.Label(
                    row, text=it["label"], font=item_font,
                    fg="#1A2B3C", bg=bg, anchor="w")
                title.place(x=12, y=0, width=label_w, height=ROW)
                widgets = [row, title]

            def _make_pick(val, lab):
                def _pick(event=None):
                    self._value = val
                    self._label.configure(text=lab)
                    if self._variable is not None:
                        try:
                            self._variable.set(val)
                        except Exception:
                            pass
                    self._close()
                    if self._command:
                        self._command(val)
                    return "break"
                return _pick

            def _make_enter(ws, selected):
                def _enter(event=None):
                    if selected:
                        return
                    for w in ws:
                        try:
                            w.configure(bg="#F3F4F6")
                        except Exception:
                            pass
                return _enter

            def _make_leave(ws, selected, base):
                def _leave(event=None):
                    for w in ws:
                        try:
                            w.configure(bg=base)
                        except Exception:
                            pass
                return _leave

            pick = _make_pick(it["value"], it["label"])
            enter = _make_enter(widgets, is_sel)
            leave = _make_leave(widgets, is_sel, bg)
            for w in widgets:
                # Direct Button-1 binding on each row is enough on its own.
                w.bind("<Button-1>", pick)
                w.bind("<Enter>", enter)
                w.bind("<Leave>", leave)

        body.configure(height=total_h - 2, width=fw - 2)

        root_x = int(root.winfo_rootx())
        root_y = int(root.winfo_rooty())
        rel_x = fx - root_x
        rel_y = fy - root_y

        def _bounding_container():
            try:
                root_w_ = max(root.winfo_width(), 1)
            except Exception:
                return None
            w = self._field.master
            for _ in range(8):
                if w is None or w is root:
                    return None
                try:
                    if w.winfo_manager() == "place":
                        ww, wh = w.winfo_width(), w.winfo_height()
                        if 0 < ww < root_w_ * 0.95:
                            return w
                except Exception:
                    pass
                w = getattr(w, "master", None)
            return None

        container = _bounding_container()
        try:
            if container is not None:
                c_top = int(container.winfo_rooty()) - root_y
                c_bottom = c_top + int(container.winfo_height())
                c_left = int(container.winfo_rootx()) - root_x
                c_right = c_left + int(container.winfo_width())
            else:
                c_top, c_bottom = 0, int(root.winfo_height())
                c_left, c_right = 0, int(root.winfo_width())

            if c_bottom > 1 and rel_y + total_h > c_bottom:
                field_top_rel = int(self._field.winfo_rooty()) - root_y
                flipped_y = field_top_rel - total_h - 2
                if flipped_y >= c_top:
                    rel_y = flipped_y
                else:
                    rel_y = max(c_top, c_bottom - total_h)

            if c_right > c_left:
                if rel_x + fw > c_right:
                    rel_x = max(c_left, c_right - fw)
                if rel_x < c_left:
                    rel_x = c_left
        except Exception:
            pass

        pop.place(in_=root, x=rel_x, y=rel_y, width=fw, height=total_h)

        try:
            pop.lift()
        except Exception:
            pass
        self._escape_id = root.bind("<Escape>", lambda e: self._close(), add="+")
        self._escape_root = root





# --- SYSTEM FONT REGISTRATION (lazy: first PDF use only, keeps app startup fast) ---
_FONTS_READY = False

def ensure_planner_fonts():
    global _FONTS_READY
    if _FONTS_READY:
        return
    try:
        pdfmetrics.registerFont(TTFont('Montserrat', 'Montserrat-Regular.ttf'))
        pdfmetrics.registerFont(TTFont('Montserrat-Bold', 'Montserrat-Bold.ttf'))
        pdfmetrics.registerFont(TTFont('Montserrat-SemiBold', 'Montserrat-SemiBold.ttf'))
    except Exception:
        pass
    _FONTS_READY = True

WIDTH, HEIGHT = 1404, 1872

# Daily pages 1–3: nudge free-notes writing lines + energy/weather header slightly
# down the page. Vertical line pitch and page end (1826.5) stay fixed.
DAILY_LINES_SHIFT_DOWN = 52.0
# Vertical dashed margin for Free Notes Lines indent (and exact matches elsewhere)
FREE_NOTES_MARGIN_X = 245.0  # wider writing gutter / margin indent
# Cached prepared weather PNG ImageReaders (path -> (reader, aspect_ratio))
_WEATHER_ICON_CACHE = {}
_WEATHER_PATHS_CACHE = None


def _prewarm_weather_icon_cache():
    """Build weather ImageReaders once in idle time (no PDF / UI changes)."""
    try:
        from PIL import Image, ImageFilter
        from reportlab.lib.utils import ImageReader
        paths = _resolve_weather_icon_paths()
        for icon_idx, pth in enumerate(paths):
            if not pth or not os.path.exists(pth):
                continue
            cache_key = (pth, icon_idx >= 1)
            if cache_key in _WEATHER_ICON_CACHE:
                continue
            try:
                image = Image.open(pth).convert("RGBA")
                bbox = image.getchannel("A").getbbox()
                if bbox:
                    image = image.crop(bbox)
                if icon_idx >= 1:
                    r, g, b, a = image.split()
                    a_bold = a.filter(ImageFilter.MaxFilter(5)).filter(ImageFilter.MaxFilter(3))
                    black = Image.new("L", image.size, 0)
                    r = Image.composite(black, r, a_bold)
                    g = Image.composite(black, g, a_bold)
                    b = Image.composite(black, b, a_bold)
                    image = Image.merge("RGBA", (r, g, b, a_bold))
                _WEATHER_ICON_CACHE[cache_key] = (
                    ImageReader(image), image.width / float(image.height)
                )
            except Exception:
                pass
    except Exception:
        pass


def _resolve_weather_icon_paths():
    """Locate the five weather PNGs once; reuse for every preview/export."""
    global _WEATHER_PATHS_CACHE
    if _WEATHER_PATHS_CACHE is not None:
        return list(_WEATHER_PATHS_CACHE)
    import glob
    from reportlab.lib.utils import ImageReader
    filenames = ["sun.png", "partially cloudy.png", None, None, None]
    wanted_sizes = [(1000, 1000), (1368, 1000), (1168, 1000), (1229, 1000), (1036, 1000)]
    icon_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "png_icons")
    candidates = []
    for p in glob.glob(os.path.join(icon_dir, "*.png")):
        try:
            size = ImageReader(p).getSize()
            candidates.append((p, (int(round(size[0])), int(round(size[1])))))
        except Exception:
            continue
    by_filename = {os.path.basename(p).casefold(): p for p, _ in candidates}
    paths = []
    for filename, wanted in zip(filenames, wanted_sizes):
        match = by_filename.get(filename.casefold()) if filename else None
        if match is None and filename is None:
            match = next((p for p, size in candidates if size == wanted), None)
        paths.append(match)
    _WEATHER_PATHS_CACHE = paths
    return list(paths)



# Desktop PDF preview.
# Source page 1404×1872 → display 420×560. Canvas is larger on every side so
# the full page stays visible (DPI / border / packing cannot clip top or bottom).
PREVIEW_DISPLAY_W = 414
PREVIEW_DISPLAY_H = 552
PREVIEW_CANVAS_WIDTH = 426
PREVIEW_CANVAS_HEIGHT = 628

COLOR_BLACK = HexColor('#000000')
COLOR_ACTIVE = HexColor('#A6AEB7')
COLOR_TEXT = HexColor('#333333')
COLOR_GHOST = HexColor('#B8B8B8')
COLOR_SUBTEXT = HexColor('#737373')

# Global title tracking bump (+1.5 vs original). Copyright excluded; sidebar uses its own base tracking.
TITLE_TRACK_BUMP = 1.5

def title_cs(base=0.0):
    """Letter-spacing for planner titles/labels (base + global bump). Alignment is preserved by callers."""
    return float(base) + TITLE_TRACK_BUMP


# Planner tab colors (grayscale build: reMarkable 2 / Paper Pure). Overridden from UI.
PLANNER_ACTIVE_TAB_COLOR = '#A6AEB7'
PLANNER_INACTIVE_TAB_COLOR = '#eaeaea'
PLANNER_SHOW_INACTIVE_ICON_BAR = False
PLANNER_SHOW_INACTIVE_DAY_BOXES = False
PLANNER_ALLOW_MORE_SECTIONS = False
# When True: page 1 is the ADHD daily layout; pages 2/3 are omitted; optional
# section 23 is unavailable; top-bar uses the ADHD icon in the daily slot.
PLANNER_ADHD_AS_DAILY = False
PLANNER_COVER_BG_COLOR = '#FFFFFF'
PLANNER_SHADE_WEEKENDS = True
PLANNER_WEEKEND_SHADE_COLOR = '#EEEEEE'
PLANNER_WEEKEND_DATE_COLOR = '#333333'  # weekend dates (timeline / list pages)
# Daily plan (pages 1–3) weekend day-box fill + date text (shared across all 3 pages)
PLANNER_DAILY_WEEKEND_BOX_COLOR = '#EEEEEE'
PLANNER_DAILY_WEEKEND_DATE_COLOR = '#333333'
# When True: on daily pages, weekend date digits stay black when that day is the active box
PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE = True
# Default weekend date color for day-list pages (14,15,16,19,20,21,22)
PLANNER_LIST_WEEKEND_DATE_COLOR = '#333333'
PLANNER_INDEX_NO_COLUMN_COLOR = '#BBBBBB'
PLANNER_MAJOR_TASKS_NO_COLUMN_COLOR = '#BBBBBB'
PLANNER_RESOURCES_NO_COLUMN_COLOR = '#BBBBBB'  # white = no fill (default Silver)

# When True: academic year mode (Aug of selected year → Jul of next year).
# Year labels use forms like 2026/27, month headers on multi-year calendars
# use abbreviated year (e.g. December '27), and the sidebar YEAR tab shows
# the academic range for the active context.
PLANNER_ACADEMIC_YEAR = False
PLANNER_SCHEDULE_HALF_HOUR = False
PLANNER_COVER_YEAR_RANGE = False  # civil mode only: cover shows 2026/27 instead of 2026
PLANNER_MONTHLY_INDEX_DATE_FILL = '#EEEEEE'
# Monthly Index (page 21): weekend weekday-label color (DAY column). Date digits use list weekend date color.
PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR = '#333333'
PLANNER_MONTHLY_INDEX_WEEKEND_WHITE_BG = False  # weekend date cells white fill (off by default)

GRAY_SWATCHES = [
    ("White", "#FFFFFF"),
    ("Lightest Gray", "#F5F5F5"),
    ("Very Light Gray", "#EAEAEA"),
    ("Light Gray", "#D0D0D0"),
    ("Medium Light", "#B8B8B8"),
    ("Medium Gray", "#A6AEB7"),
    ("Gray", "#808080"),
    ("Dark Gray", "#555555"),
    ("Charcoal", "#333333"),
    ("Near Black", "#1A1A1A"),
    ("Black", "#000000"),
]

# Grayscale build (reMarkable 2 / Paper Pure). The screen shows 16 gray levels
# (multiples of #111111), so every choice below is one of those levels and no two
# swatches in a row look identical on the device.
ACTIVE_TAB_SWATCHES = list(GRAY_SWATCHES)
INACTIVE_TAB_SWATCHES = list(GRAY_SWATCHES)

# Weekend date text presets (default first): dark grays that stay readable.
WEEKEND_DATE_SWATCHES = [
    ("Charcoal", "#333333"),       # default
    ("Black", "#000000"),
    ("Near Black", "#222222"),
    ("Dark Gray", "#555555"),
    ("Gray", "#888888"),
    ("Medium Gray", "#AAAAAA"),
]

# Light fills for weekend day-boxes (daily pages). Default first.
WEEKEND_BOX_SWATCHES = [
    ("Lightest Gray", "#EEEEEE"),  # default (daily pages only)
    ("White", "#FFFFFF"),
    ("Very Light Gray", "#DDDDDD"),
    ("Light Gray", "#CCCCCC"),
    ("Medium Light", "#BBBBBB"),
]

# Light fills for calendar weekend column shade. Default first.
CALENDAR_SHADE_SWATCHES = [
    ("Lightest Gray", "#EEEEEE"),  # default
    ("White", "#FFFFFF"),
    ("Very Light Gray", "#DDDDDD"),
    ("Light Gray", "#CCCCCC"),
    ("Medium Light", "#BBBBBB"),
]

# Number-column fills (Projects Index / Major Tasks / Resources).
# Default is Silver (#BBBBBB). White = no fill (choose White to remove the
# column color). Remaining steps are light → mid so dark NO. text stays readable.
COLUMN_SHADE_SWATCHES = [
    ("Silver", "#BBBBBB"),         # default
    ("Lightest Gray", "#EEEEEE"),
    ("Very Light Gray", "#DDDDDD"),
    ("Light Gray", "#CCCCCC"),
    ("Medium Gray", "#AAAAAA"),
    ("White", "#FFFFFF"),          # no fill — choose White to remove column color
]
# Same list for all three pages (White is already included).
COLUMN_SHADE_SWATCHES_OPTIONAL = list(COLUMN_SHADE_SWATCHES)


def _is_grayish(hx):
    """True only for a neutral gray on one of the 16 e-ink levels (#000000 ... #FFFFFF, step #111111)."""
    try:
        h = (hx or "").lstrip("#")
        r, g_, b = int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)
        return r == g_ == b and r % 17 == 0
    except Exception:
        return False


def _is_tab_gray(hx, tol=24):
    """Tab colors follow gui.py exactly: any near-neutral gray (e.g. #A6AEB7, #EAEAEA) is fine."""
    try:
        h = (hx or "").lstrip("#")
        r, g_, b = int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)
        return max(r, g_, b) - min(r, g_, b) <= tol
    except Exception:
        return False


def _to_gray_hex(hx, default="#888888", snap=True):
    """Force any hex color to a neutral gray. snap=True -> nearest of the 16 e-ink levels;
    snap=False (tabs, as gui.py) -> keep near-gray values as typed, else plain luminance gray."""
    try:
        h = (hx or "").strip().lstrip("#")
        if len(h) == 3:
            h = "".join(c * 2 for c in h)
        h = h[:6]
        r, g_, b = int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)
    except Exception:
        return default
    if not snap:
        if _is_tab_gray(h):
            return "#" + h.upper()
        v = int(round(0.299 * r + 0.587 * g_ + 0.114 * b))
        return f"#{v:02X}{v:02X}{v:02X}"
    if r == g_ == b:
        v = r
    else:
        v = 0.299 * r + 0.587 * g_ + 0.114 * b
    v = max(0, min(15, int(round(v / 17.0)))) * 17
    return f"#{v:02X}{v:02X}{v:02X}"

def active_tab_color():
    return HexColor(PLANNER_ACTIVE_TAB_COLOR)

def inactive_tab_color():
    return HexColor(PLANNER_INACTIVE_TAB_COLOR)

# --- GLOBAL PLANNER SETTINGS ---
PLANNER_WEEK_START = "Monday Start"
PLANNER_LANGUAGE = "English (US)"
PLANNER_TIME_FORMAT = "24 Hour"
PLANNER_HANDEDNESS = "Right Handed"
LANGUAGE_OPTIONS = ["English (US)", "English (UK)", "French", "German", "Spanish", "Italian", "Dutch"]
WEEK_START_OPTIONS = [
    "Monday Start",
    "Sunday Start",
]
HANDEDNESS_OPTIONS = ["Right Handed", "Left Handed"]


def _uses_sunday(context="weekly"):
    """Return True if the given view context should start weeks on Sunday."""
    mode = PLANNER_WEEK_START
    if mode == "Sunday Start":
        return True
    if mode == "Monday Start":
        return False
    return False


def get_week_start(date_value, context="weekly"):
    """Week start for weekly (or monthly) views."""
    if _uses_sunday(context):
        days_back = (date_value.weekday() + 1) % 7
    else:
        days_back = date_value.weekday()
    return date_value - datetime.timedelta(days=days_back)


def planner_week_bookmark_date(date_value, target_year):
    """In-range representative date used as the bookmark key for weekly pages.

    Always returns a date that generation actually bookmarks:
    - normal case: the real week-start of date_value
    - week starts before planner range start: range start
    - week starts after planner range end: week-start of range end
    """
    year_start = planner_range_start(target_year)
    year_end = planner_range_end(target_year)
    ws = get_week_start(date_value, context="weekly")
    if ws < year_start:
        return year_start
    if ws > year_end:
        return get_week_start(year_end, context="weekly")
    return ws


def collect_year_week_starts(target_year):
    """Unique week-start bookmark dates for all weeks that intersect the planner range."""
    year_start = planner_range_start(target_year)
    year_end = planner_range_end(target_year)
    seen = set()
    out = []
    d = year_start
    delta = datetime.timedelta(days=1)
    while d <= year_end:
        key = planner_week_bookmark_date(d, target_year)
        ord_key = key.toordinal()
        if ord_key not in seen:
            seen.add(ord_key)
            out.append(key)
        d += delta
    return out


def first_weekly_bookmark_for_month(year, month):
    """Month overpowers week: first week-start that falls *inside* the given month.

    If the 1st of the month sits in a week that started in the previous month,
    advance to the next week-start so navigation never lands on the prior
    month's weekly page.

    Exception — first month of the planner span (January civil / August academic):
    always land on week 1 (the week that contains range start), even when that
    week-start falls in the previous civil month. Sidebar JAN/AUG must open
    week 01, not week 02.

    `year` is the planner's selected / academic-start year. In academic mode,
    Jan–Jul belong to year+1.
    """
    year = int(year)
    month = int(month)
    base_year = year
    year_start = planner_range_start(base_year)
    # First month of the active planner year → week 1 bookmark
    if month == year_start.month:
        return planner_week_bookmark_date(year_start, base_year)
    if PLANNER_ACADEMIC_YEAR and month <= 7:
        year = year + 1
    first = datetime.date(year, month, 1)
    ws = get_week_start(first, context="weekly")
    if ws.year != year or ws.month != month:
        ws = ws + datetime.timedelta(days=7)
    # Guard: still outside month (shouldn't happen) → clamp into month
    if ws.year != year or ws.month != month:
        ws = first
    return planner_week_bookmark_date(ws, base_year)


def week_display_date(week_anchor, target_year):
    """Representative date for labeling a weekly page (month name / sidebar).

    A week *belongs* to the month in which it starts (week-start month), so the
    week before December's first in-month week is November's week even if most
    of its days fall in December. If the true week-start is before the planner
    range (first partial week), use the first in-range day so sidebar/title
    still sit inside the planner year.
    """
    if week_anchor is None:
        return week_anchor
    if date_in_planner_range(week_anchor, target_year):
        return week_anchor
    for i in range(7):
        d = week_anchor + datetime.timedelta(days=i)
        if date_in_planner_range(d, target_year):
            return d
    return week_anchor


def weekly_landing_for_date(date_value, target_year):
    """Week page to open from a non-weekly context (daily / monthly / calendar / …).

    Month ALWAYS overpowers week (civil and academic):
    - Land on a week whose week-start bookmark falls in the *same calendar month*
      as date_value, whenever possible.
    - If the natural week-start is in the previous month (e.g. Sep 1 week starts
      Aug 31), land on the first week-start *inside* this month (e.g. first Monday
      in September) — never open the August weekly page.
    - Exception: the planner's first partial week (week-start before range start,
      bookmark clamped to year start) is kept so Aug 1 / Jan 1 still open week 1.
    """
    year_start = planner_range_start(target_year)
    true_ws = get_week_start(date_value, context="weekly")
    bm = planner_week_bookmark_date(date_value, target_year)

    # First partial week of the planner (days before Jan 1 / Aug 1 are gray)
    if true_ws < year_start and date_in_planner_range(date_value, target_year):
        if date_value.month == year_start.month and date_value.year == year_start.year:
            in_month = first_weekly_bookmark_for_month(target_year, date_value.month)
            if in_month.month == date_value.month and in_month.year == date_value.year:
                if date_value < in_month:
                    return bm
                return in_month
        return bm
    if date_value == year_start and bm == year_start:
        return bm

    # Week-start already in the same month as the focus date
    if true_ws.year == date_value.year and true_ws.month == date_value.month:
        return bm

    # Bookmark itself already in the same month (e.g. clamped edge cases)
    if bm.year == date_value.year and bm.month == date_value.month:
        return bm

    # Natural week started in another month → first week-start inside this month
    return first_weekly_bookmark_for_month(target_year, date_value.month)


def first_in_month_day_of_week(year, month, week_row):
    """First non-zero day in a monthcalendar week row that belongs to this month."""
    for day_val in week_row:
        if day_val > 0:
            return datetime.date(int(year), int(month), int(day_val))
    return datetime.date(int(year), int(month), 1)


def first_weekly_bookmark_for_quarter(year, quarter):
    """First weekly bookmark belonging to the given 1-based quarter."""
    if PLANNER_ACADEMIC_YEAR:
        q_date = list(iter_planner_quarter_starts(year))[int(quarter) - 1]
        return first_weekly_bookmark_for_month(year, q_date.month)
    start_month = (int(quarter) - 1) * 3 + 1
    return first_weekly_bookmark_for_month(year, start_month)



def academic_year_start(year):
    """First day of the academic year that *starts* in `year` (Aug 1)."""
    return datetime.date(int(year), 8, 1)


def academic_year_end(year):
    """Last day of the academic year that starts in `year` (Jul 31 of year+1)."""
    return datetime.date(int(year) + 1, 7, 31)


def planner_range_start(year):
    """First calendar day of the planner for the selected year setting."""
    y = int(year)
    if PLANNER_ACADEMIC_YEAR:
        return academic_year_start(y)
    return datetime.date(y, 1, 1)


def planner_range_end(year):
    """Last calendar day of the planner for the selected year setting."""
    y = int(year)
    if PLANNER_ACADEMIC_YEAR:
        return academic_year_end(y)
    return datetime.date(y, 12, 31)


def date_in_planner_range(date_value, target_year):
    """True if date falls inside the active planner span (civil Jan–Dec or academic Aug–Jul)."""
    return planner_range_start(target_year) <= date_value <= planner_range_end(target_year)


def nearest_in_planner_range(date_value, target_year):
    """Clamp a date to the planner span: before → range start, after → range end.

    Used for hyperlinks on gray previous/next-year days drawn on the first/last
    partial weeks so taps still land on a real page (nearest first/last day).
    """
    start = planner_range_start(target_year)
    end = planner_range_end(target_year)
    if date_value < start:
        return start
    if date_value > end:
        return end
    return date_value



def iter_planner_month_starts(year):
    """Yield the 1st of each month in document order for this planner year."""
    y = int(year)
    if PLANNER_ACADEMIC_YEAR:
        # Aug → Dec of start year, then Jan → Jul of next year
        for m in range(8, 13):
            yield datetime.date(y, m, 1)
        for m in range(1, 8):
            yield datetime.date(y + 1, m, 1)
    else:
        for m in range(1, 13):
            yield datetime.date(y, m, 1)


def iter_planner_quarter_starts(year):
    """Yield the representative 1st-of-quarter date in document order."""
    y = int(year)
    if PLANNER_ACADEMIC_YEAR:
        # Academic quarters: Aug–Oct, Nov–Jan, Feb–Apr, May–Jul
        yield datetime.date(y, 8, 1)
        yield datetime.date(y, 11, 1)
        yield datetime.date(y + 1, 2, 1)
        yield datetime.date(y + 1, 5, 1)
    else:
        for q in range(4):
            yield datetime.date(y, q * 3 + 1, 1)


def quarter_title_label(date_value):
    """Header subtitle: FIRST/SECOND/THIRD/FOURTH QUARTER (civil or academic)."""
    if PLANNER_ACADEMIC_YEAR:
        idx = academic_quarter_index(date_value) - 1
    else:
        idx = (date_value.month - 1) // 3
    return f"{['FIRST', 'SECOND', 'THIRD', 'FOURTH'][idx]} QUARTER"


def academic_quarter_index(date_value):
    """1–4 academic quarter for a date inside an academic year (Aug–Jul)."""
    m = date_value.month
    if m in (8, 9, 10):
        return 1
    if m in (11, 12, 1):
        return 2
    if m in (2, 3, 4):
        return 3
    return 4  # 5, 6, 7


def academic_quarter_months(base_year, quarter_1based):
    """List of (civil_year, month) for an academic quarter 1–4."""
    y = int(base_year)
    q = int(quarter_1based)
    sequences = [
        [(y, 8), (y, 9), (y, 10)],
        [(y, 11), (y, 12), (y + 1, 1)],
        [(y + 1, 2), (y + 1, 3), (y + 1, 4)],
        [(y + 1, 5), (y + 1, 6), (y + 1, 7)],
    ]
    return sequences[max(1, min(4, q)) - 1]


def planner_prev_month_date(date_value, base_year):
    """Previous month-start inside the planner range (or None)."""
    months = list(iter_planner_month_starts(base_year))
    key = datetime.date(date_value.year, date_value.month, 1)
    if key not in months:
        # snap to nearest
        for i, d in enumerate(months):
            if d >= key:
                return months[i - 1] if i > 0 else None
        return months[-2] if len(months) > 1 else None
    i = months.index(key)
    return months[i - 1] if i > 0 else None


def planner_next_month_date(date_value, base_year):
    """Next month-start inside the planner range (or None)."""
    months = list(iter_planner_month_starts(base_year))
    key = datetime.date(date_value.year, date_value.month, 1)
    if key not in months:
        for i, d in enumerate(months):
            if d > key:
                return d
        return None
    i = months.index(key)
    return months[i + 1] if i + 1 < len(months) else None


def format_academic_year_label(year, style="full"):
    """Label for academic year starting in `year`.

    style:
      - "full" → "2026/27" (cover full banners, annual goals)
      - "short" → "26/27" (cover boxed labels)
      - "range" → "August 2026 - July 2027"
    """
    y = int(year)
    if style == "short":
        return f"{y % 100:02d}/{(y + 1) % 100:02d}"
    if style == "range":
        return f"August {y} - July {y + 1}"
    return f"{y}/{(y + 1) % 100:02d}"


def academic_civil_year_for_month(base_year, month):
    """Civil year for a month in academic mode.

    Academic year *base_year* runs Aug *base_year* → Jul *base_year+1*.
    In a Jan–Dec layout:
      Jan–Jul  → base_year + 1
      Aug–Dec  → base_year
    """
    y = int(base_year)
    m = int(month)
    if not PLANNER_ACADEMIC_YEAR:
        return y
    return y + 1 if m <= 7 else y


def format_month_with_academic_year(date_value, abbreviated=False):
    """Month name for calendar headers; in academic mode appends abbreviated year."""
    name = planner_month_name(date_value, abbreviated=abbreviated)
    if not PLANNER_ACADEMIC_YEAR:
        return name
    return f"{name} '{date_value.year % 100:02d}"


def planner_year_display(year=None, style="full"):
    """Year string for covers / annual goals / sidebar depending on academic mode.

    Civil mode always uses the full four-digit year (2026, 2027, …) — including
    cover boxed labels — so labels never collapse to "26". Academic mode keeps
    short/full/range forms via format_academic_year_label.
    """
    y = int(year if year is not None else datetime.date.today().year)
    if PLANNER_ACADEMIC_YEAR:
        return format_academic_year_label(y, style=style)
    return str(y)


def cover_year_display(year=None, layout="Full Banners"):
    """Year text drawn on the cover page only.

    Academic mode: full banners → 2026/27, boxed → 26/27.
    Civil mode: plain 2026; with PLANNER_COVER_YEAR_RANGE → full banners
    2026/27, boxed labels 26/27.
    """
    y = int(year if year is not None else datetime.date.today().year)
    if PLANNER_ACADEMIC_YEAR:
        style = "short" if layout == "Boxed Labels" else "full"
        return format_academic_year_label(y, style=style)
    if PLANNER_COVER_YEAR_RANGE:
        if layout == "Boxed Labels":
            return f"{y % 100:02d}/{(y + 1) % 100:02d}"
        return f"{y}/{(y + 1) % 100:02d}"
    return str(y)

def planner_week_number(date_value):
    """Week number within the active planner year.

    Civil mode: week 1 contains January 1 of the date's year.
    Academic mode: week 1 contains August 1 of the academic year that
    contains this date (Aug–Jul span).
    """
    if PLANNER_ACADEMIC_YEAR:
        if date_value.month >= 8:
            anchor = datetime.date(date_value.year, 8, 1)
        else:
            anchor = datetime.date(date_value.year - 1, 8, 1)
        week_start_of_anchor = get_week_start(anchor, context="weekly")
    else:
        year = date_value.year
        anchor = datetime.date(year, 1, 1)
        week_start_of_anchor = get_week_start(anchor, context="weekly")
    this_week_start = get_week_start(date_value, context="weekly")
    delta_days = (this_week_start - week_start_of_anchor).days
    return (delta_days // 7) + 1


def planner_monthcalendar(year, month):
    """Month grid. uses monthly context."""
    firstweekday = calendar.SUNDAY if _uses_sunday("monthly") else calendar.MONDAY
    return calendar.Calendar(firstweekday=firstweekday).monthdayscalendar(year, month)


MONTH_ABBRS = {
    "French":  ["JAN", "FÉV", "MAR", "AVR", "MAI", "JUN", "JUI", "AOÛ", "SEP", "OCT", "NOV", "DÉC"],
    "German":  ["JAN", "FEB", "MÄR", "APR", "MAI", "JUN", "JUL", "AUG", "SEP", "OKT", "NOV", "DEZ"],
    "Spanish": ["ENE", "FEB", "MAR", "ABR", "MAY", "JUN", "JUL", "AGO", "SEP", "OCT", "NOV", "DIC"],
    "Italian": ["GEN", "FEB", "MAR", "APR", "MAG", "GIU", "LUG", "AGO", "SET", "OTT", "NOV", "DIC"],
    "Dutch":   ["JAN", "FEB", "MRT", "APR", "MEI", "JUN", "JUL", "AUG", "SEP", "OKT", "NOV", "DEC"],
}
MONTH_NAMES = {
    "French":  ["JANVIER", "FÉVRIER", "MARS", "AVRIL", "MAI", "JUIN", "JUILLET", "AOÛT", "SEPTEMBRE", "OCTOBRE", "NOVEMBRE", "DÉCEMBRE"],
    "German":  ["JANUAR", "FEBRUAR", "MÄRZ", "APRIL", "MAI", "JUNI", "JULI", "AUGUST", "SEPTEMBER", "OKTOBER", "NOVEMBER", "DEZEMBER"],
    "Spanish": ["ENERO", "FEBRERO", "MARZO", "ABRIL", "MAYO", "JUNIO", "JULIO", "AGOSTO", "SEPTIEMBRE", "OCTUBRE", "NOVIEMBRE", "DICIEMBRE"],
    "Italian": ["GENNAIO", "FEBBRAIO", "MARZO", "APRILE", "MAGGIO", "GIUGNO", "LUGLIO", "AGOSTO", "SETTEMBRE", "OTTOBRE", "NOVEMBRE", "DICEMBRE"],
    "Dutch":   ["JANUARI", "FEBRUARI", "MAART", "APRIL", "MEI", "JUNI", "JULI", "AUGUSTUS", "SEPTEMBER", "OKTOBER", "NOVEMBER", "DECEMBER"],
}

def planner_month_name(date_value, abbreviated=False):
    names = MONTH_ABBRS if abbreviated else MONTH_NAMES
    if PLANNER_LANGUAGE in names:
        return names[PLANNER_LANGUAGE][date_value.month - 1]
    return (date_value.strftime("%b" if abbreviated else "%B")).upper()

def planner_weekday_abbrs(context="weekly"):
    labels_mon = {
        "French":  ["LUN", "MAR", "MER", "JEU", "VEN", "SAM", "DIM"],
        "German":  ["MON", "DIE", "MIT", "DON", "FRE", "SAM", "SON"],
        "Spanish": ["LUN", "MAR", "MIÉ", "JUE", "VIE", "SÁB", "DOM"],
        "Italian": ["LUN", "MAR", "MER", "GIO", "VEN", "SAB", "DOM"],
        "Dutch":   ["MAA", "DIN", "WOE", "DON", "VRI", "ZAT", "ZON"],
    }
    default_mon = ["MON", "TUE", "WED", "THU", "FRI", "SAT", "SUN"]
    labels = labels_mon.get(PLANNER_LANGUAGE, default_mon)
    return labels[6:] + labels[:6] if _uses_sunday(context) else labels


def is_left_handed():
    return PLANNER_HANDEDNESS == "Left Handed"


def hx(x, w=0.0):
    """Mirror an x coordinate (optional width for left-edge of a box)."""
    if is_left_handed():
        return WIDTH - x - w
    return x


def h_pair(x1, x2):
    """Mirror a horizontal span so endpoints stay ordered left→right."""
    if is_left_handed():
        a, b = WIDTH - x2, WIDTH - x1
        return (a, b) if a <= b else (b, a)
    return x1, x2


def content_dx():
    """Left-handed: shift all non-sidebar content left by 95."""
    return -95.0 if is_left_handed() else 0.0


def begin_content_shift(pdf):
    if is_left_handed():
        pdf.saveState()
        pdf.translate(content_dx(), 0)


def end_content_shift(pdf):
    if is_left_handed():
        pdf.restoreState()


def lrect(x1, y1, x2, y2):
    """Shift a content hyperlink rect for left-handed mode (content_dx)."""
    dx = content_dx()
    return (x1 + dx, y1, x2 + dx, y2)


def sidebar_lrect(cfg):
    """Sidebar tab hyperlink rect (left-handed at x=1327.2)."""
    x = 1327.2 if is_left_handed() else cfg["x"]
    return (x, HEIGHT - cfg["y"] - cfg["h"], x + cfg["w"], HEIGHT - cfg["y"])


def format_planner_time(hour_value, time_fmt=None):
    # Use override if provided, otherwise fallback to global setting
    fmt = time_fmt if time_fmt else PLANNER_TIME_FORMAT

    # Wrap around at 24 hours (e.g., 24 becomes 0, 25 becomes 1)
    hour_24 = hour_value % 24

    if fmt == "12 Hour":
        hour = hour_24 % 12 or 12
        return f"{hour:02d}"
    return f"{hour_24:02d}"

# Complete document-wide translation layer.
# Translation data is stored separately to keep this application file clean.
from translations import TRANSLATIONS


def translate_planner_text(value):
    """Translate planner/PDF text without corrupting words or user-entered text."""
    if not isinstance(value, str) or PLANNER_LANGUAGE in ("English (US)", "English (UK)"):
        return value

    table = TRANSLATIONS.get(PLANNER_LANGUAGE, {})

    # Exact match handles standalone labels such as W, JAN, MON and Q1.
    if value in table:
        return table[value]

    # Replace complete phrases/tokens only. This prevents one-letter keys such as
    # W from being substituted inside unrelated words.
    result = value
    for source in sorted(table, key=len, reverse=True):
        replacement = table[source]
        pattern = r"(?<!\w)" + re.escape(source) + r"(?!\w)"
        result = re.sub(pattern, lambda _m, r=replacement: r, result, flags=re.IGNORECASE)

    return result


def planner_weekday_initial(date_value):
    # Avoid locale-dependent %a[0] output and keep initials consistent with
    # the selected planner language.
    english = ["M", "T", "W", "T", "F", "S", "S"][date_value.weekday()]
    initials = {
        "French": ["L", "M", "M", "J", "V", "S", "D"],
        "German": ["M", "D", "M", "D", "F", "S", "S"],
        "Spanish": ["L", "M", "X", "J", "V", "S", "D"],
        "Italian": ["L", "M", "M", "G", "V", "S", "D"],
        "Dutch": ["M", "D", "W", "D", "V", "Z", "Z"],
    }
    return initials.get(PLANNER_LANGUAGE, ["M", "T", "W", "T", "F", "S", "S"])[date_value.weekday()]

# Apply translation transparently to every ReportLab PDF text route used by
# the planner. This covers live previews and final exports equally.
_original_drawString = canvas.Canvas.drawString
_original_drawCentredString = canvas.Canvas.drawCentredString
_original_drawRightString = canvas.Canvas.drawRightString

_BYPASS_TRANSLATION = False
_COVER_TRANSLATE = False

def _translated_drawString(self, x, y, text, *args, **kwargs):
    if _BYPASS_TRANSLATION: return _original_drawString(self, x, y, text, *args, **kwargs)
    return _original_drawString(self, x, y, translate_planner_text(text), *args, **kwargs)
def _translated_drawCentredString(self, x, y, text, *args, **kwargs):
    if _BYPASS_TRANSLATION: return _original_drawCentredString(self, x, y, text, *args, **kwargs)
    return _original_drawCentredString(self, x, y, translate_planner_text(text), *args, **kwargs)
def _translated_drawRightString(self, x, y, text, *args, **kwargs):
    if _BYPASS_TRANSLATION: return _original_drawRightString(self, x, y, text, *args, **kwargs)
    return _original_drawRightString(self, x, y, translate_planner_text(text), *args, **kwargs)
canvas.Canvas.drawString = _translated_drawString
canvas.Canvas.drawCentredString = _translated_drawCentredString
canvas.Canvas.drawRightString = _translated_drawRightString

# Measure translated PDF text too, so centred/fitted labels use the actual
# translated width rather than the original English width.
_original_stringWidth = canvas.Canvas.stringWidth

def _translated_stringWidth(self, text, fontName=None, fontSize=None):
    if _BYPASS_TRANSLATION: return _original_stringWidth(self, text, fontName, fontSize)
    return _original_stringWidth(self, translate_planner_text(text), fontName, fontSize)

canvas.Canvas.stringWidth = _translated_stringWidth

from reportlab.pdfgen.textobject import PDFTextObject
_original_textOut = PDFTextObject.textOut
_original_textLine = PDFTextObject.textLine

def _translated_textOut(self, text):
    if _BYPASS_TRANSLATION: return _original_textOut(self, text)
    return _original_textOut(self, translate_planner_text(text))
def _translated_textLine(self, text=''):
    if _BYPASS_TRANSLATION: return _original_textLine(self, text)
    return _original_textLine(self, translate_planner_text(text))
PDFTextObject.textOut = _translated_textOut
PDFTextObject.textLine = _translated_textLine

# --- STATIC CONFIGS ---
SIDEBAR_CONFIG = {
    "YEAR": {"x": 25.0, "y": 160.0, "w": 51.8, "h": 103.75, "type": "Y"},

    "Q1": {"x": 25.0, "y": 285.0, "w": 51.8, "h": 83.75, "type": "Q"},
    "Q2": {"x": 25.0, "y": 373.3, "w": 51.8, "h": 83.75, "type": "Q"},
    "Q3": {"x": 25.0, "y": 461.6, "w": 51.8, "h": 83.75, "type": "Q"},
    "Q4": {"x": 25.0, "y": 549.9, "w": 51.8, "h": 83.75, "type": "Q"},

    "JAN": {"x": 25.0, "y": 654.9, "w": 51.8, "h": 93.75, "type": "M"},
    "FEB": {"x": 25.0, "y": 753.2, "w": 51.8, "h": 93.75, "type": "M"},
    "MAR": {"x": 25.0, "y": 851.5, "w": 51.8, "h": 93.75, "type": "M"},
    "APR": {"x": 25.0, "y": 949.8, "w": 51.8, "h": 93.75, "type": "M"},
    "MAY": {"x": 25.0, "y": 1048.1, "w": 51.8, "h": 93.75, "type": "M"},
    "JUN": {"x": 25.0, "y": 1146.4, "w": 51.8, "h": 93.75, "type": "M"},
    "JUL": {"x": 25.0, "y": 1244.7, "w": 51.8, "h": 93.75, "type": "M"},
    "AUG": {"x": 25.0, "y": 1343.0, "w": 51.8, "h": 93.75, "type": "M"},
    "SEP": {"x": 25.0, "y": 1441.3, "w": 51.8, "h": 93.75, "type": "M"},
    "OCT": {"x": 25.0, "y": 1539.6, "w": 51.8, "h": 93.75, "type": "M"},
    "NOV": {"x": 25.0, "y": 1637.9, "w": 51.8, "h": 93.75, "type": "M"},
    "DEC": {"x": 25.0, "y": 1736.2, "w": 51.8, "h": 93.75, "type": "M"},
}

WEEKLY_CONFIG = {
    0: {"box_x": 380.9, "lbl_text": "MON"},
    1: {"box_x": 453.4, "lbl_text": "TUE"},
    2: {"box_x": 525.9, "lbl_text": "WED"},
    3: {"box_x": 598.4, "lbl_text": "THU"},
    4: {"box_x": 670.9, "lbl_text": "FRI"},
    5: {"box_x": 743.4, "lbl_text": "SAT"},
    6: {"box_x": 815.9, "lbl_text": "SUN"},
}
WEEK_BOX_Y, WEEK_BOX_W, WEEK_BOX_H, WEEK_LBL_Y = 110.5, 67.8, 35.0, 147.2

WEEK_NAV_CONFIG = {
    "prev_btn": {"x": 142.7, "y": 125.4, "w": 30.6, "h": 30.6},
    "next_btn": {"x": 313.1, "y": 125.4, "w": 30.6, "h": 30.6},
    "text_box": {"x": 266.3, "y": 125.4, "w": 33.3, "h": 30.6, "font_size": 19.7},
    "w_label": {"x": 228.8, "y": 125.4, "w": 28.8, "h": 30.6, "font_size": 19.7}
}

CALENDAR_HEADER_CONFIG = [
    {"text": "W", "x": 138.4, "w": 26.2}, {"text": "MON", "x": 225.6, "w": 66.8},
    {"text": "TUE", "x": 404.5, "w": 53.0}, {"text": "WED", "x": 569.0, "w": 68.1},
    {"text": "THU", "x": 746.6, "w": 56.9}, {"text": "FRI", "x": 925.7, "w": 42.6},
    {"text": "SAT", "x": 1094.4, "w": 49.2}, {"text": "SUN", "x": 1263.3, "w": 57.4},
]

ICON_TEMPLATES = {
    "weekly_plan_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/wplan_inactive.png",
                         "path_active": "png_icons/wplan_active.png", "icon_h": 38.08},
    "monthly_plan_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/plan.png", "icon_h": 36.21},
    "weekly_schedule_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/time.png", "icon_h": 36.21},
    "daily_notes_index_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/index_inactive.png",
                               "path_active": "png_icons/index_active.png", "icon_h": 36.21},
    "tracker_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/tracker.png", "icon_h": 36.21},
    "spending_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/cash.png", "icon_h": 24.0},
    "finance_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/wallet.png", "icon_h": 36.21},
    "review_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/review.png", "icon_h": 36.21},
    "monthly_review_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/telescope.png", "icon_h": 36.21},
    "wellness_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/wellness.png", "icon_h": 36.21},
    "meal_plan_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/meal.png", "icon_h": 36.21},
    "quarterly_tasks_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/qtasks_inactive.png",
                             "path_active": "png_icons/qtasks_active.png", "icon_h": 38.08},
    "weekly_tasks_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/wtasks_inactive.png",
                          "path_active": "png_icons/wtasks_active.png", "icon_h": 38.08},
    "monthly_tasks_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/tasks.png", "icon_h": 36.21},
    "quarterly_notes_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/qnotes_inactive.png",
                             "path_active": "png_icons/qnotes_active.png", "icon_h": 38.08},
    "weekly_notes_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/wnotes_inactive.png",
                          "path_active": "png_icons/wnotes_active.png", "icon_h": 38.08},
    "monthly_notes_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/notes.png", "icon_h": 36.21},
    "calendar_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/calendar.png", "icon_h": 36.21},
    "daily_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/sun.png", "icon_h": 36.21},
    "annual_goals_icon": {"w": 63.0, "h": 57.51, "path": "png_icons/target.png", "icon_h": 36.21},
}

# ---------------------------------------------------------------------------
# SMART NOTEBOOK: section model
NOTEBOOK_ENTRY_COUNT = 150
NOTEBOOK_PAGES_PER_SECTION = 5
# Entries Index is the only permanent/mandatory section. The remaining 12
# sections are optional (user selects via Add a Section). Each non-index
# section has 5 independent sub-pages.
# ---------------------------------------------------------------------------
NOTEBOOK_SECTIONS = [
    # Permanent
    {"id": "entries_index", "name": "Entries Index", "icon": "daily_notes_index_icon", "mandatory": True},
    # Optional (order fixed; only selected ones appear)
    {"id": "notes", "name": "Notes", "icon": "monthly_notes_icon", "mandatory": False},
    {"id": "tasks", "name": "Tasks", "icon": "monthly_tasks_icon", "mandatory": False},
    {"id": "projects", "name": "Projects", "icon": "annual_goals_icon", "mandatory": False},
    {"id": "diagrams", "name": "Diagrams", "icon": "calendar_icon", "mandatory": False},
    {"id": "ideas", "name": "Ideas", "icon": "weekly_notes_icon", "mandatory": False},
    {"id": "time_log", "name": "Time Log", "icon": "weekly_schedule_icon", "mandatory": False},
    {"id": "tracking", "name": "Tracking", "icon": "tracker_icon", "mandatory": False},
    {"id": "todo", "name": "To do", "icon": "monthly_tasks_icon", "mandatory": False},
    {"id": "learning", "name": "Learning", "icon": "daily_notes_index_icon", "mandatory": False},
    {"id": "brainstorm", "name": "Brainstorm", "icon": "quarterly_notes_icon", "mandatory": False},
    {"id": "other", "name": "Other", "icon": "monthly_notes_icon", "mandatory": False},
]

# Per-section available layouts (default = first item)
SECTION_LAYOUTS = {
    "entries_index": ["Index"],
    "notes": ["Free Notes", "Split Notes"],
    "tasks": ["Free Notes", "Split Notes"],
    "projects": ["Project", "Free Notes", "Split Notes"],
    "diagrams": ["Free Notes", "Split Notes"],
    "ideas": ["Free Notes", "Split Notes"],
    "time_log": ["Structured Log", "Free Notes"],
    "tracking": ["Tracking"],  # Tracking layout only
    "todo": ["Split Notes", "Free Notes"],
    "learning": ["Split Notes", "Free Notes"],
    "brainstorm": ["Split Notes"],
    "other": ["Free Notes", "Split Notes", "Structured Log"],
}

# Default body style / indent per section
SECTION_DEFAULTS = {
    "notes": {"layout": "Free Notes", "free_notes_style": "Lines", "free_notes_indent": "None"},
    "tasks": {"layout": "Free Notes", "free_notes_style": "Lines", "free_notes_indent": "Checkboxes"},
    "projects": {"layout": "Project", "free_notes_style": "Lines", "free_notes_indent": "None"},
    "diagrams": {"layout": "Free Notes", "free_notes_style": "Grid", "free_notes_indent": "None"},
    "ideas": {"layout": "Free Notes", "free_notes_style": "Dots", "free_notes_indent": "None"},
    "time_log": {"layout": "Structured Log", "first_label": "TIME", "second_label": "ACTIVITY"},
    "tracking": {"layout": "Tracking"},
    "todo": {
        "layout": "Split Notes",
        "split_top_style": "Lines", "split_top_indent": "Checkboxes",
        "split_bot_style": "Dots", "split_bot_indent": "None",
    },
    "learning": {"layout": "Split Notes", "learning_left_style": "Dots", "free_notes_indent": "None"},
    "brainstorm": {
        "layout": "Split Notes",
        "split_p1_style": "Box", "split_p1_indent": "None",
        "split_p2_style": "Box", "split_p2_indent": "None",
        "split_p3_style": "Box", "split_p3_indent": "None",
    },
    "other": {"layout": "Free Notes", "free_notes_style": "Lines", "free_notes_indent": "None"},
}

# Standard notebook line gap (matches monthly-notes / project notes spacing)
NOTEBOOK_LINE_GAP = (1826.5 - 180.2) / 31.0
# New content start: one standard line above the old 233.0 top (index & projects unchanged)
CONTENT_TOP_Y = 233.0 - NOTEBOOK_LINE_GAP  # ≈179.9
CONTENT_BOTTOM_Y = 1826.5
# When True, Entries Index rows link to section bookmarks (full PDF only).
_EMIT_SECTION_LINKS = False

# Page ids 1..13 — Entries Index is always page 1
SECTION_PAGE_IDS = {i + 1: sec for i, sec in enumerate(NOTEBOOK_SECTIONS)}
SECTION_ID_TO_PAGE = {sec["id"]: i + 1 for i, sec in enumerate(NOTEBOOK_SECTIONS)}
MANDATORY_SECTION_PAGES = {i + 1 for i, sec in enumerate(NOTEBOOK_SECTIONS) if sec.get("mandatory")}
OPTIONAL_SECTION_PAGES = {i + 1 for i, sec in enumerate(NOTEBOOK_SECTIONS) if not sec.get("mandatory")}
DEFAULT_OPTIONAL_LIMIT = 7  # max optional sections user can enable

PAGE_TO_ICON = {i + 1: sec["icon"] for i, sec in enumerate(NOTEBOOK_SECTIONS)}

# PDF side-tab vertical span (matches former YEAR top → DEC bottom)
SIDEBAR_TABS_Y0 = 160.0
SIDEBAR_TABS_Y1 = 1830.0  # end of last monthly tab area
SIDEBAR_TAB_GAP = 7.2    # slightly wider gap than original monthly tabs
SIDEBAR_TAB_BASE_W = 51.8


TOP_RIGHT_ICONS = {}

BUTTONS_CONFIG = {
    # Five independent sub-pages per section. Same right edge (~1379) as the
    # former 1/2/3 daily buttons; slightly tighter gap so all five fit.
    1: {"x": 874.4, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
    2: {"x": 976.6, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
    3: {"x": 1078.8, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
    4: {"x": 1181.0, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
    5: {"x": 1283.2, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
}

ICON_TO_PAGES = {}
for pg, ic in PAGE_TO_ICON.items():
    ICON_TO_PAGES.setdefault(ic, []).append(pg)

included_pages = []


def to_pdf_y(y_top, element_height):
    return HEIGHT - y_top - element_height


def year_asset(year, filename):
    """Resolve a background PDF inside the year folder (e.g. 2027/home.pdf)."""
    return os.path.join(str(int(year)), filename)


ICON_CACHE = {}
MISSING_ICONS = set()

# Built-in cover images shipped in the Covers/ folder next to this script.
# Order matches Cover & colors slot indices 0–11 (3 rows × 4 columns).
DEFAULT_COVER_FILENAMES = [
    "Echoing Ripple.jpg",
    "Abstract Hide Texture.jpeg",
    "Overlapping Organic Scales.jpeg",
    "Textured Quadrants.jpg",
    "Forest Floor Ferns.jpeg",
    "Cosmos Cover.jpeg",
    "Muted Geo-Landscape.jpeg",
    "Midnight Vines.jpeg",
    "Herringbone Chevrons.jpeg",
    "Slate Grid.jpg",
    "Botanical Leaf Grid.jpeg",
    "Charcoal Pointillism.jpeg",
]
NUM_COVER_SLOTS = 12


def _resolve_cover_path(path):
    """Fix up a cover path loaded from a saved project file.

    Saved projects store the absolute path a default cover resolved to at
    save time. If the app was later updated (reinstalled/repackaged, or the
    frozen build's location changed), that old absolute path can point
    nowhere even though the image is still shipped as a built-in default —
    the project then wrongly reports the cover as missing. If the stored
    path no longer exists but its filename matches one of the shipped
    default covers, re-resolve it against the *current* install location
    instead of trusting the stale absolute path.

    Also accepts a bare filename or "Covers/<filename>" relative path from
    older/newer project JSON and maps it back to the current install.
    """
    if not path:
        return path
    try:
        if os.path.exists(path):
            return path
    except Exception:
        pass
    name = os.path.basename(str(path).replace("\\", "/"))
    for cur_path in default_cover_paths():
        if os.path.basename(cur_path) == name:
            try:
                if os.path.exists(cur_path):
                    return cur_path
            except Exception:
                continue
    candidate_bases = [
        os.path.join(os.getcwd(), "Covers"),
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "Covers"),
    ]
    if getattr(sys, "frozen", False):
        candidate_bases.append(os.path.join(os.path.dirname(sys.executable), "Covers"))
        meipass = getattr(sys, "_MEIPASS", None)
        if meipass:
            candidate_bases.append(os.path.join(meipass, "Covers"))
    for base in candidate_bases:
        try:
            candidate = os.path.join(base, name)
            if os.path.exists(candidate):
                return candidate
        except Exception:
            continue
    return path


def default_cover_paths():
    """Absolute paths for the 12 default covers (Covers/ folder shipped with the app).

    Searches every realistic install location so covers keep working across
    source runs, PyInstaller onefile/onedir, and after the app is moved.
    """
    filenames = DEFAULT_COVER_FILENAMES
    candidate_bases = [
        os.path.join(os.getcwd(), "Covers"),
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "Covers"),
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "Covers"),
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "assets", "Covers"),
        os.path.join(os.getcwd(), "assets", "Covers"),
    ]
    if getattr(sys, "frozen", False):
        candidate_bases.append(os.path.join(os.path.dirname(sys.executable), "Covers"))
        candidate_bases.append(os.path.join(os.path.dirname(sys.executable), "assets", "Covers"))
        meipass = getattr(sys, "_MEIPASS", None)
        if meipass:
            candidate_bases.append(os.path.join(meipass, "Covers"))
            candidate_bases.append(os.path.join(meipass, "assets", "Covers"))
    # De-dupe while preserving order
    seen = set()
    bases = []
    for b in candidate_bases:
        try:
            b = os.path.normpath(os.path.abspath(b))
        except Exception:
            continue
        if b not in seen:
            seen.add(b)
            bases.append(b)

    for base in bases:
        try:
            # Prefer a folder that actually contains the first shipped file,
            # but also accept a folder that contains *any* of the defaults.
            if filenames and os.path.exists(os.path.join(base, filenames[0])):
                return [os.path.join(base, name) for name in filenames]
            if any(os.path.exists(os.path.join(base, name)) for name in filenames):
                return [os.path.join(base, name) for name in filenames]
            # Folder exists with any image files — still usable for resolution
            if os.path.isdir(base):
                any_img = False
                try:
                    for fn in os.listdir(base):
                        if fn.lower().endswith((".jpg", ".jpeg", ".png", ".webp")):
                            any_img = True
                            break
                except Exception:
                    pass
                if any_img and filenames:
                    return [os.path.join(base, name) for name in filenames]
        except Exception:
            continue

    base = bases[0] if bases else os.path.join(os.getcwd(), "Covers")
    return [os.path.join(base, name) for name in filenames]


def app_config_path():
    """Persistent app preferences (wizard + planner defaults) next to this script."""
    if getattr(sys, 'frozen', False):
        base_dir = os.path.dirname(sys.executable)
    else:
        base_dir = os.path.dirname(os.path.abspath(__file__))
    return os.path.join(base_dir, "gdverse_app_config.json")


def _pdf_rounded_path(pdf, x, y, w, h, r, flat_edge=None):
    """Append a true circular-corner rounded-rect path (PDF user space).
    Supports a flat edge for side-touching tabs.
    """
    r = float(min(max(r, 0.0), w / 2.0, h / 2.0))
    k = 0.5522847498 * r
    p = pdf.beginPath()
    p.moveTo(x + r, y + h)
    p.lineTo(x + w - r, y + h)

    # Top-right corner
    if flat_edge == "right":
        p.lineTo(x + w, y + h)
        p.lineTo(x + w, y + r)
    else:
        p.curveTo(x + w - r + k, y + h, x + w, y + h - r + k, x + w, y + h - r)
        p.lineTo(x + w, y + r)

    # Bottom-right corner
    if flat_edge == "right":
        p.lineTo(x + w, y)
        p.lineTo(x + w - r, y)
    else:
        p.curveTo(x + w, y + r - k, x + w - r + k, y, x + w - r, y)
        p.lineTo(x + r, y)

    # Bottom-left corner
    if flat_edge == "left":
        p.lineTo(x, y)
        p.lineTo(x, y + h - r)
    else:
        p.curveTo(x + r - k, y, x, y + r - k, x, y + r)
        p.lineTo(x, y + h - r)

    # Top-left corner
    if flat_edge == "left":
        p.lineTo(x, y + h)
        p.lineTo(x + r, y + h)
    else:
        p.curveTo(x, y + h - r + k, x + r - k, y + h, x + r, y + h)

    p.close()
    return p


def _pdf_rounded_label_box(pdf, x, y, w, h, radius, fill_hex, stroke_hex, stroke_w=0.9, flat_edge=None):
    """Draw a rounded label pill whose fill and stroke share one path."""
    sw = max(0.5, float(stroke_w))
    r = float(min(radius, w / 2.0, h / 2.0))

    pdf.saveState()
    pdf.setDash()
    pdf.setLineJoin(1)
    pdf.setLineCap(1)
    pdf.setFillColor(HexColor(fill_hex))
    pdf.setStrokeColor(HexColor(stroke_hex))
    pdf.setLineWidth(sw)

    # Draw the main box
    path = _pdf_rounded_path(pdf, x, y, w, h, r, flat_edge)
    pdf.drawPath(path, fill=1, stroke=1)

    # Erase the stroke on the flat edge so it bleeds seamlessly into the page edge.
    # Cover the FULL height (not h - sw) so no sliver of stroke survives at the
    # extreme top/bottom corners on the flat side — a partial erase there was
    # what made the flat edge look slightly curvy/uneven instead of a clean
    # straight line flush with the page edge. Symmetric for left and right.
    if flat_edge == "left":
        pdf.setFillColor(HexColor(fill_hex))
        pdf.rect(x - sw, y - sw, sw * 2.0, h + sw * 2.0, fill=1, stroke=0)
    elif flat_edge == "right":
        pdf.setFillColor(HexColor(fill_hex))
        pdf.rect(x + w - sw, y - sw, sw * 2.0, h + sw * 2.0, fill=1, stroke=0)

    pdf.restoreState()


_DOT_FORM_NAME = "PlnrDot135"
_DOT_FORM_RADIUS = 1.35


def _ensure_dot_form(pdf, radius=_DOT_FORM_RADIUS, name=_DOT_FORM_NAME):
    """Define the small filled dot used by the "Dots" notes/grid style as a
    reusable PDF Form XObject on this canvas, once.

    A full year of "Dots" style pages redraws this exact same tiny circle
    tens or hundreds of thousands of times (one whole "Dots" page alone is
    roughly 1,200 dots at this document's page size). Each plain
    pdf.circle() call re-describes that circle's full bezier-curve geometry
    from scratch every single time, which is what balloons file size well
    past 20MB on documents with a lot of dot-grid content. Defining the dot
    once and stamping it (translate + "Do") everywhere it's needed instead
    is a purely internal, structural change — the resulting PDF renders
    pixel-for-pixel identical, same size, same position, same color
    (the form has no fill color of its own baked in, so it always uses
    whatever fill color is active at the call site, exactly like the
    original pdf.circle() calls did) — it's just encoded far more compactly.
    """
    if getattr(pdf, "_dot_form_ready", False):
        return
    pdf.beginForm(name, lowerx=-radius, lowery=-radius, upperx=radius, uppery=radius)
    pdf.circle(0, 0, radius, stroke=0, fill=1)
    pdf.endForm()
    pdf._dot_form_ready = True


def _draw_dot(pdf, x, y, radius=_DOT_FORM_RADIUS):
    """Place one dot at (x, y), identical in every visible respect to
    pdf.circle(x, y, radius, stroke=0, fill=1) — see _ensure_dot_form()."""
    _ensure_dot_form(pdf, radius)
    pdf.saveState()
    pdf.translate(x, y)
    pdf.doForm(_DOT_FORM_NAME)
    pdf.restoreState()


# ==========================================
# CUSTOMTKINTER DESKTOP APP INTERFACE
# ==========================================
def _widget_alive(widget):
    try:
        return bool(widget.winfo_exists())
    except Exception:
        return False


class PlannerApp(ctk.CTk):
    def __init__(self):
        super().__init__()

        # Hide the window until the welcome overlay is fully built so the user
        # never sees intermediate layout flashes (sidebar, headers, empty views).
        self.withdraw()

        self.title("GlobalDigiVerse · Smart Notebook Studio")
        app_w, app_h = 1180, 760
        self.geometry(f"{app_w}x{app_h}")
        self.update_idletasks()

        # App icon (taskbar / window). Same path as before; also re-applied after
        # deiconify because Windows often resets the icon when the window was
        # created in a withdrawn state.
        self._app_icon_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "png_icons", "gdverse.ico")
        self._apply_app_icon()

        # Start horizontally centred on the user's screen.
        x = (self.winfo_screenwidth() - app_w) // 2
        y = (self.winfo_screenheight() - app_h) // 2
        self.geometry(f"{app_w}x{app_h}+{x}+{y}")
        self.minsize(1000, 650)
        # Match the welcome overlay so any single paint before deiconify is seamless.
        self.configure(fg_color="#2F5F86")



        self.selected_year = 2027
        self.week_start = "Monday Start"
        self.handedness = "Right Handed"
        self.language = "English (US)"
        self.time_format = "24 Hour"
        self.current_view = "notes"  # notebook section id
        self.current_section_page = 1  # SECTION_PAGE_IDS key
        self.daily_preview_page = 1    # sub-page 1–5 within section


        # 12 cover slots (3×4 grid), pre-filled with built-in Covers/ images.
        self.cover_styles = default_cover_paths()
        self.selected_cover_idx = 0
        self.custom_cover_path = self.cover_styles[0]
        self.cover_preview_img = None
        self.slot_preview_imgs = {}
        self.doc_title_str = "Smart Notebook"  # shown on cover; Enter starts a second line
        self.file_name_str = "Smart Notebook"  # PDF file name
        self.show_cover_title_var = ctk.BooleanVar(value=True)
        self.show_cover_date_var = ctk.BooleanVar(value=True)
        self.cover_year_range_var = ctk.BooleanVar(value=False)
        self.remove_cover_var = ctk.BooleanVar(value=False)  # blank black cover page
        # Cover title/year overlay style: "Full Banners" (stripe bands) or "Boxed Labels"
        self.cover_layout_var = ctk.StringVar(value="Full Banners")
        # For Boxed Labels only: year pill on Left or Right
        self.cover_year_side_var = ctk.StringVar(value="Left")
        self.cover_bg_color_var = ctk.StringVar(value="#FFFFFF")
        self.cover_text_color_var = ctk.StringVar(value="#000000")
        self.allow_more_sections_var = ctk.BooleanVar(value=False)
        self.adhd_as_daily_var = ctk.BooleanVar(value=False)
        self.active_tab_color_var = ctk.StringVar(value="#A6AEB7")
        self.inactive_tab_color_var = ctk.StringVar(value="#EAEAEA")
        self.show_inactive_icon_bar_var = ctk.BooleanVar(value=False)
        self.show_inactive_day_boxes_var = ctk.BooleanVar(value=False)
        self.translate_cover_var = ctk.BooleanVar(value=False)
        self.academic_year_var = ctk.BooleanVar(value=False)  # academic year removed from notebook UI
        self.shade_weekends_var = ctk.BooleanVar(value=True)
        self.weekend_shade_color_var = ctk.StringVar(value="#F0F0F0")
        self.weekend_date_color_var = ctk.StringVar(value="#333333")  # calendars 4–6 global default
        # Daily pages 1–3: shared weekend box + date colors
        self.daily_weekend_box_color_var = ctk.StringVar(value="#F5F5F5")
        self.daily_weekend_date_color_var = ctk.StringVar(value="#333333")
        self.daily_weekend_date_black_on_active_var = ctk.BooleanVar(value=True)
        # Global default for list-style pages weekend date color
        self.list_weekend_date_color_var = ctk.StringVar(value="#333333")
        self.monthly_index_date_fill_var = ctk.StringVar(value="#EEEEEE")
        # Monthly Index weekend DAY column color (weekday labels); date digits use list_weekend_date.
        self.monthly_index_weekend_day_color_var = ctk.StringVar(value="#333333")
        self.monthly_index_weekend_white_bg_var = ctk.BooleanVar(value=False)
        # Per-page overrides for calendar pages 4/5/6
        self.page_shade_weekends = {
            4: ctk.BooleanVar(value=True),
            5: ctk.BooleanVar(value=True),
            6: ctk.BooleanVar(value=True),
        }
        self.page_weekend_shade_color = {
            4: ctk.StringVar(value="#F0F0F0"),
            5: ctk.StringVar(value="#F0F0F0"),
            6: ctk.StringVar(value="#F0F0F0"),
        }
        self.page_weekend_date_color = {
            4: ctk.StringVar(value="#333333"),
            5: ctk.StringVar(value="#333333"),
            6: ctk.StringVar(value="#333333"),
        }
        # Per-page weekend date color for day-list sections (independent)
        self.page_list_weekend_date_color = {
            14: ctk.StringVar(value="#333333"),  # Meal Plan
            15: ctk.StringVar(value="#333333"),  # Wellness
            19: ctk.StringVar(value="#333333"),  # Spending
            20: ctk.StringVar(value="#333333"),  # Monthly Tracker
            21: ctk.StringVar(value="#000000"),  # Monthly Index — black default for weekend dates
            22: ctk.StringVar(value="#333333"),  # Weekly Schedule
            25: ctk.StringVar(value="#333333"),  # Weekly Plan
        }
        # Snapshots for Apply / Undo of global weekend color batches
        self._calendar_color_apply_snapshot = None
        self._list_weekend_color_apply_snapshot = None
        self._daily_weekend_color_apply_snapshot = None
        self._daily_weekend_date_committed = "#333333"
        self.live_preview_img = None

        # optional_vars only for non-mandatory sections; Entries Index is always included
        _default_on = {"notes", "tasks", "ideas", "other"}
        self.optional_vars = {
            i: ctk.BooleanVar(value=(SECTION_PAGE_IDS[i]["id"] in _default_on))
            for i in OPTIONAL_SECTION_PAGES
        }
        # Persist section selections whenever the user toggles them
        def _on_optional_section_changed(*_args):
            try:
                self._save_app_prefs()
            except Exception:
                pass
            try:
                self.update_sidebar_sections()
            except Exception:
                pass
        for _ov in self.optional_vars.values():
            try:
                _ov.trace_add("write", lambda *_a: _on_optional_section_changed())
            except Exception:
                pass

        # Settings Variables for dynamic options (defaults)
        self.daily_layout_var = ctk.StringVar(value="Free Notes")
        self.daily_focus_var = ctk.StringVar(value="Top 3")
        self.daily_indent_var = ctk.StringVar(value="Checkboxes")
        self.daily_start_var = ctk.StringVar(value="6")
        self.daily_time_fmt_var = ctk.StringVar(value=self.time_format)
        self.daily_time_diff_var = ctk.StringVar(value="60 mins")

        # --- NEW: Track toggle states, Reminders ON by default ---
        self.daily_toggles = {
            "Priorities": ctk.BooleanVar(value=True),
            "Reminders": ctk.BooleanVar(value=True),
            "Diet Plan": ctk.BooleanVar(value=False),
            "Time Block Grid": ctk.BooleanVar(value=True),
            "Morning Routine": ctk.BooleanVar(value=False),
            "Evening Routine": ctk.BooleanVar(value=False),
            "Swap Routines": ctk.BooleanVar(value=False)
        }
        self.show_notes_title_var = ctk.BooleanVar(value=False)
        self.show_energy_var = ctk.BooleanVar(value=False)  # energy/weather removed from notebook layouts
        self.show_weather_var = ctk.BooleanVar(value=False)
        self.notes_style_var = ctk.StringVar(value="Lines")
        self.daily_preview_page = 1
        self.free_notes_style_var = ctk.StringVar(value="Lines")
        self.free_notes_indent_var = ctk.StringVar(value="None")
        self.split_box_on_top_var = ctk.BooleanVar(value=True)
        # Independent settings for page 2 and page 3
        self.page2_layout_var = ctk.StringVar(value="Free Notes")
        self.page2_notes_style_var = ctk.StringVar(value="Lines")
        self.page2_indent_var = ctk.StringVar(value="None")
        self.page2_first_label_var = ctk.StringVar(value="TIME")
        self.page2_second_label_var = ctk.StringVar(value="NOTES")
        self.page2_show_notes_title_var = ctk.BooleanVar(value=False)
        self.page3_layout_var = ctk.StringVar(value="Free Notes")
        self.page3_notes_style_var = ctk.StringVar(value="Lines")
        self.page3_indent_var = ctk.StringVar(value="None")
        self.page3_first_label_var = ctk.StringVar(value="TIME")
        self.page3_second_label_var = ctk.StringVar(value="NOTES")
        self.page3_show_notes_title_var = ctk.BooleanVar(value=False)
        # Independent settings per notes page (7/8/9)
        self.notes_page_style = {
            7: ctk.StringVar(value="Lines"),
            8: ctk.StringVar(value="Lines"),
            9: ctk.StringVar(value="Lines"),
        }
        self.notes_page_indent = {
            7: ctk.StringVar(value="None"),
            8: ctk.StringVar(value="None"),
            9: ctk.StringVar(value="None"),
        }
        # Independent settings per tasks page (10/11/12). indent, checkboxes by default
        self.tasks_page_indent = {
            10: ctk.StringVar(value="Checkboxes"),
            11: ctk.StringVar(value="Checkboxes"),
            12: ctk.StringVar(value="Checkboxes"),
        }
        # Weekly Review (15). custom prompts + ending style
        self.review_prompts = [
            ctk.StringVar(value="What went well this week"),
            ctk.StringVar(value="What was tough about this week"),
            ctk.StringVar(value="What am I most grateful for from this week"),
        ]
        self.review_ellipsis_var = ctk.BooleanVar(value=True)
        self.review_question_var = ctk.BooleanVar(value=False)
        self.review_habits_label_var = ctk.StringVar(value="Habits I want to")
        self.review_habits_cols = [
            ctk.StringVar(value="Keep"),
            ctk.StringVar(value="Adjust"),
            ctk.StringVar(value="Drop"),
        ]
        # Monthly Reflection — 3 prompts + habits box
        self.monthly_review_prompts = [
            ctk.StringVar(value="What did I get done this month"),
            ctk.StringVar(value="What did I learn from this month"),
            ctk.StringVar(value="What am I most grateful for from this month"),
        ]
        self.monthly_review_ellipsis_var = ctk.BooleanVar(value=True)
        self.monthly_review_question_var = ctk.BooleanVar(value=False)
        self.monthly_habits_label_var = ctk.StringVar(value="Habits I want to")
        self.monthly_habits_cols = [
            ctk.StringVar(value="Keep"),
            ctk.StringVar(value="Start"),
            ctk.StringVar(value="Stop"),
        ]

        # Daily Reflection (daily pages 1–3) — custom prompts + ending style
        self.daily_reflection_prompts = [
            ctk.StringVar(value="How did today feel"),
            ctk.StringVar(value="What went well today"),
            ctk.StringVar(value="What did I learn today"),
            ctk.StringVar(value="How can tomorrow be better"),
        ]
        # Quarterly Reflection (page 9)
        self.quarterly_review_prompts = [
            ctk.StringVar(value="What did I accomplish this quarter"),
            ctk.StringVar(value="What lessons did I learn from this quarter"),
            ctk.StringVar(value="What good habits did I start/maintain this quarter"),
            ctk.StringVar(value="What bad habits did I stop this quarter"),
        ]
        self.quarterly_review_ellipsis_var = ctk.BooleanVar(value=True)
        self.quarterly_review_question_var = ctk.BooleanVar(value=False)
        self.daily_reflection_ellipsis_var = ctk.BooleanVar(value=True)
        self.daily_reflection_question_var = ctk.BooleanVar(value=False)
        self.daily_reflection_icons_var = ctk.BooleanVar(value=False)

        # Per daily-page (1/2/3) independent non-color settings
        _refl_defaults = [
            "How did today feel",
            "What went well today",
            "What did I learn today",
            "How can tomorrow be better",
        ]
        # Per-section, per-sub-page (1–5) independent layout config.
        # Keyed as section_page_cfg[section_page_id][sub_page 1..5]
        self.section_page_cfg = {}
        for _sec_pg in SECTION_PAGE_IDS.keys():
            _sec = SECTION_PAGE_IDS[_sec_pg]
            _sid = _sec["id"]
            _defs = SECTION_DEFAULTS.get(_sid, {})
            _layouts = SECTION_LAYOUTS.get(_sid, ["Free Notes"])
            _def_layout = _defs.get("layout", _layouts[0] if _layouts else "Free Notes")
            self.section_page_cfg[_sec_pg] = {}
            for _sub in (1, 2, 3, 4, 5):
                # Projects: page 1 = Project layout; pages 2–5 = Free Notes / Lines / no indent
                if _sid == "projects" and _sub != 1:
                    _lay = "Free Notes"
                    _fn_st, _fn_ind = "Lines", "None"
                else:
                    _lay = _def_layout
                    _fn_st = _defs.get("free_notes_style", "Lines")
                    _fn_ind = _defs.get("free_notes_indent", "None")
                self.section_page_cfg[_sec_pg][_sub] = {
                    "layout": ctk.StringVar(value=_lay),
                    "free_notes_style": ctk.StringVar(value=_fn_st),
                    "free_notes_indent": ctk.StringVar(value=_fn_ind),
                    "show_notes_title": ctk.BooleanVar(value=False),
                    "show_energy": ctk.BooleanVar(value=False),
                    "show_weather": ctk.BooleanVar(value=False),
                    "first_label": ctk.StringVar(value=_defs.get("first_label", "TIME")),
                    "second_label": ctk.StringVar(value=_defs.get("second_label", "NOTES")),
                    "split_box_pos": ctk.StringVar(value="Top"),
                    # Dual-half split (todo / diagrams / ideas)
                    "split_top_style": ctk.StringVar(value=_defs.get("split_top_style", "Lines")),
                    "split_top_indent": ctk.StringVar(value=_defs.get("split_top_indent", "None")),
                    "split_bot_style": ctk.StringVar(value=_defs.get("split_bot_style", "Lines")),
                    "split_bot_indent": ctk.StringVar(value=_defs.get("split_bot_indent", "None")),
                    # Triple split (brainstorm)
                    "split_p1_style": ctk.StringVar(value=_defs.get("split_p1_style", "Box")),
                    "split_p1_indent": ctk.StringVar(value=_defs.get("split_p1_indent", "None")),
                    "split_p2_style": ctk.StringVar(value=_defs.get("split_p2_style", "Box")),
                    "split_p2_indent": ctk.StringVar(value=_defs.get("split_p2_indent", "None")),
                    "split_p3_style": ctk.StringVar(value=_defs.get("split_p3_style", "Box")),
                    "split_p3_indent": ctk.StringVar(value=_defs.get("split_p3_indent", "None")),
                    # Learning left-col style
                    "learning_left_style": ctk.StringVar(value="Dots"),
                    # Tracking
                    "tracking_activity_label": ctk.StringVar(value="ACTIVITY"),
                    "tracking_weekend_day_color": ctk.StringVar(value="#333333"),
                    "tracking_show_month": ctk.BooleanVar(value=True),
                    "project_mt_col": ctk.StringVar(value="#BBBBBB"),
                    "prompts": [ctk.StringVar(value=d) for d in _refl_defaults],
                    "ellipsis": ctk.BooleanVar(value=True),
                    "question": ctk.BooleanVar(value=False),
                    "icons": ctk.BooleanVar(value=False),
                }
        # Back-compat alias: daily_page_cfg points at the active section's sub-pages
        self.daily_page_cfg = self.section_page_cfg[1]

        # Pages 2/3 share the same StringVars as daily_page_cfg so layout
        # changes in the UI always match what the PDF preview draws.
        self.page2_layout_var = self.daily_page_cfg[2]["layout"]
        self.page2_notes_style_var = self.daily_page_cfg[2]["free_notes_style"]
        self.page2_indent_var = self.daily_page_cfg[2]["free_notes_indent"]
        self.page2_first_label_var = self.daily_page_cfg[2]["first_label"]
        self.page2_second_label_var = self.daily_page_cfg[2]["second_label"]
        self.page2_show_notes_title_var = self.daily_page_cfg[2]["show_notes_title"]
        self.page3_layout_var = self.daily_page_cfg[3]["layout"]
        self.page3_notes_style_var = self.daily_page_cfg[3]["free_notes_style"]
        self.page3_indent_var = self.daily_page_cfg[3]["free_notes_indent"]
        self.page3_first_label_var = self.daily_page_cfg[3]["first_label"]
        self.page3_second_label_var = self.daily_page_cfg[3]["second_label"]
        self.page3_show_notes_title_var = self.daily_page_cfg[3]["show_notes_title"]
        self.page4_layout_var = self.daily_page_cfg[4]["layout"]
        self.page4_notes_style_var = self.daily_page_cfg[4]["free_notes_style"]
        self.page4_indent_var = self.daily_page_cfg[4]["free_notes_indent"]
        self.page4_first_label_var = self.daily_page_cfg[4]["first_label"]
        self.page4_second_label_var = self.daily_page_cfg[4]["second_label"]
        self.page4_show_notes_title_var = self.daily_page_cfg[4]["show_notes_title"]
        self.page5_layout_var = self.daily_page_cfg[5]["layout"]
        self.page5_notes_style_var = self.daily_page_cfg[5]["free_notes_style"]
        self.page5_indent_var = self.daily_page_cfg[5]["free_notes_indent"]
        self.page5_first_label_var = self.daily_page_cfg[5]["first_label"]
        self.page5_second_label_var = self.daily_page_cfg[5]["second_label"]
        self.page5_show_notes_title_var = self.daily_page_cfg[5]["show_notes_title"]
        # UI-only mirrors for the active page. NEVER alias cfg StringVars here —
        # that would make page switches overwrite page 1's stored prompts.
        self.daily_reflection_prompts = [
            ctk.StringVar(value=self.daily_page_cfg[1]["prompts"][i].get())
            for i in range(4)
        ]
        self.daily_reflection_ellipsis_var = ctk.BooleanVar(value=self.daily_page_cfg[1]["ellipsis"].get())
        self.daily_reflection_question_var = ctk.BooleanVar(value=self.daily_page_cfg[1]["question"].get())
        self.split_box_pos_var = ctk.StringVar(value=self.daily_page_cfg[1]["split_box_pos"].get())
        # Weekly Schedule (20)
        self.schedule_time_fmt_var = ctk.StringVar(value=self.time_format)
        self.schedule_start_var = ctk.StringVar(value="6")
        self.schedule_time_diff_var = ctk.StringVar(value="60 mins")
        # Plan pages 24 / 25. independent target & task indents
        self.plan_targets_indent = {
            24: ctk.StringVar(value="Margin"),
            25: ctk.StringVar(value="Margin"),
        }
        self.plan_tasks_indent = {
            24: ctk.StringVar(value="Margin"),
            25: ctk.StringVar(value="Margin"),
        }
        # Annual Goals (13)
        self.annual_notes_lines_var = ctk.BooleanVar(value=False)
        self.annual_indent_var = ctk.StringVar(value="Numbered")
        # ADHD Planner (23)
        self.adhd_start_var = ctk.StringVar(value="6")
        self.adhd_time_fmt_var = ctk.StringVar(value=self.time_format if self.time_format in ("12 Hour", "24 Hour") else "24 Hour")
        self.adhd_time_diff_var = ctk.StringVar(value="60 mins")
        self.adhd_show_small_wins_var = ctk.BooleanVar(value=True)
        self.adhd_show_rewards_var = ctk.BooleanVar(value=True)
        self.adhd_small_wins_indent_var = ctk.StringVar(value="None")
        self.adhd_rewards_indent_var = ctk.StringVar(value="None")
        self.adhd_extend_brain_dump_var = ctk.BooleanVar(value=False)
        self._daily_control_frames = {}

        # Main layout container
        self.main_container = ctk.CTkFrame(self, fg_color="transparent")
        self.main_container.pack(fill="both", expand=True)
        self.main_container.grid_columnconfigure(1, weight=1)
        self.main_container.grid_rowconfigure(0, weight=1)

        # --- SIDEBAR (matches original GlobalDigiVerse layout) ---
        self.sidebar = ctk.CTkFrame(self.main_container, width=252, corner_radius=0, fg_color="#FFFFFF", border_width=1, border_color="#E5E7EB")
        self.sidebar.grid(row=0, column=0, sticky="nsew")
        self.sidebar.grid_propagate(False)

        ctk.CTkLabel(self.sidebar, text="GlobalDigiVerse", font=(UI_FONT_FAMILY, 20, "bold"),
                     text_color="#254D6E").grid(row=0, column=0, padx=22, pady=(28, 22), sticky="w")

        # Section navigation container (fixed height; only inner list scrolls)
        self.sections_menu_frame = ctk.CTkFrame(self.sidebar, fg_color="transparent", height=200)
        self.sections_menu_frame.grid(row=1, column=0, sticky="ew", padx=10, pady=(5, 5))
        self.sections_menu_frame.grid_columnconfigure(0, weight=1)
        self.sections_menu_frame.pack_propagate(False)

        # Row 6: Add a Section (outside the scroll list)
        btn_font = ui_font(size=12)
        self.btn_add_section = ctk.CTkButton(
            self.sidebar, text="+ ADD A SECTION", anchor="w",
            fg_color="transparent", text_color="#1A2B3C", hover_color="#F1F3F7",
            font=(UI_FONT_FAMILY, 11, "bold"),
            command=lambda: self.switch_view("sections"),
        )
        self.btn_add_section.grid(row=6, column=0, padx=22, pady=(6, 18), sticky="ew")

        # General Settings
        ctk.CTkLabel(self.sidebar, text="General Settings", font=(UI_FONT_FAMILY, 13, "bold"),
                     text_color="#1A2B3C").grid(row=7, column=0, padx=22, pady=(8, 6), sticky="w")
        self.btn_style = ctk.CTkButton(self.sidebar, text="🎨  Cover & colors  >", anchor="w", fg_color="transparent",
                                       text_color="#4B5563", hover_color="#E7E9EF", font=btn_font,
                                       command=lambda: self.switch_view("style"))
        self.btn_style.grid(row=8, column=0, padx=10, pady=3, sticky="ew")

        self.btn_prefs = ctk.CTkButton(self.sidebar, text="⚙  Planner settings  >", anchor="w", fg_color="transparent",
                                       text_color="#4B5563", hover_color="#E7E9EF", font=btn_font,
                                       command=lambda: self.switch_view("prefs"))
        self.btn_prefs.configure(height=38)
        self.btn_prefs.grid(row=9, column=0, padx=10, pady=3, sticky="ew")

        # Flexible space below fixed controls — do not compress Planner Settings
        self.sidebar.grid_rowconfigure(9, weight=0)
        self.sidebar.grid_rowconfigure(12, weight=1)

        # Bottom Actions
        self.gen_btn = ctk.CTkButton(self.sidebar, text="GENERATE NOTEBOOK", fg_color="#2F5F86", hover_color="#254D6E",
                                     font=(UI_FONT_FAMILY, 12, "bold"), height=38,
                                     command=self.open_generation_modal)
        self.gen_btn.grid(row=10, column=0, padx=22, pady=(16, 8), sticky="ew")
        self.save_btn = ctk.CTkButton(self.sidebar, text="SAVE & CONTINUE LATER", fg_color="transparent",
                                      text_color="#1A2B3C", hover_color="#E8ECF1",
                                      border_width=1, border_color="#C5CDD8",
                                      font=(UI_FONT_FAMILY, 11, "bold"), height=34,
                                      command=self.save_project)
        self.save_btn.grid(row=11, column=0, padx=22, pady=(0, 6), sticky="ew")
        self.open_btn = ctk.CTkButton(self.sidebar, text="LOAD PROJECT", fg_color="transparent",
                                      text_color="#254D6E", hover_color="#E8ECF1",
                                      border_width=1, border_color="#C5CDD8",
                                      font=(UI_FONT_FAMILY, 11, "bold"), height=34,
                                      command=self.open_project)
        self.open_btn.grid(row=12, column=0, padx=22, pady=(0, 18), sticky="ew")

        # --- MAIN CONTENT AREA ---
        self.content = ctk.CTkFrame(self.main_container, fg_color="transparent")
        self.content.grid(row=0, column=1, sticky="nsew", padx=24, pady=22)
        self.content.grid_columnconfigure(0, weight=1)
        self.content.grid_rowconfigure(1, weight=1)

        self.header_row = ctk.CTkFrame(self.content, fg_color="transparent")
        self.header_row.grid(row=0, column=0, sticky="ew", pady=(0, 18))
        self.header_row.grid_columnconfigure(0, weight=1)
        self.header_lbl = ctk.CTkLabel(self.header_row, text="Notes", font=(UI_FONT_FAMILY, 25, "bold"),
                                       text_color="#254D6E")
        self.header_lbl.grid(row=0, column=0, sticky="w")
        self.daily_page_selector_frame = ctk.CTkFrame(self.header_row, fg_color="transparent")
        self.daily_page_selector_frame.grid(row=0, column=1, sticky="e")
        self.daily_page_var = ctk.StringVar(value="1")
        ctk.CTkLabel(self.daily_page_selector_frame, text="Page", font=(UI_FONT_FAMILY, 13),
                     text_color="#6B7280").pack(side="left", padx=(0, 10))
        self._daily_page_btns = {}
        for p in ("1", "2", "3", "4", "5"):
            b = ctk.CTkButton(
                self.daily_page_selector_frame,
                text=p,
                width=40,
                height=32,
                corner_radius=3,
                font=(UI_FONT_FAMILY, 13, "bold"),
                fg_color="#2F5F86" if p == "1" else "#EEF0F4",
                text_color="#FFFFFF" if p == "1" else "#2F5F86",
                hover_color="#254D6E" if p == "1" else "#E7E9EF",
                command=lambda v=p: self._on_daily_preview_page_changed(v),
            )
            b.pack(side="left", padx=2)
            self._daily_page_btns[p] = b

        self.view_container = ctk.CTkFrame(self.content, fg_color="transparent")
        self.view_container.grid(row=1, column=0, sticky="nsew")
        self.view_container.grid_columnconfigure(0, weight=1)
        self.view_container.grid_rowconfigure(0, weight=1)

        self.update_sidebar_sections()

        # Global prefs: restore last session defaults; skip welcome if already done.
        _prefs = self._load_app_prefs()
        if _prefs:
            self._apply_app_prefs(_prefs)

        # --- FIX: PREVENT DEAD CACHED PATHS ---
        _defs = default_cover_paths()
        for i in range(12):
            if not self.cover_styles[i] or not os.path.exists(self.cover_styles[i]):
                self.cover_styles[i] = _defs[i]
        if hasattr(self, 'custom_cover_path') and self.custom_cover_path and not os.path.exists(self.custom_cover_path):
            try:
                self.custom_cover_path = self.cover_styles[self.selected_cover_idx]
            except Exception:
                self.custom_cover_path = _defs[0]
        # --------------------------------------

        self._wizard_completed = bool(_prefs.get("wizard_completed", False))

        if self._wizard_completed:
            # Returning user — show the window first, build Daily right after so
            # launch is not blocked on widget + PDF work.
            self.configure(fg_color="#F3F4F6")
        else:
            # First launch — build the welcome overlay while still withdrawn so
            # the first painted frame is already the welcome screen.
            self.open_startup_wizard()
            self.update_idletasks()

        def _show_ready_window():
            try:
                self.state("zoomed")
            except Exception:
                try:
                    self.attributes("-zoomed", True)
                except Exception:
                    screen_w = self.winfo_screenwidth()
                    screen_h = self.winfo_screenheight()
                    self.geometry(f"{screen_w}x{screen_h}+0+0")
            self.deiconify()
            # Apply the icon immediately after mapping the window (same order as
            # the earlier version where the taskbar icon was crisp).
            self._apply_app_icon()
            self.lift()
            try:
                self.focus_force()
            except Exception:
                pass
            # macOS Tk: rebuild view after map so Entry widgets get keyboard focus.
            # Only for RETURNING users (wizard already done). Defeat switch_view
            # no-op guard in case __init__ already set current_view.
            if getattr(self, "_wizard_completed", False):
                def _force_rebuild_current_view():
                    try:
                        target = getattr(self, "current_view", None) or "notes"
                        self.current_view = None
                        self.switch_view(target)
                    except Exception:
                        try:
                            self.switch_view("notes")
                        except Exception:
                            pass
                self.after(60, _force_rebuild_current_view)
            # Warm weather icon cache in the idle gap so the first preview is cheaper.
            self.after(30, lambda: (_prewarm_weather_icon_cache() if '_prewarm_weather_icon_cache' in globals() else None))

        # after(0) lets the current event loop finish layout before mapping.
        self.after(0, _show_ready_window)




    def _active_daily_cfg(self):
        """Return layout cfg for the active section + sub-page (1–5)."""
        sec = int(getattr(self, "current_section_page", 1) or 1)
        if sec not in self.section_page_cfg:
            sec = 1
        self.daily_page_cfg = self.section_page_cfg[sec]
        pg = int(getattr(self, "daily_preview_page", 1) or 1)
        if pg not in (1, 2, 3, 4, 5):
            pg = 1
        return self.section_page_cfg[sec][pg]

    def _bind_daily_page_controls(self):
        """Point shared Layout Options controls at the active daily page (1/2/3)."""
        cfg = self._active_daily_cfg()
        # Alias shared UI names to this page's cfg vars (same object).
        self.daily_layout_var = cfg["layout"]
        self.free_notes_style_var = cfg["free_notes_style"]
        self.free_notes_indent_var = cfg["free_notes_indent"]
        self.show_notes_title_var = cfg["show_notes_title"]
        self.show_energy_var = cfg["show_energy"]
        self.show_weather_var = cfg["show_weather"]
        self.page2_first_label_var = cfg["first_label"]
        self.page2_second_label_var = cfg["second_label"]
        # Copy into independent UI mirrors (do not replace with cfg object refs)
        for i in range(min(4, len(cfg["prompts"]), len(self.daily_reflection_prompts))):
            self.daily_reflection_prompts[i].set(cfg["prompts"][i].get())
        self.daily_reflection_ellipsis_var.set(bool(cfg["ellipsis"].get()))
        self.daily_reflection_question_var.set(bool(cfg["question"].get()))
        self.daily_reflection_icons_var.set(bool(cfg["icons"].get()))
        self.split_box_pos_var.set(cfg["split_box_pos"].get() if cfg["split_box_pos"].get() in ("Top", "Bottom") else "Top")
        # Remember which daily page the on-screen controls now show, so a stale
        # UI can never be written back into a different page's cfg.
        _ui_pg = int(getattr(self, "daily_preview_page", 1) or 1)
        self._daily_ui_page = _ui_pg if _ui_pg in (1, 2, 3, 4, 5) else 1

        try:
            if hasattr(self, "_page1_layout_menu"):
                self._page1_layout_menu.configure(variable=cfg["layout"])
                self._page1_layout_menu.set(cfg["layout"].get())
        except Exception:
            pass
        for attr, key in (
            ("free_notes_style_btn", "free_notes_style"),
            ("free_notes_indent_btn", "free_notes_indent"),
        ):
            try:
                w = getattr(self, attr, None)
                if w is not None:
                    w.configure(variable=cfg[key])
            except Exception:
                pass
        for attr, key in (
            ("energy_switch", "show_energy"),
            ("weather_switch", "show_weather"),
            ("notes_title_switch", "show_notes_title"),
        ):
            try:
                w = getattr(self, attr, None)
                if w is not None and key in cfg:
                    w.configure(variable=cfg[key])
            except Exception:
                pass
        # Tracking month field (per-page)
        if "tracking_show_month" in cfg:
            try:
                self._tracking_show_month_var = cfg["tracking_show_month"]
                # Find switch in tracking_opts frame and rebind
                fr = (getattr(self, "_daily_control_frames", {}) or {}).get("tracking_opts")
                if fr is not None:
                    for child in fr.winfo_children():
                        try:
                            if isinstance(child, ctk.CTkSwitch):
                                child.configure(variable=cfg["tracking_show_month"])
                        except Exception:
                            pass
            except Exception:
                pass
        try:
            if hasattr(self, "_extra_first_label_entry"):
                self._extra_first_label_entry.configure(textvariable=cfg["first_label"])
            if hasattr(self, "_extra_second_label_entry"):
                self._extra_second_label_entry.configure(textvariable=cfg["second_label"])
        except Exception:
            pass
        # Push mirrored values into visible widgets (CTk often ignores var rebinds).
        try:
            entries = getattr(self, "daily_prompt_entries", None) or []
            for i, entry in enumerate(entries):
                if i < len(self.daily_reflection_prompts):
                    val = self.daily_reflection_prompts[i].get()
                    try:
                        entry.configure(textvariable=self.daily_reflection_prompts[i])
                    except Exception:
                        pass
                    try:
                        entry.delete(0, "end")
                        entry.insert(0, val or "")
                    except Exception:
                        pass
        except Exception:
            pass
        try:
            if hasattr(self, "_daily_ellipsis_sw") and self._daily_ellipsis_sw is not None:
                self._daily_ellipsis_sw.configure(variable=self.daily_reflection_ellipsis_var)
            if hasattr(self, "_daily_question_sw") and self._daily_question_sw is not None:
                self._daily_question_sw.configure(variable=self.daily_reflection_question_var)
        except Exception:
            pass
        try:
            if hasattr(self, "_split_box_pos_btn") and self._split_box_pos_btn is not None:
                try:
                    self._split_box_pos_btn.configure(variable=self.split_box_pos_var)
                except Exception:
                    pass
                try:
                    self._split_box_pos_btn.set(self.split_box_pos_var.get())
                except Exception:
                    pass
        except Exception:
            pass

    def _save_active_daily_cfg_from_ui(self):
        """Persist UI values into the active page cfg (vars are aliased after bind)."""
        cfg = self._active_daily_cfg()
        # If the on-screen controls still show a different page than the active
        # one (e.g. right after loading a project), they are stale: writing them
        # would overwrite this page's real values (prompts, layout, ...).
        _active_pg = int(getattr(self, "daily_preview_page", 1) or 1)
        _active_pg = _active_pg if _active_pg in (1, 2, 3) else 1
        _ui_pg = getattr(self, "_daily_ui_page", None)
        if _ui_pg is not None and _ui_pg != _active_pg:
            return
        try:
            cfg["layout"].set(self.daily_layout_var.get())
            cfg["free_notes_style"].set(self.free_notes_style_var.get())
            cfg["free_notes_indent"].set(self.free_notes_indent_var.get())
            cfg["show_notes_title"].set(self.show_notes_title_var.get())
            cfg["show_energy"].set(self.show_energy_var.get())
            cfg["show_weather"].set(self.show_weather_var.get())
            if hasattr(self, "split_box_pos_var"):
                cfg["split_box_pos"].set(self.split_box_pos_var.get())
            if hasattr(self, "page2_first_label_var"):
                cfg["first_label"].set(self.page2_first_label_var.get())
                cfg["second_label"].set(self.page2_second_label_var.get())
            entries = getattr(self, "daily_prompt_entries", None) or []
            for i in range(len(cfg["prompts"])):
                if i < len(entries):
                    try:
                        cfg["prompts"][i].set(entries[i].get())
                        continue
                    except Exception:
                        pass
                if i < len(self.daily_reflection_prompts):
                    cfg["prompts"][i].set(self.daily_reflection_prompts[i].get())
            if hasattr(self, "daily_reflection_ellipsis_var"):
                cfg["ellipsis"].set(bool(self.daily_reflection_ellipsis_var.get()))
            if hasattr(self, "daily_reflection_question_var"):
                cfg["question"].set(bool(self.daily_reflection_question_var.get()))
            if hasattr(self, "daily_reflection_icons_var"):
                cfg["icons"].set(bool(self.daily_reflection_icons_var.get()))
        except Exception as e:
            print("save daily cfg error:", e)

    def _on_daily_prompt_edited(self, idx):
        """Write prompt entry text into the active page's cfg (per-page independent)."""
        try:
            cfg = self._active_daily_cfg()
            entries = getattr(self, "daily_prompt_entries", None) or []
            if 0 <= idx < len(entries) and idx < len(cfg["prompts"]):
                val = entries[idx].get()
                cfg["prompts"][idx].set(val)
                if idx < len(self.daily_reflection_prompts):
                    self.daily_reflection_prompts[idx].set(val)
        except Exception:
            pass
        self.render_live_pdf_preview()

    def _on_split_box_pos_changed(self, val):
        """Persist Top/Bottom to the active daily page only."""
        try:
            v = val if val in ("Top", "Bottom") else "Top"
            cfg = self._active_daily_cfg()
            cfg["split_box_pos"].set(v)
            self.split_box_pos_var.set(v)
        except Exception:
            pass
        self.render_live_pdf_preview()

    def update_sidebar_sections(self):
        """Rebuild the scrollable 'Your sections' list from configured data.

        Permanent: Entries Index (always shown).
        Optional: only sections the user has enabled via Add a Section.
        Viewport height is fixed at 160 px — extra entries scroll inside the list.
        """
        try:
            self.sections_menu_frame.pack_propagate(False)
        except Exception:
            pass
        for widget in self.sections_menu_frame.winfo_children():
            try:
                widget.destroy()
            except Exception:
                pass

        ctk.CTkLabel(self.sections_menu_frame, text="Your sections", font=(UI_FONT_FAMILY, 13, "bold"),
                     text_color="#1A2B3C").pack(anchor="w", padx=10, pady=(10, 5))

        # Fixed 160 px viewport (~5 buttons); only this list scrolls
        sections_scroll = ctk.CTkScrollableFrame(self.sections_menu_frame, fg_color="transparent", height=160)
        sections_scroll.pack(fill="x", padx=0, pady=0)
        sections_scroll.grid_columnconfigure(0, weight=1)

        btn_font = ui_font(size=12)
        self.sidebar_buttons = {}

        def add_sec_btn(name, view_key):
            is_active = (self.current_view == view_key)
            fg = "#F3F4F6" if is_active else "transparent"
            txt_col = "#254D6E" if is_active else "#4B5563"

            def _smooth_nav(vk=view_key):
                self.switch_view(vk)

            btn = ctk.CTkButton(
                sections_scroll, text=name, anchor="w", fg_color=fg,
                text_color=txt_col, hover_color="#E7E9EF", font=btn_font,
                height=32, command=_smooth_nav,
            )
            btn.pack(fill="x", padx=2, pady=2)
            self.sidebar_buttons[view_key] = btn

        # Permanent first
        for sec in NOTEBOOK_SECTIONS:
            if sec.get("mandatory"):
                add_sec_btn(f"{sec['name']}  >", sec["id"])
        # Then enabled optional sections in fixed order
        for sec in NOTEBOOK_SECTIONS:
            if sec.get("mandatory"):
                continue
            pg = SECTION_ID_TO_PAGE.get(sec["id"])
            if pg is None:
                continue
            var = self.optional_vars.get(pg)
            if var is not None and var.get():
                add_sec_btn(f"{sec['name']}  >", sec["id"])


    def _cancel_pending_ui_jobs(self):
        """Cancel deferred preview/render callbacks so they never touch a destroyed view."""
        for attr in ("_section_preview_job", "_preview_timer", "_view_switch_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.after_cancel(job)
                except Exception:
                    pass
                setattr(self, attr, None)

    def _reset_view_container_grid(self):
        """Neutral grid baseline so style/prefs/sections leftover weights cannot flash wrong layouts."""
        self.view_container.grid_columnconfigure(0, weight=1, minsize=0)
        self.view_container.grid_columnconfigure(1, weight=0, minsize=0)
        self.view_container.grid_rowconfigure(0, weight=1)
        self.view_container.grid_rowconfigure(1, weight=0)

    def _set_header_for_view(self, view_name, title=None, apply_visibility=True):
        """Configure header title and (optionally) visibility for the target view.

        Title is always set while the header can be hidden so CTk never paints a
        mid-relayout / truncated string such as "Daily Plan lan".
        """
        show_header = view_name not in ("style", "prefs")
        # Pages 2/3 selector only when normal daily stack is active
        # Page 1–5 selector for optional sections only (not Entries Index)
        show_daily_pages = view_name not in ("style", "prefs", "sections")

        if title is not None and hasattr(self, "header_lbl"):
            self.header_lbl.configure(text=title)

        if not apply_visibility:
            return

        if hasattr(self, "header_row"):
            if show_header:
                self.header_row.grid(row=0, column=0, sticky="ew", pady=(0, 18))
            else:
                self.header_row.grid_remove()

        if hasattr(self, "daily_page_selector_frame"):
            if show_daily_pages:
                self.daily_page_selector_frame.grid(row=0, column=1, sticky="e")
            else:
                self.daily_page_selector_frame.grid_remove()


    def _layout_snapshot_key(self):
        """Unique key per editable layout surface (section × sub-page 1–5)."""
        sec = int(getattr(self, "current_section_page", 1) or 1)
        sub = int(getattr(self, "daily_preview_page", 1) or 1)
        return f"sec_{sec}_page_{sub}"

    def _collect_layout_state(self):
        """Serialize current layout options for the active page only."""
        key = self._layout_snapshot_key()
        state = {}
        if key.startswith("daily_"):
            page = int(key.split("_")[1])
            if page == 1:
                state = {
                    "daily_layout": self.daily_layout_var.get(),
                    "daily_focus": self.daily_focus_var.get(),
                    "daily_indent": self.daily_indent_var.get(),
                    "notes_style": self.notes_style_var.get(),
                    "free_notes_style": self.free_notes_style_var.get(),
                    "daily_start": self.daily_start_var.get(),
                    "daily_time_fmt": self.daily_time_fmt_var.get(),
                    "daily_time_diff": self.daily_time_diff_var.get(),
                    "show_notes_title": self.show_notes_title_var.get(),
                    "show_energy": self.show_energy_var.get(),
                    "show_weather": self.show_weather_var.get(),
                    "toggles": {k: v.get() for k, v in self.daily_toggles.items()},
                    "active_tab": self.active_tab_color_var.get(),
                    "inactive_tab": self.inactive_tab_color_var.get(),
                    "show_inactive_icon": self.show_inactive_icon_bar_var.get(),
                    "show_inactive_day": self.show_inactive_day_boxes_var.get(),
                }
            elif page == 2:
                state = {
                    "layout": self.page2_layout_var.get(),
                    "style": self.page2_notes_style_var.get(),
                    "indent": self.page2_indent_var.get(),
                    "first": self.page2_first_label_var.get(),
                    "second": self.page2_second_label_var.get(),
                    "notes_title": self.page2_show_notes_title_var.get(),
                    "energy": self.daily_page_cfg[2]["show_energy"].get(),
                    "weather": self.daily_page_cfg[2]["show_weather"].get(),
                }
            else:
                state = {
                    "layout": self.page3_layout_var.get(),
                    "style": self.page3_notes_style_var.get(),
                    "indent": self.page3_indent_var.get(),
                    "first": self.page3_first_label_var.get(),
                    "second": self.page3_second_label_var.get(),
                    "notes_title": self.page3_show_notes_title_var.get(),
                    "energy": self.daily_page_cfg[3]["show_energy"].get(),
                    "weather": self.daily_page_cfg[3]["show_weather"].get(),
                }
        elif key.startswith("page_"):
            try:
                pn = int(key.split("_")[1])
            except Exception:
                pn = None
            if pn in (7, 8, 9):
                state = {
                    "style": self.notes_page_style[pn].get(),
                    "indent": self.notes_page_indent[pn].get(),
                }
            elif pn in (10, 11, 12):
                state = {"indent": self.tasks_page_indent[pn].get()}
            elif pn == 13:
                state = {
                    "indent": self.annual_indent_var.get(),
                    "notes_lines": self.annual_notes_lines_var.get(),
                }
            elif pn == 16:
                state = {
                    "prompts": [v.get() for v in self.review_prompts],
                    "ellipsis": self.review_ellipsis_var.get(),
                    "question": self.review_question_var.get(),
                }
            elif pn == 17:
                state = {
                    "prompts": [v.get() for v in self.monthly_review_prompts],
                    "ellipsis": self.monthly_review_ellipsis_var.get(),
                    "question": self.monthly_review_question_var.get(),
                }
            elif pn == 22:
                state = {
                    "time_fmt": self.schedule_time_fmt_var.get(),
                    "start": self.schedule_start_var.get(),
                    "time_diff": self.schedule_time_diff_var.get(),
                }
            elif pn == 23:
                state = {
                    "start": self.adhd_start_var.get(),
                    "time_fmt": self.adhd_time_fmt_var.get(),
                    "time_diff": self.adhd_time_diff_var.get(),
                    "small_wins": self.adhd_show_small_wins_var.get(),
                    "rewards": self.adhd_show_rewards_var.get(),
                    "sw_indent": self.adhd_small_wins_indent_var.get(),
                    "rw_indent": self.adhd_rewards_indent_var.get(),
                    "extend": self.adhd_extend_brain_dump_var.get(),
                }
            elif pn in (24, 25):
                state = {
                    "targets": self.plan_targets_indent[pn].get(),
                    "tasks": self.plan_tasks_indent[pn].get(),
                }
            state["active_tab"] = self.active_tab_color_var.get()
            state["inactive_tab"] = self.inactive_tab_color_var.get()
            state["show_inactive_icon"] = self.show_inactive_icon_bar_var.get()
            state["show_inactive_day"] = self.show_inactive_day_boxes_var.get()
        else:
            state = {
                "active_tab": self.active_tab_color_var.get(),
                "inactive_tab": self.inactive_tab_color_var.get(),
                "show_inactive_icon": self.show_inactive_icon_bar_var.get(),
                "show_inactive_day": self.show_inactive_day_boxes_var.get(),
            }
        return state

    def _capture_layout_snapshot(self):
        if not hasattr(self, "_layout_snapshots"):
            self._layout_snapshots = {}
        key = self._layout_snapshot_key()
        self._layout_snapshots[key] = self._collect_layout_state()

    def _apply_layout_state(self, state):
        if not state:
            return
        key = self._layout_snapshot_key()
        if key.startswith("daily_"):
            page = int(key.split("_")[1])
            if page == 1:
                self.daily_layout_var.set(state.get("daily_layout", self.daily_layout_var.get()))
                self.daily_focus_var.set(state.get("daily_focus", self.daily_focus_var.get()))
                self.daily_indent_var.set(state.get("daily_indent", self.daily_indent_var.get()))
                self.notes_style_var.set(state.get("notes_style", self.notes_style_var.get()))
                self.free_notes_style_var.set(state.get("free_notes_style", self.free_notes_style_var.get()))
                self.daily_start_var.set(state.get("daily_start", self.daily_start_var.get()))
                self.daily_time_fmt_var.set(state.get("daily_time_fmt", self.daily_time_fmt_var.get()))
                self.daily_time_diff_var.set(state.get("daily_time_diff", self.daily_time_diff_var.get()))
                self.show_notes_title_var.set(state.get("show_notes_title", self.show_notes_title_var.get()))
                self.show_energy_var.set(state.get("show_energy", self.show_energy_var.get()))
                self.show_weather_var.set(state.get("show_weather", self.show_weather_var.get()))
                for k, val in state.get("toggles", {}).items():
                    if k in self.daily_toggles:
                        self.daily_toggles[k].set(val)
            elif page == 2:
                self.page2_layout_var.set(state.get("layout", self.page2_layout_var.get()))
                self.page2_notes_style_var.set(state.get("style", self.page2_notes_style_var.get()))
                self.page2_indent_var.set(state.get("indent", self.page2_indent_var.get()))
                self.page2_first_label_var.set(state.get("first", self.page2_first_label_var.get()))
                self.page2_second_label_var.set(state.get("second", self.page2_second_label_var.get()))
                self.page2_show_notes_title_var.set(state.get("notes_title", self.page2_show_notes_title_var.get()))
                self.daily_page_cfg[2]["show_energy"].set(state.get("energy", False))
                self.daily_page_cfg[2]["show_weather"].set(state.get("weather", False))
            else:
                self.page3_layout_var.set(state.get("layout", self.page3_layout_var.get()))
                self.page3_notes_style_var.set(state.get("style", self.page3_notes_style_var.get()))
                self.page3_indent_var.set(state.get("indent", self.page3_indent_var.get()))
                self.page3_first_label_var.set(state.get("first", self.page3_first_label_var.get()))
                self.page3_second_label_var.set(state.get("second", self.page3_second_label_var.get()))
                self.page3_show_notes_title_var.set(state.get("notes_title", self.page3_show_notes_title_var.get()))
                self.daily_page_cfg[3]["show_energy"].set(state.get("energy", False))
                self.daily_page_cfg[3]["show_weather"].set(state.get("weather", False))
        elif key.startswith("page_"):
            try:
                pn = int(key.split("_")[1])
            except Exception:
                pn = None
            if pn in (7, 8, 9):
                self.notes_page_style[pn].set(state.get("style", self.notes_page_style[pn].get()))
                self.notes_page_indent[pn].set(state.get("indent", self.notes_page_indent[pn].get()))
            elif pn in (10, 11, 12):
                self.tasks_page_indent[pn].set(state.get("indent", self.tasks_page_indent[pn].get()))
            elif pn == 13:
                self.annual_indent_var.set(state.get("indent", self.annual_indent_var.get()))
                self.annual_notes_lines_var.set(state.get("notes_lines", self.annual_notes_lines_var.get()))
            elif pn == 16:
                for i, val in enumerate(state.get("prompts", [])):
                    if i < len(self.review_prompts):
                        self.review_prompts[i].set(val)
                self.review_ellipsis_var.set(state.get("ellipsis", True))
                self.review_question_var.set(state.get("question", False))
            elif pn == 17:
                for i, val in enumerate(state.get("prompts", [])):
                    if i < len(self.monthly_review_prompts):
                        self.monthly_review_prompts[i].set(val)
                self.monthly_review_ellipsis_var.set(state.get("ellipsis", True))
                self.monthly_review_question_var.set(state.get("question", False))
            elif pn == 22:
                self.schedule_time_fmt_var.set(state.get("time_fmt", self.schedule_time_fmt_var.get()))
                self.schedule_start_var.set(state.get("start", self.schedule_start_var.get()))
                self.schedule_time_diff_var.set(state.get("time_diff", self.schedule_time_diff_var.get()))
            elif pn == 23:
                self.adhd_start_var.set(state.get("start", self.adhd_start_var.get()))
                self.adhd_time_fmt_var.set(state.get("time_fmt", self.adhd_time_fmt_var.get()))
                self.adhd_time_diff_var.set(state.get("time_diff", self.adhd_time_diff_var.get()))
                self.adhd_show_small_wins_var.set(state.get("small_wins", True))
                self.adhd_show_rewards_var.set(state.get("rewards", True))
                self.adhd_small_wins_indent_var.set(state.get("sw_indent", "None"))
                self.adhd_rewards_indent_var.set(state.get("rw_indent", "None"))
                self.adhd_extend_brain_dump_var.set(state.get("extend", False))
            elif pn in (24, 25):
                self.plan_targets_indent[pn].set(state.get("targets", self.plan_targets_indent[pn].get()))
                self.plan_tasks_indent[pn].set(state.get("tasks", self.plan_tasks_indent[pn].get()))
        if "active_tab" in state:
            self.active_tab_color_var.set(state["active_tab"])
            global PLANNER_ACTIVE_TAB_COLOR
            PLANNER_ACTIVE_TAB_COLOR = state["active_tab"]
        if "inactive_tab" in state:
            self.inactive_tab_color_var.set(state["inactive_tab"])
            global PLANNER_INACTIVE_TAB_COLOR
            PLANNER_INACTIVE_TAB_COLOR = state["inactive_tab"]
        if "show_inactive_icon" in state:
            self.show_inactive_icon_bar_var.set(state["show_inactive_icon"])
        if "show_inactive_day" in state:
            self.show_inactive_day_boxes_var.set(state["show_inactive_day"])

    def _undo_current_layout(self):
        """Reset only the active page's layout/options to that page's factory defaults.

        Daily pages 1/2/3 and every other page are completely independent;
        resetting one page never changes another page's settings.
        """
        key = self._layout_snapshot_key()

        if key == "daily_1":
            self.daily_layout_var.set("Free Notes")
            self.daily_focus_var.set("Top 3")
            self.daily_indent_var.set("Checkboxes")
            self.notes_style_var.set("Lines")
            self.free_notes_style_var.set("Lines")
            self.daily_start_var.set("6")
            self.daily_time_fmt_var.set(self.time_format if self.time_format in ("12 Hour", "24 Hour") else "24 Hour")
            self.daily_time_diff_var.set("60 mins")
            self.show_notes_title_var.set(True)
            self.daily_toggles["Priorities"].set(True)
            self.daily_toggles["Reminders"].set(True)
            self.daily_toggles["Diet Plan"].set(False)
            self.daily_toggles["Time Block Grid"].set(True)
            self.daily_toggles["Morning Routine"].set(False)
            self.daily_toggles["Evening Routine"].set(False)
            self.daily_toggles["Swap Routines"].set(False)
            self._apply_daily_layout_ui(self.daily_layout_var.get())
            self.render_live_pdf_preview()
            return

        if key == "daily_2":
            self.page2_layout_var.set("Free Notes")
            self.page2_notes_style_var.set("Lines")
            self.page2_indent_var.set("None")
            self.page2_first_label_var.set("TIME")
            self.page2_second_label_var.set("NOTES")
            self.page2_show_notes_title_var.set(False)
            self._apply_extra_page_controls()
            self.render_live_pdf_preview()
            return

        if key == "daily_3":
            self.page3_layout_var.set("Free Notes")
            self.page3_notes_style_var.set("Lines")
            self.page3_indent_var.set("None")
            self.page3_first_label_var.set("TIME")
            self.page3_second_label_var.set("NOTES")
            self.page3_show_notes_title_var.set(False)
            self._apply_extra_page_controls()
            self.render_live_pdf_preview()
            return

        core_pages = {"monthly_cal": 4, "quarterly_over": 5, "yearly_cal": 6}
        if key in core_pages:
            self.render_live_page_preview(core_pages[key])
            return

        if key.startswith("page_"):
            try:
                pn = int(key.split("_")[1])
            except Exception:
                return

            if pn in (7, 8, 9):
                self.notes_page_style[pn].set("Lines")
                self.notes_page_indent[pn].set("None")
            elif pn in (10, 11, 12):
                self.tasks_page_indent[pn].set("Checkboxes")
            elif pn == 13:
                self.annual_indent_var.set("Numbered")
                self.annual_notes_lines_var.set(False)
            elif pn == 16:
                defaults = [
                    "How did this week feel overall",
                    "What progress stood out this week",
                    "What drained or distracted me",
                    "What will I focus on next week",
                ]
                for var, value in zip(self.review_prompts, defaults):
                    var.set(value)
                self.review_ellipsis_var.set(True)
                self.review_question_var.set(False)
            elif pn == 17:
                defaults = [
                    "How did this month shape me",
                    "What meaningful progress did I make",
                    "What patterns held me back",
                    "What intention will guide next month",
                ]
                for var, value in zip(self.monthly_review_prompts, defaults):
                    var.set(value)
                self.monthly_review_ellipsis_var.set(True)
                self.monthly_review_question_var.set(False)
            elif pn == 22:
                self.schedule_time_fmt_var.set(self.time_format if self.time_format in ("12 Hour", "24 Hour") else "24 Hour")
                self.schedule_start_var.set("6")
                self.schedule_time_diff_var.set("60 mins")
            elif pn == 23:
                self.adhd_start_var.set("6")
                self.adhd_time_fmt_var.set(self.time_format if self.time_format in ("12 Hour", "24 Hour") else "24 Hour")
                self.adhd_time_diff_var.set("60 mins")
                self.adhd_show_small_wins_var.set(True)
                self.adhd_show_rewards_var.set(True)
                self.adhd_small_wins_indent_var.set("None")
                self.adhd_rewards_indent_var.set("None")
                self.adhd_extend_brain_dump_var.set(False)
            elif pn in (24, 25):
                self.plan_targets_indent[pn].set("Margin")
                self.plan_tasks_indent[pn].set("Margin")

            self.render_live_page_preview(pn)


    def _apply_app_icon(self):
        """Set the window/taskbar icon. Safe to call more than once."""
        icon_path = getattr(self, "_app_icon_path", None)
        if not icon_path:
            icon_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "png_icons", "gdverse.ico")
            self._app_icon_path = icon_path
        if not (icon_path and os.path.exists(icon_path)):
            return
        try:
            self.iconbitmap(icon_path)
        except Exception:
            pass
        # iconphoto helps some Windows/CustomTkinter taskbar cases keep the logo
        try:
            from PIL import Image, ImageTk
            img = Image.open(icon_path).convert("RGBA")
            img = img.resize((32, 32), Image.Resampling.LANCZOS)
            self._app_icon_photo = ImageTk.PhotoImage(img)
            self.iconphoto(True, self._app_icon_photo)
        except Exception:
            pass


    def _restore_stashed_daily_view(self):
        """Re-show a previously stashed Daily Page without rebuilding controls.

        Returns True if a stash was restored (caller should defer reveal until
        the PDF preview is refreshed), False if the caller must build_daily_view.
        """
        stashed = [w for w in (getattr(self, "_stashed_daily_widgets", None) or []) if _widget_alive(w)]
        if not stashed:
            self._stashed_daily_widgets = []
            return False
        self.view_container.grid_columnconfigure(0, weight=0, minsize=0)
        self.view_container.grid_columnconfigure(1, weight=1)
        self.view_container.grid_rowconfigure(0, weight=1)
        self.view_container.grid_rowconfigure(1, weight=0)
        # Prefer the explicitly remembered preview frame
        preview = getattr(self, "_stashed_daily_preview", None)
        if not (preview is not None and _widget_alive(preview)):
            preview = None
            for w in stashed:
                try:
                    if int(w.cget("width") or 0) == int(PREVIEW_CANVAS_WIDTH):
                        preview = w
                        break
                except Exception:
                    continue
            if preview is None:
                preview = stashed[0]
        self.preview_frame = preview
        # Drop any stale preview image so we never flash the previous page
        try:
            for child in list(self.preview_frame.winfo_children()):
                try:
                    child.destroy()
                except Exception:
                    pass
        except Exception:
            pass
        for w in stashed:
            try:
                w.grid()
            except Exception:
                pass
        self._stashed_daily_widgets = []
        self._stashed_daily_preview = None
        return True

    def _finish_daily_restore_preview(self):
        """Render daily PDF while still hidden, then reveal header + content."""
        try:
            self.render_live_pdf_preview()
        except Exception as e:
            print("Daily restore preview error:", e)
        try:
            self._set_header_for_view("daily", title=None, apply_visibility=True)
            self.view_container.grid(row=1, column=0, sticky="nsew")
            self.update_idletasks()
        except Exception:
            pass

    def switch_view(self, view_name):
        if self.current_view == "style" and hasattr(self, 'doc_name_entry') and self.doc_name_entry.winfo_exists():
            self.doc_title_str = self._cover_title_from_field() or "Smart Notebook"
        if self.current_view == "style" and hasattr(self, 'file_name_entry') and self.file_name_entry.winfo_exists():
            self.file_name_str = self.file_name_entry.get().strip() or "Smart Notebook"
        if self.current_view == "style":
            try:
                self._save_app_prefs()
            except Exception:
                pass

        # Ignore redundant navigation (avoids destroy/rebuild flicker on double-clicks)
        if view_name == self.current_view and self.view_container.winfo_children():
            if hasattr(self, 'sidebar_buttons'):
                for k, btn in self.sidebar_buttons.items():
                    if k == view_name:
                        btn.configure(fg_color="#E7E9EF", text_color="#254D6E")
                    else:
                        btn.configure(fg_color="transparent", text_color="#4B5563")
            return

        self._cancel_pending_ui_jobs()
        previous_view = getattr(self, "current_view", None)
        self.current_view = view_name
        self.current_preview_page = None

        if hasattr(self, 'sidebar_buttons'):
            for k, btn in self.sidebar_buttons.items():
                if k == view_name:
                    btn.configure(fg_color="#E7E9EF", text_color="#254D6E")
                else:
                    btn.configure(fg_color="transparent", text_color="#4B5563")

        # Hide header + content while rebuilding so title never updates alone
        # (which produced truncated flashes like "Daily Plan lan" / "Annual Goal go")
        # and so title + page appear together in one paint pass.
        try:
            if hasattr(self, "header_row"):
                self.header_row.grid_remove()
        except Exception:
            pass
        try:
            self.view_container.grid_remove()
        except Exception:
            pass

        # Leaving a notebook section view: stash children (grid_remove) instead of destroy.
        _section_ids = {sec["id"] for sec in NOTEBOOK_SECTIONS} | {"daily"}
        if previous_view in _section_ids:
            self._stashed_daily_widgets = []
            self._stashed_daily_preview = getattr(self, "preview_frame", None)
            for w in list(self.view_container.winfo_children()):
                try:
                    w.grid_remove()
                    self._stashed_daily_widgets.append(w)
                except Exception:
                    try:
                        w.destroy()
                    except Exception:
                        pass
        else:
            stashed = set(getattr(self, "_stashed_daily_widgets", None) or [])
            for w in list(self.view_container.winfo_children()):
                if w in stashed:
                    try:
                        w.grid_remove()
                    except Exception:
                        pass
                    continue
                try:
                    w.destroy()
                except Exception:
                    pass

        self._reset_view_container_grid()

        # Notebook section titles + system views
        view_titles = {sec["id"]: sec["name"] for sec in NOTEBOOK_SECTIONS}
        view_titles.update({
            "daily": "Notes",  # legacy alias → Notes
            "sections": "Add Sections",
            "style": "",
            "prefs": "",
        })
        title = view_titles.get(view_name, view_name.replace('_', ' ').title())
        # Update title text while still hidden; reveal header with content below.
        self._set_header_for_view(view_name, title=title, apply_visibility=False)

        # When restoring a stashed daily view, hide content until the preview is
        # fully re-rendered so the user never sees a stale/half-updated page.
        self._defer_view_reveal = False

        # Map notebook section ids (and legacy "daily") onto the shared layout UI
        section_ids = {sec["id"] for sec in NOTEBOOK_SECTIONS}
        if view_name == "daily":
            view_name = "notes"
            self.current_view = "notes"

        if view_name in section_ids:
            # Remember which section page id is active for cfg / preview
            self.current_section_page = SECTION_ID_TO_PAGE.get(view_name, 1)
            self.daily_page_cfg = self.section_page_cfg[self.current_section_page]
            # Rebind shared aliases to THIS section's page-1 cfg BEFORE any menu refresh
            # so we never overwrite another section's layout var.
            try:
                self.daily_preview_page = int(getattr(self, "daily_preview_page", 1) or 1)
                if self.daily_preview_page not in (1, 2, 3, 4, 5):
                    self.daily_preview_page = 1
                self._bind_daily_page_controls()
            except Exception:
                pass
            # Stash key is per-section so switching Notes↔Tasks rebuilds correctly
            stash_ok = (
                previous_view == view_name
                and self._restore_stashed_daily_view()
            )
            if stash_ok:
                self._defer_view_reveal = True
                try:
                    self._refresh_section_layout_menu(view_name)
                except Exception:
                    pass
            else:
                self.build_daily_view()
                try:
                    self._refresh_section_layout_menu(view_name)
                except Exception:
                    pass
        elif view_name == "sections":
            self.current_view = "sections"
            self.build_sections_view()
        elif view_name == "style":
            self.build_style_view()
        elif view_name == "prefs":
            self.build_prefs_view()
        else:
            # Core + optional section views share the two-column preview layout.
            self.view_container.grid_columnconfigure(0, weight=0, minsize=0)
            self.view_container.grid_columnconfigure(1, weight=1)
            self.view_container.grid_rowconfigure(0, weight=1)
            self.view_container.grid_rowconfigure(1, weight=0)

            self.preview_frame = ctk.CTkFrame(
                self.view_container,
                width=PREVIEW_CANVAS_WIDTH,
                height=PREVIEW_CANVAS_HEIGHT,
                fg_color="#FFFFFF",
                corner_radius=4,
                border_width=1,
                border_color="#D0D5DD"
            )
            self.preview_frame.grid(
                row=0,
                column=0,
                sticky="nsw",
                padx=(0, 12)
            )
            self.preview_frame.grid_propagate(False)
            self.preview_frame.configure(width=PREVIEW_CANVAS_WIDTH, height=PREVIEW_CANVAS_HEIGHT)

            # Every non-daily section now has the same Layout Options
            # structure as Daily Plan. For now each section has one fixed layout
            # named after that section, with no selectable options.
            creator_card = ctk.CTkFrame(
                self.view_container,
                fg_color="#FFFFFF",
                corner_radius=4,
                border_width=1,
                border_color="#DDE1E7"
            )
            creator_card.grid(row=0, column=1, sticky="nsew", padx=(10, 0))

            ctk.CTkLabel(
                creator_card,
                text="✎ Layout Options",
                font=(UI_FONT_FAMILY, 14, "bold"),
                text_color="#1A2B3C"
            ).pack(pady=(15, 10))

            # Match the Daily Plan creator's Layout control exactly: same
            # scroll area, padding, label position, option control and styling.
            creator_body = ctk.CTkScrollableFrame(creator_card, fg_color="transparent")
            creator_body.pack(fill="both", expand=True, padx=10, pady=5)

            p_layout_frame = ctk.CTkFrame(creator_body, fg_color="transparent")
            p_layout_frame.pack(fill="x", pady=(0, 15))
            ctk.CTkLabel(
                p_layout_frame,
                text="Layout",
                font=(UI_FONT_FAMILY, 11),
                text_color="gray"
            ).pack(anchor="w")

            section_layout_name = view_titles.get(
                view_name,
                view_name.replace('_', ' ').title()
            )
            section_layout_var = ctk.StringVar(value=section_layout_name)
            ModernSelect(
                p_layout_frame,
                items=[section_layout_name],
                variable=section_layout_var,
            ).pack(fill="x", pady=(4, 0))

            # Determine which PDF page belongs to this section
            core_view_pages = {
                "monthly_cal": 4,
                "quarterly_over": 5,
                "yearly_cal": 6
            }

            if view_name in core_view_pages:
                page_num = core_view_pages[view_name]

            elif view_name.startswith("page_"):
                try:
                    page_num = int(view_name.split("_")[1])
                except (ValueError, IndexError):
                    page_num = None

            else:
                page_num = None

            # Calendar pages (4/5/6): shade weekends + colors (per-page)
            # Quarterly Reflection (9)
            if page_num == 9:
                ctk.CTkLabel(creator_body, text="Prompts", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(8, 2))
                for i, var in enumerate(self.quarterly_review_prompts):
                    row = ctk.CTkFrame(creator_body, fg_color="transparent")
                    row.pack(fill="x", pady=3)
                    ctk.CTkLabel(row, text=f"{i+1}.", font=(UI_FONT_FAMILY, 12), width=20).pack(side="left")
                    e = ctk.CTkEntry(row, textvariable=var)
                    e.pack(side="left", fill="x", expand=True)
                    e.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                def _toggle_q_ending(which, pn=9):
                    if which == "ellipsis" and self.quarterly_review_ellipsis_var.get():
                        self.quarterly_review_question_var.set(False)
                    elif which == "question" and self.quarterly_review_question_var.get():
                        self.quarterly_review_ellipsis_var.set(False)
                    self.render_live_page_preview(pn)
                ctk.CTkSwitch(
                    creator_body, text="Ellipsis (...)", variable=self.quarterly_review_ellipsis_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda: _toggle_q_ending("ellipsis")
                ).pack(anchor="w", padx=0, pady=6)
                ctk.CTkSwitch(
                    creator_body, text="Question mark (?)", variable=self.quarterly_review_question_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda: _toggle_q_ending("question")
                ).pack(anchor="w", padx=0, pady=6)

            # Notes sections (7/8): independent body style + indent per page
            # Match Daily Plan control style: label above, gray 11pt, full-width segment.
            if page_num in (7, 8):
                ns = ctk.CTkFrame(creator_body, fg_color="transparent")
                ns.pack(fill="x", pady=8)
                ctk.CTkLabel(ns, text="Body Style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    ns, values=["Lines", "Grid", "Dots", "Blank"],
                    variable=self.notes_page_style[page_num],
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", text_color="#1A2B3C",
                    unselected_hover_color="#F3F5F8",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

                ni = ctk.CTkFrame(creator_body, fg_color="transparent")
                ni.pack(fill="x", pady=8)
                ctk.CTkLabel(ni, text="Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    ni, values=["Numbered", "Checkboxes", "Margin", "None"],
                    variable=self.notes_page_indent[page_num],
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", text_color="#1A2B3C",
                    unselected_hover_color="#F3F5F8",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

            # Tasks sections (10/11/12): independent indent, checkboxes by default
            if page_num in (10, 11, 12):
                ti = ctk.CTkFrame(creator_body, fg_color="transparent")
                ti.pack(fill="x", pady=8)
                ctk.CTkLabel(ti, text="Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    ti, values=["Numbered", "Checkboxes", "Margin", "None"],
                    variable=self.tasks_page_indent[page_num],
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", text_color="#1A2B3C",
                    unselected_hover_color="#F3F5F8",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

            # Weekly Reflection (16)
            if page_num == 16:
                ctk.CTkLabel(creator_body, text="Prompts", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(8, 2))
                for i, var in enumerate(self.review_prompts):
                    row = ctk.CTkFrame(creator_body, fg_color="transparent")
                    row.pack(fill="x", pady=3)
                    ctk.CTkLabel(row, text=f"{i+1}.", font=(UI_FONT_FAMILY, 12), width=20).pack(side="left")
                    e = ctk.CTkEntry(row, textvariable=var)
                    e.pack(side="left", fill="x", expand=True)
                    e.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                ctk.CTkLabel(creator_body, text="Habits label", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(10, 2))
                he = ctk.CTkEntry(creator_body, textvariable=self.review_habits_label_var)
                he.pack(fill="x", pady=2)
                he.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                ctk.CTkLabel(creator_body, text="Habits columns", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(10, 2))
                for i, var in enumerate(self.review_habits_cols):
                    row = ctk.CTkFrame(creator_body, fg_color="transparent")
                    row.pack(fill="x", pady=2)
                    ctk.CTkLabel(row, text=f"{i+1}.", font=(UI_FONT_FAMILY, 12), width=20).pack(side="left")
                    e = ctk.CTkEntry(row, textvariable=var)
                    e.pack(side="left", fill="x", expand=True)
                    e.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                def _toggle_review_ending(which, pn=16):
                    if which == "ellipsis" and self.review_ellipsis_var.get():
                        self.review_question_var.set(False)
                    elif which == "question" and self.review_question_var.get():
                        self.review_ellipsis_var.set(False)
                    self.render_live_page_preview(pn)
                ctk.CTkSwitch(
                    creator_body, text="Ellipsis (...)", variable=self.review_ellipsis_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda: _toggle_review_ending("ellipsis")
                ).pack(anchor="w", padx=0, pady=6)
                ctk.CTkSwitch(
                    creator_body, text="Question mark (?)", variable=self.review_question_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda: _toggle_review_ending("question")
                ).pack(anchor="w", padx=0, pady=6)

            # Monthly Reflection (17)
            if page_num == 17:
                ctk.CTkLabel(creator_body, text="Prompts", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(8, 2))
                for i, var in enumerate(self.monthly_review_prompts):
                    row = ctk.CTkFrame(creator_body, fg_color="transparent")
                    row.pack(fill="x", pady=3)
                    ctk.CTkLabel(row, text=f"{i+1}.", font=(UI_FONT_FAMILY, 12), width=20).pack(side="left")
                    e = ctk.CTkEntry(row, textvariable=var)
                    e.pack(side="left", fill="x", expand=True)
                    e.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                ctk.CTkLabel(creator_body, text="Habits label", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(10, 2))
                he = ctk.CTkEntry(creator_body, textvariable=self.monthly_habits_label_var)
                he.pack(fill="x", pady=2)
                he.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                ctk.CTkLabel(creator_body, text="Habits columns", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(10, 2))
                for i, var in enumerate(self.monthly_habits_cols):
                    row = ctk.CTkFrame(creator_body, fg_color="transparent")
                    row.pack(fill="x", pady=2)
                    ctk.CTkLabel(row, text=f"{i+1}.", font=(UI_FONT_FAMILY, 12), width=20).pack(side="left")
                    e = ctk.CTkEntry(row, textvariable=var)
                    e.pack(side="left", fill="x", expand=True)
                    e.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                def _toggle_monthly_review_ending(which, pn=17):
                    if which == "ellipsis" and self.monthly_review_ellipsis_var.get():
                        self.monthly_review_question_var.set(False)
                    elif which == "question" and self.monthly_review_question_var.get():
                        self.monthly_review_ellipsis_var.set(False)
                    self.render_live_page_preview(pn)
                ctk.CTkSwitch(
                    creator_body, text="Ellipsis (...)", variable=self.monthly_review_ellipsis_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda: _toggle_monthly_review_ending("ellipsis")
                ).pack(anchor="w", padx=0, pady=6)
                ctk.CTkSwitch(
                    creator_body, text="Question mark (?)", variable=self.monthly_review_question_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda: _toggle_monthly_review_ending("question")
                ).pack(anchor="w", padx=0, pady=6)

            # Weekly Schedule (22)
            if page_num == 22:
                tf = ctk.CTkFrame(creator_body, fg_color="transparent")
                tf.pack(fill="x", pady=8)
                ctk.CTkLabel(tf, text="Time Format", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    tf, values=["12 Hour", "24 Hour"], variable=self.schedule_time_fmt_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self._on_schedule_time_fmt_changed(val, pn)
                ).pack(fill="x", pady=(4, 0))
                ss = ctk.CTkFrame(creator_body, fg_color="transparent")
                ss.pack(fill="x", pady=8)
                ctk.CTkLabel(ss, text="Schedule Start", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                se = ctk.CTkEntry(ss, textvariable=self.schedule_start_var, width=60)
                se.pack(anchor="w", pady=(4, 0))
                se.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))
                td = ctk.CTkFrame(creator_body, fg_color="transparent")
                td.pack(fill="x", pady=8)
                ctk.CTkLabel(td, text="Time Difference", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    td, values=["60 mins", "30 mins"], variable=self.schedule_time_diff_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

            # Annual Goals (13)
            if page_num == 13:
                ai = ctk.CTkFrame(creator_body, fg_color="transparent")
                ai.pack(fill="x", pady=8)
                ctk.CTkLabel(ai, text="Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    ai, values=["Numbered", "Checkboxes"], variable=self.annual_indent_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))
                ctk.CTkSwitch(
                    creator_body, text="Lines in Plans / Notes",
                    variable=self.annual_notes_lines_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda pn=page_num: self.render_live_page_preview(pn)
                ).pack(anchor="w", padx=0, pady=8)

            # ADHD Planner (23)
            if page_num == 23:
                ss = ctk.CTkFrame(creator_body, fg_color="transparent")
                ss.pack(fill="x", pady=8)
                ctk.CTkLabel(ss, text="Schedule Start", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                se = ctk.CTkEntry(ss, textvariable=self.adhd_start_var, width=60)
                se.pack(anchor="w", pady=(4, 0))
                se.bind("<KeyRelease>", lambda e, pn=page_num: self._schedule_section_preview(pn))

                tf = ctk.CTkFrame(creator_body, fg_color="transparent")
                tf.pack(fill="x", pady=8)
                ctk.CTkLabel(tf, text="Time Format", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    tf, values=["12 Hour", "24 Hour"], variable=self.adhd_time_fmt_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self._on_adhd_time_fmt_changed(val, pn)
                ).pack(fill="x", pady=(4, 0))

                td = ctk.CTkFrame(creator_body, fg_color="transparent")
                td.pack(fill="x", pady=8)
                ctk.CTkLabel(td, text="Time Difference", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    td, values=["60 mins", "30 mins"], variable=self.adhd_time_diff_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

                ctk.CTkSwitch(
                    creator_body, text="Show Small Wins", variable=self.adhd_show_small_wins_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda pn=page_num: self._on_adhd_section_toggle(pn)
                ).pack(anchor="w", pady=4)
                swi = ctk.CTkFrame(creator_body, fg_color="transparent")
                swi.pack(fill="x", pady=8)
                ctk.CTkLabel(swi, text="Small Wins Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    swi, values=["None", "Numbered", "Checkboxes"], variable=self.adhd_small_wins_indent_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

                ctk.CTkSwitch(
                    creator_body, text="Show My Rewards", variable=self.adhd_show_rewards_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda pn=page_num: self._on_adhd_section_toggle(pn)
                ).pack(anchor="w", pady=4)
                rwi = ctk.CTkFrame(creator_body, fg_color="transparent")
                rwi.pack(fill="x", pady=8)
                ctk.CTkLabel(rwi, text="My Rewards Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    rwi, values=["None", "Numbered", "Checkboxes"], variable=self.adhd_rewards_indent_var,
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

                ctk.CTkLabel(
                    creator_body,
                    text="Extend Brain Dump requires Small Wins or My Rewards off",
                    font=(UI_FONT_FAMILY, 11), text_color="#888888"
                ).pack(anchor="w", pady=(6, 0))
                ctk.CTkSwitch(
                    creator_body, text="Extend Brain Dump", variable=self.adhd_extend_brain_dump_var,
                    text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                    command=lambda pn=page_num: self._on_adhd_extend_brain(pn)
                ).pack(anchor="w", pady=4)

            # Monthly Plan (24) / Weekly Plan (25). independent target & task indent
            if page_num in (24, 25):
                ti1 = ctk.CTkFrame(creator_body, fg_color="transparent")
                ti1.pack(fill="x", pady=8)
                ctk.CTkLabel(ti1, text="Targets Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    ti1, values=["Numbered", "Checkboxes", "Margin", "None"],
                    variable=self.plan_targets_indent[page_num],
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))
                ti2 = ctk.CTkFrame(creator_body, fg_color="transparent")
                ti2.pack(fill="x", pady=8)
                ctk.CTkLabel(ti2, text="Tasks Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
                ctk.CTkSegmentedButton(
                    ti2, values=["Numbered", "Checkboxes", "Margin", "None"],
                    variable=self.plan_tasks_indent[page_num],
                    selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                    command=lambda val, pn=page_num: self.render_live_page_preview(pn)
                ).pack(fill="x", pady=(4, 0))

            # Color controls (same as Style. shared globals)
            ctk.CTkLabel(
                creator_body, text="Colors", font=(UI_FONT_FAMILY, 11), text_color="gray"
            ).pack(anchor="w", pady=(12, 2))
            self._build_color_controls(creator_body, page_num=page_num)

            ctk.CTkButton(
                creator_card, text="↩  Undo layout changes",
                fg_color="#C0392B", text_color="#FFFFFF", hover_color="#A93226",
                font=ui_font(weight="bold"),
                command=self._undo_current_layout
            ).pack(pady=12, padx=16, fill="x")

            self._capture_layout_snapshot()
            if page_num is not None:
                self.render_live_page_preview(page_num)

        # Reveal header + content together so title and page change as one step.
        # Daily restore defers this until the PDF preview has finished drawing.
        if not getattr(self, "_defer_view_reveal", False):
            self._set_header_for_view(view_name, title=None, apply_visibility=True)
            self.view_container.grid(row=1, column=0, sticky="nsew")
            self.update_idletasks()
        else:
            self._defer_view_reveal = False
            self._preview_timer = self.after(10, self._finish_daily_restore_preview)


    def _schedule_section_preview(self, page_num):
        if getattr(self, "_section_preview_job", None):
            try:
                self.after_cancel(self._section_preview_job)
            except Exception:
                pass
        self._section_preview_job = self.after(250, lambda: self.render_live_page_preview(page_num))

    def build_daily_view(self):

        # Reset grid left by Style (equal columns / zero row weights) so the
        # PDF preview is not clipped or vertically centered oddly.
        self.view_container.grid_columnconfigure(0, weight=0, minsize=0)
        self.view_container.grid_columnconfigure(1, weight=1)
        self.view_container.grid_rowconfigure(0, weight=1)
        self.view_container.grid_rowconfigure(1, weight=0)

        self.preview_frame = ctk.CTkFrame(
            self.view_container,
            width=PREVIEW_CANVAS_WIDTH,
            height=PREVIEW_CANVAS_HEIGHT,
            fg_color="#FFFFFF",
            corner_radius=4,
            border_width=1,
            border_color="#D0D5DD"
        )
        self.preview_frame.grid(row=0, column=0, sticky="nsw", padx=(0, 12))
        self.preview_frame.grid_propagate(False)
        # Fixed size so the PDF preview never clips top/bottom when maximized.
        self.preview_frame.configure(width=PREVIEW_CANVAS_WIDTH, height=PREVIEW_CANVAS_HEIGHT)

        # Render and display actual PDF page layout preview

        creator_card = ctk.CTkFrame(self.view_container, fg_color="#FFFFFF", corner_radius=4, border_width=1,
                                    border_color="#DDE1E7")
        creator_card.grid(row=0, column=1, sticky="nsew", padx=(10, 0))

        ctk.CTkLabel(creator_card, text="✎ Layout Options", font=(UI_FONT_FAMILY, 14, "bold"),
                     text_color="#1A2B3C").pack(pady=(15, 10))

        scroll = ctk.CTkScrollableFrame(creator_card, fg_color="transparent")
        scroll.pack(fill="both", expand=True, padx=10, pady=5)
        self._daily_layout_scroll = scroll

        p1_layout_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        p1_layout_frame.pack(fill="x", pady=(0, 15))
        ctk.CTkLabel(p1_layout_frame, text="Layout", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._page1_layout_menu = ModernSelect(
            p1_layout_frame,
            items=["Free Notes", "Split Notes"],
            variable=self.daily_layout_var,
            command=self._on_daily_layout_changed,
        )
        self._page1_layout_menu.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["page1_layout"] = p1_layout_frame

        f_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        f_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(f_frame, text="Focus", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        ctk.CTkSegmentedButton(f_frame, values=["Top 3", "Top 6", "Priorities"], variable=self.daily_focus_var,
                               selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                               unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                               command=lambda val: self.render_live_pdf_preview()).pack(fill="x", pady=(4, 0))
        self._daily_control_frames["focus"] = f_frame

        i_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        i_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(i_frame, text="Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self.daily_indent_btn = ctk.CTkSegmentedButton(
            i_frame, values=["Checkboxes", "Margin", "None"], variable=self.daily_indent_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=lambda val: self.render_live_pdf_preview())
        self.daily_indent_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["indent"] = i_frame

        ns_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        ns_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(ns_frame, text="Notes Style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self.notes_style_btn = ctk.CTkSegmentedButton(
            ns_frame, values=["Lines", "Grid", "Dots"], variable=self.notes_style_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=self._on_notes_style_changed)
        self.notes_style_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["notes_style"] = ns_frame

        # Page-1 Free Notes body style
        fns_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        fns_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(fns_frame, text="Body Style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self.free_notes_style_btn = ctk.CTkSegmentedButton(
            fns_frame, values=["Lines", "Grid", "Dots", "Blank"], variable=self.free_notes_style_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=lambda val: self.render_live_pdf_preview())
        self.free_notes_style_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["free_notes_style"] = fns_frame

        # Free Notes indent (Margin / Checkboxes / Numbered / None) — only meaningful for Lines
        fni_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        fni_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(fni_frame, text="Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self.free_notes_indent_btn = ctk.CTkSegmentedButton(
            fni_frame, values=["Margin", "Checkboxes", "Numbered", "None"],
            variable=self.free_notes_indent_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=lambda val: self.render_live_pdf_preview()
        )
        self.free_notes_indent_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["free_notes_indent"] = fni_frame

        # Daily Reflection prompts
        dr_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        dr_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(dr_frame, text="Prompts", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(0, 2))
        self.daily_prompt_entries = []
        for i, var in enumerate(self.daily_reflection_prompts):
            row = ctk.CTkFrame(dr_frame, fg_color="transparent")
            row.pack(fill="x", pady=3)
            ctk.CTkLabel(row, text=f"{i+1}.", font=(UI_FONT_FAMILY, 12), width=20).pack(side="left")
            e = ctk.CTkEntry(row, textvariable=var)
            e.pack(side="left", fill="x", expand=True)
            e.bind("<KeyRelease>", lambda _e, idx=i: self._on_daily_prompt_edited(idx))
            self.daily_prompt_entries.append(e)
        def _toggle_daily_refl_ending(which):
            if which == "ellipsis" and self.daily_reflection_ellipsis_var.get():
                self.daily_reflection_question_var.set(False)
            elif which == "question" and self.daily_reflection_question_var.get():
                self.daily_reflection_ellipsis_var.set(False)
            try:
                cfg = self._active_daily_cfg()
                cfg["ellipsis"].set(bool(self.daily_reflection_ellipsis_var.get()))
                cfg["question"].set(bool(self.daily_reflection_question_var.get()))
            except Exception:
                pass
            self.render_live_pdf_preview()
        self._daily_ellipsis_sw = ctk.CTkSwitch(
            dr_frame, text="Ellipsis (...)", variable=self.daily_reflection_ellipsis_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=lambda: _toggle_daily_refl_ending("ellipsis")
        )
        self._daily_ellipsis_sw.pack(anchor="w", padx=0, pady=6)
        self._daily_question_sw = ctk.CTkSwitch(
            dr_frame, text="Question mark (?)", variable=self.daily_reflection_question_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=lambda: _toggle_daily_refl_ending("question")
        )
        self._daily_question_sw.pack(anchor="w", padx=0, pady=6)
        ctk.CTkSwitch(
            dr_frame, text="Sunrise and night icons", variable=self.daily_reflection_icons_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=lambda: self.render_live_pdf_preview()
        ).pack(anchor="w", padx=0, pady=6)
        self._daily_control_frames["daily_reflection_prompts"] = dr_frame

        # Split Notes: box position
        sbp_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        sbp_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(sbp_frame, text="Box position", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        # Use page-1 cfg var from the start (rebound per page in _bind_daily_page_controls)
        self.split_box_pos_var = self.daily_page_cfg[1]["split_box_pos"]
        self._split_box_pos_btn = ctk.CTkSegmentedButton(
            sbp_frame, values=["Top", "Bottom"], variable=self.split_box_pos_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=self._on_split_box_pos_changed
        )
        self._split_box_pos_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["split_box_pos"] = sbp_frame

        # Dual-half controls (To do / Diagrams / Ideas)
        dual_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        dual_frame.pack(fill="x", pady=4)
        ctk.CTkLabel(dual_frame, text="Top half — body style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._split_top_style_var = self.daily_page_cfg[1]["split_top_style"]
        self._split_top_style_btn = ctk.CTkSegmentedButton(
            dual_frame, values=["Lines", "Dots", "Grid", "Blank", "Box"],
            variable=self._split_top_style_var,
            command=lambda v: self.render_live_pdf_preview(),
        )
        self._split_top_style_btn.pack(fill="x", pady=(4, 8))
        ctk.CTkLabel(dual_frame, text="Top half — indent (Lines only)", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._split_top_indent_var = self.daily_page_cfg[1]["split_top_indent"]
        self._split_top_indent_btn = ctk.CTkSegmentedButton(
            dual_frame, values=["None", "Checkboxes", "Numbered", "Margin"],
            variable=self._split_top_indent_var,
            command=lambda v: self.render_live_pdf_preview(),
        )
        self._split_top_indent_btn.pack(fill="x", pady=(4, 8))
        ctk.CTkLabel(dual_frame, text="Bottom half — body style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._split_bot_style_var = self.daily_page_cfg[1]["split_bot_style"]
        self._split_bot_style_btn = ctk.CTkSegmentedButton(
            dual_frame, values=["Lines", "Dots", "Grid", "Blank", "Box"],
            variable=self._split_bot_style_var,
            command=lambda v: self.render_live_pdf_preview(),
        )
        self._split_bot_style_btn.pack(fill="x", pady=(4, 8))
        ctk.CTkLabel(dual_frame, text="Bottom half — indent (Lines only)", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._split_bot_indent_var = self.daily_page_cfg[1]["split_bot_indent"]
        self._split_bot_indent_btn = ctk.CTkSegmentedButton(
            dual_frame, values=["None", "Checkboxes", "Numbered", "Margin"],
            variable=self._split_bot_indent_var,
            command=lambda v: self.render_live_pdf_preview(),
        )
        self._split_bot_indent_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["dual_split"] = dual_frame

        # Triple-part controls (Brainstorm)
        tri_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        tri_frame.pack(fill="x", pady=4)
        self._tri_style_vars = []
        self._tri_indent_vars = []
        for pi, label in enumerate(("Part 1", "Part 2", "Part 3"), start=1):
            ctk.CTkLabel(tri_frame, text=f"{label} — body style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            sv = self.daily_page_cfg[1][f"split_p{pi}_style"]
            btn = ctk.CTkSegmentedButton(
                tri_frame, values=["Lines", "Dots", "Grid", "Blank", "Box"],
                variable=sv, command=lambda v: self.render_live_pdf_preview(),
            )
            btn.pack(fill="x", pady=(4, 6))
            self._tri_style_vars.append(sv)
            ctk.CTkLabel(tri_frame, text=f"{label} — indent (Lines only)", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            iv = self.daily_page_cfg[1][f"split_p{pi}_indent"]
            ibtn = ctk.CTkSegmentedButton(
                tri_frame, values=["None", "Checkboxes", "Numbered", "Margin"],
                variable=iv, command=lambda v: self.render_live_pdf_preview(),
            )
            ibtn.pack(fill="x", pady=(4, 8))
            self._tri_indent_vars.append(iv)
        self._daily_control_frames["triple_split"] = tri_frame

        # Learning left-column style
        learn_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        learn_frame.pack(fill="x", pady=4)
        ctk.CTkLabel(learn_frame, text="Left column style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._learning_left_style_var = self.daily_page_cfg[1]["learning_left_style"]
        self._learning_left_style_btn = ctk.CTkSegmentedButton(
            learn_frame, values=["Dots", "Grid"],
            variable=self._learning_left_style_var,
            command=lambda v: self.render_live_pdf_preview(),
        )
        self._learning_left_style_btn.pack(fill="x", pady=(4, 8))
        ctk.CTkLabel(learn_frame, text="Lines indent (right column)", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        # reuses free_notes_indent for right column
        self._daily_control_frames["learning_split"] = learn_frame

        # Tracking activity label
        track_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        track_frame.pack(fill="x", pady=4)
        ctk.CTkLabel(track_frame, text="Activity column label", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._tracking_activity_var = self.daily_page_cfg[1]["tracking_activity_label"]
        entry = ctk.CTkEntry(track_frame, textvariable=self._tracking_activity_var)
        entry.pack(fill="x", pady=(4, 8))
        entry.bind("<KeyRelease>", lambda e: self._schedule_preview_update())
        if "tracking_show_month" not in self.daily_page_cfg[1]:
            self.daily_page_cfg[1]["tracking_show_month"] = ctk.BooleanVar(value=True)
        self._tracking_show_month_var = self.daily_page_cfg[1]["tracking_show_month"]
        ctk.CTkSwitch(
            track_frame,
            text="Show month field",
            variable=self._tracking_show_month_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=lambda: self.render_live_pdf_preview(),
        ).pack(anchor="w", pady=(0, 4))
        # Weekend day color (timeline style: WEEKEND_DATE_SWATCHES, default Charcoal)
        ctk.CTkLabel(track_frame, text="Weekend day color", font=(UI_FONT_FAMILY, 11),
                     text_color="gray").pack(anchor="w", pady=(8, 2))
        self._pack_swatch_row(track_frame, which="tracking_weekend_day", page_num=None)
        self._daily_control_frames["tracking_opts"] = track_frame

        # Project major-tasks number-column fill — same swatch/picker UI as Active tabs
        mt_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        mt_frame.pack(fill="x", pady=4)
        ctk.CTkLabel(mt_frame, text="Major Tasks number column", font=(UI_FONT_FAMILY, 12), text_color="#4B5563").pack(
            anchor="w", padx=4, pady=(4, 4))
        if "project_mt_col" not in self.daily_page_cfg[1]:
            self.daily_page_cfg[1]["project_mt_col"] = ctk.StringVar(value="#BBBBBB")
        self._project_mt_col_var = self.daily_page_cfg[1]["project_mt_col"]
        self._pack_swatch_row(mt_frame, which="project_mt", page_num=None)
        self._daily_control_frames["project_opts"] = mt_frame

        for _k in ("dual_split", "triple_split", "learning_split", "tracking_opts", "project_opts"):
            fr = self._daily_control_frames.get(_k)
            if fr is not None:
                try:
                    fr.pack_forget()
                except Exception:
                    pass

        # Wire widgets to active page (1 by default) so prompts/split are independent
        try:
            self._bind_daily_page_controls()
        except Exception:
            pass


        # ---- Page 2 / 3 controls (bound dynamically to active page) ----
        self._extra_page_label = ctk.CTkLabel(scroll, text="Layout", font=(UI_FONT_FAMILY, 11), text_color="gray")

        ep_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        self._extra_layout_menu = ModernSelect(
            ep_frame, items=["Free Notes", "Split Notes"],
            variable=self.page2_layout_var,  # rebound when page changes
            command=self._on_extra_page_layout_changed
        )
        self._extra_layout_menu.pack(fill="x")
        self._daily_control_frames["extra_layout"] = ep_frame

        ens_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        ctk.CTkLabel(ens_frame, text="Body Style", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._extra_notes_style_btn = ctk.CTkSegmentedButton(
            ens_frame, values=["Lines", "Grid", "Dots", "Blank"], variable=self.page2_notes_style_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=lambda val: self.render_live_pdf_preview())
        self._extra_notes_style_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["extra_notes_style"] = ens_frame

        ei_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        ctk.CTkLabel(ei_frame, text="Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._extra_indent_btn = ctk.CTkSegmentedButton(
            ei_frame, values=["Numbered", "Checkboxes", "Margin", "None"], variable=self.page2_indent_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
            unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
            command=lambda val: self.render_live_pdf_preview())
        self._extra_indent_btn.pack(fill="x", pady=(4, 0))
        self._daily_control_frames["extra_indent"] = ei_frame

        st_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        ctk.CTkLabel(st_frame, text="First Label", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._extra_first_label_entry = ctk.CTkEntry(st_frame, textvariable=self.page2_first_label_var)
        self._extra_first_label_entry.pack(fill="x", pady=(4, 0))
        self._extra_first_label_entry.bind("<KeyRelease>", lambda e: self._schedule_preview_update())
        self._daily_control_frames["structured_time"] = st_frame

        sn_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        ctk.CTkLabel(sn_frame, text="Second Label", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        self._extra_second_label_entry = ctk.CTkEntry(sn_frame, textvariable=self.page2_second_label_var)
        self._extra_second_label_entry.pack(fill="x", pady=(4, 0))
        self._extra_second_label_entry.bind("<KeyRelease>", lambda e: self._schedule_preview_update())
        self._daily_control_frames["structured_notes"] = sn_frame

        # Separate Notes Title switch for page 2/3 (so page 1 Free Notes title is independent)
        self.extra_notes_title_switch = ctk.CTkSwitch(
            scroll, text="Notes Title", variable=self.page2_show_notes_title_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=self.render_live_pdf_preview
        )

        s_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        s_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(s_frame, text="Schedule Start", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        entry = ctk.CTkEntry(s_frame, textvariable=self.daily_start_var)
        entry.pack(fill="x", pady=(4, 0))
        entry.bind("<KeyRelease>", lambda e: self._schedule_preview_update())
        self._daily_control_frames["schedule_start"] = s_frame

        t_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        t_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(t_frame, text="Time Format", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        ctk.CTkSegmentedButton(t_frame, values=["12 Hour", "24 Hour"], variable=self.daily_time_fmt_var,
                               selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                               unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                               command=self._on_daily_time_fmt_changed).pack(fill="x", pady=(4, 0))
        self._daily_control_frames["time_format"] = t_frame

        td_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        td_frame.pack(fill="x", pady=8)
        ctk.CTkLabel(td_frame, text="Time Difference", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
        ctk.CTkSegmentedButton(td_frame, values=["60 mins", "30 mins"], variable=self.daily_time_diff_var,
                               selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                               unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                               command=lambda val: self.render_live_pdf_preview()).pack(fill="x", pady=(4, 0))
        self._daily_control_frames["time_diff"] = td_frame

        self.daily_switches = {}
        for t_name, t_var in self.daily_toggles.items():
            sw = ctk.CTkSwitch(
                scroll, text=t_name, variable=t_var, text_color="#4B5563",
                font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                command=self.render_live_pdf_preview
            )
            sw.pack(anchor="w", padx=0, pady=8)
            self.daily_switches[t_name] = sw

        self.notes_title_switch = ctk.CTkSwitch(
            scroll, text="Notes Title", variable=self.show_notes_title_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=self.render_live_pdf_preview
        )
        # packed/hidden by layout UI
        self.daily_switches["Notes Title"] = self.notes_title_switch
        if hasattr(self, "extra_notes_title_switch"):
            self.daily_switches["Extra Notes Title"] = self.extra_notes_title_switch
        # Energy / Weather removed from Smart Notebook — no switches created
        self.energy_switch = None
        self.weather_switch = None

        self._apply_daily_layout_ui(self.daily_layout_var.get())

        # Color controls always sit below layout options (re-packed when page 1/2/3 changes)
        self._daily_colors_frame = ctk.CTkFrame(scroll, fg_color="transparent")
        self._daily_colors_frame.pack(fill="x", pady=(12, 0))
        ctk.CTkLabel(self._daily_colors_frame, text="Colors", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w", pady=(0, 2))
        self._build_color_controls(self._daily_colors_frame, page_num=None)

        ctk.CTkButton(
            creator_card, text="↩  Undo layout changes",
            fg_color="#C0392B", text_color="#FFFFFF", hover_color="#A93226",
            font=ui_font(weight="bold"),
            command=self._undo_current_layout
        ).pack(pady=15, padx=20, fill="x")

        # Snapshot baseline for this daily page so Undo is page-specific (1 / 2 / 3 independent)
        self._capture_layout_snapshot()
        # Build the PDF only AFTER the entire UI has finished drawing
        self._preview_timer = self.after(50, self.render_live_pdf_preview)

    def _on_daily_preview_page_changed(self, value):
        try:
            self._save_active_daily_cfg_from_ui()
        except Exception:
            pass
        try:
            self.daily_preview_page = int(value)
        except Exception:
            self.daily_preview_page = 1
        try:
            self._bind_daily_page_controls()
        except Exception:
            pass
        try:
            self.daily_preview_page = int(value)
        except Exception:
            self.daily_preview_page = 1
        self.daily_page_var.set(str(self.daily_preview_page))
        # Update button styles
        if hasattr(self, "_daily_page_btns"):
            for p, b in self._daily_page_btns.items():
                if p == str(self.daily_preview_page):
                    b.configure(fg_color="#2F5F86", text_color="#FFFFFF", hover_color="#254D6E")
                else:
                    b.configure(fg_color="#EEF0F4", text_color="#1A2B3C", hover_color="#E7E9EF")
        # Pages 1–5 share the same Layout Options (all layouts).
        self._apply_daily_layout_ui(self.daily_layout_var.get())
        # Baseline for this page if we have not snapshotted it yet this session
        if not hasattr(self, "_layout_snapshots"):
            self._layout_snapshots = {}
        key = self._layout_snapshot_key()
        if key not in self._layout_snapshots:
            self._capture_layout_snapshot()
        self.render_live_pdf_preview()

    def _active_extra_page(self):
        pg = int(getattr(self, "daily_preview_page", 1) or 1)
        if pg >= 3:
            return pg if pg in (3, 4, 5) else 3
        return 2

    def _extra_vars_for_page(self, page):
        """Layout vars for sub-pages 2–5 (page 1 uses the main daily controls)."""
        page = int(page or 2)
        if page not in (2, 3, 4, 5):
            page = 2
        # Prefer live section_page_cfg so section switches stay independent
        sec = int(getattr(self, "current_section_page", 1) or 1)
        cfg = self.section_page_cfg.get(sec, {}).get(page)
        if cfg is not None:
            return {
                "layout": cfg["layout"],
                "style": cfg["free_notes_style"],
                "indent": cfg["free_notes_indent"],
                "first": cfg["first_label"],
                "second": cfg["second_label"],
                "notes_title": cfg["show_notes_title"],
                "energy": cfg["show_energy"],
                "weather": cfg["show_weather"],
            }
        # Fallback to pageN_* aliases
        attr = {
            2: "page2", 3: "page3", 4: "page4", 5: "page5"
        }[page]
        return {
            "layout": getattr(self, f"{attr}_layout_var"),
            "style": getattr(self, f"{attr}_notes_style_var"),
            "indent": getattr(self, f"{attr}_indent_var"),
            "first": getattr(self, f"{attr}_first_label_var"),
            "second": getattr(self, f"{attr}_second_label_var"),
            "notes_title": getattr(self, f"{attr}_show_notes_title_var"),
            "energy": self.show_energy_var,
            "weather": self.show_weather_var,
        }

    def _bind_extra_controls_to_page(self, page):
        """Point UI controls at page 2 or page 3 variables (independent)."""
        v = self._extra_vars_for_page(page)
        if hasattr(self, "_extra_layout_menu"):
            self._extra_layout_menu.configure(variable=v["layout"])
        if hasattr(self, "_extra_notes_style_btn"):
            self._extra_notes_style_btn.configure(variable=v["style"])
        if hasattr(self, "_extra_indent_btn"):
            self._extra_indent_btn.configure(variable=v["indent"])
        if hasattr(self, "_extra_first_label_entry"):
            self._extra_first_label_entry.configure(textvariable=v["first"])
        if hasattr(self, "_extra_second_label_entry"):
            self._extra_second_label_entry.configure(textvariable=v["second"])
        if hasattr(self, "extra_notes_title_switch"):
            self.extra_notes_title_switch.configure(variable=v["notes_title"])
        self.show_energy_var.set(v["energy"].get())
        self.show_weather_var.set(v["weather"].get())

    def _on_extra_page_layout_changed(self, layout):
        page = self._active_extra_page()
        try:
            self.daily_page_cfg[page]["layout"].set(layout)
        except Exception:
            pass
        # Keep the named page2/page3 vars in sync (aliases, but set both for safety)
        try:
            if page == 3:
                self.page3_layout_var.set(layout)
            else:
                self.page2_layout_var.set(layout)
        except Exception:
            pass
        self._apply_extra_page_controls()
        self.render_live_pdf_preview()

    def _apply_extra_page_controls(self):
        """Show Free Notes vs Structured Log controls for the active page (2 or 3)."""
        frames = getattr(self, "_daily_control_frames", {})
        def _show(w):
            if w and w.winfo_exists():
                w.pack(fill="x", pady=5)
        def _hide(w):
            if w and w.winfo_exists():
                w.pack_forget()
        def _show_sw(name):
            sw = self.daily_switches.get(name)
            if sw and sw.winfo_exists():
                sw.pack(anchor="w", padx=0, pady=8)
        def _hide_sw(name):
            sw = self.daily_switches.get(name)
            if sw and sw.winfo_exists():
                sw.pack_forget()

        page = self._active_extra_page()
        # Page 1 owns a separate Body Style / Indent pair. Hide those frames
        # before showing the page 2/3 pair to prevent duplicate controls.
        _hide(frames.get("free_notes_style"))
        _hide(frames.get("free_notes_indent"))
        self._bind_extra_controls_to_page(page)
        v = self._extra_vars_for_page(page)
        layout = v["layout"].get()

        # Pack order for Free Notes: Layout → Body Style → Indent → Notes Title
        # For Structured Log: Layout → First Label → Second Label
        # Always re-pack Colors last so newly shown controls never land below Colors.
        if layout == "Structured Log":
            _hide(frames.get("extra_notes_style"))
            _hide(frames.get("extra_indent"))
            _hide_sw("Extra Notes Title")
            _hide_sw("Notes Title")
            _hide_sw("Energy")
            _hide_sw("Weather")
            _show(frames.get("structured_time"))
            _show(frames.get("structured_notes"))
        else:
            _hide(frames.get("structured_time"))
            _hide(frames.get("structured_notes"))
            _hide_sw("Notes Title")
            _hide_sw("Energy")
            _hide_sw("Weather")
            _show(frames.get("extra_notes_style"))
            _show(frames.get("extra_indent"))
            # Energy / Weather removed from notebook layouts — never pack them.
            sw = self.daily_switches.get("Extra Notes Title")
            if sw and sw.winfo_exists():
                sw.configure(state=("disabled" if self._notes_title_locked() else "normal"))
                sw.pack(anchor="w", padx=0, pady=8)
        self._repack_daily_colors()

    def _on_daily_layout_changed(self, layout):
        try:
            self._save_active_daily_cfg_from_ui()
            self._active_daily_cfg()["layout"].set(layout)
        except Exception:
            pass
        # Defaults applied only when the user changes layout
        if layout == "Tasks & Schedule":
            self.daily_toggles["Reminders"].set(True)
            self.daily_toggles["Diet Plan"].set(False)
        elif layout in ("Full Tasks", "Tasks & Notes"):
            self.daily_toggles["Reminders"].set(False)
            self.daily_toggles["Diet Plan"].set(False)
        elif layout == "Free Notes":
            self.daily_indent_var.set("None")
        self._apply_daily_layout_ui(layout)
        self.render_live_pdf_preview()

    def _notes_title_locked(self):
        """Notes Title is only available when BOTH Energy and Weather are off."""
        return bool(self.show_energy_var.get() or self.show_weather_var.get())

    def _sync_notes_title_lock(self, clear_title=False):
        """Enable/disable the visible Notes Title switch (pages 1-3) per the rule above."""
        locked = self._notes_title_locked()
        if locked and clear_title:
            try:
                self.show_notes_title_var.set(False)
            except Exception:
                pass
        for name in ("Notes Title", "Extra Notes Title"):
            sw = getattr(self, "daily_switches", {}).get(name)
            if sw is not None and sw.winfo_exists():
                sw.configure(state=("disabled" if locked else "normal"))

    def _on_daily_energy_changed(self):
        self._sync_notes_title_lock(clear_title=True)
        self.render_live_pdf_preview()

    def _on_daily_weather_changed(self):
        self._sync_notes_title_lock(clear_title=True)
        self.render_live_pdf_preview()

    def _on_notes_style_changed(self, style):
        # Lines → show NOTES title; Grid/Dots → hide
        self.show_notes_title_var.set(style == "Lines")
        self.render_live_pdf_preview()

    def _repack_daily_colors(self):
        """Keep Colors block under layout options when page 1/2/3 controls are re-packed."""
        fr = getattr(self, "_daily_colors_frame", None)
        if fr and fr.winfo_exists():
            fr.pack_forget()
            fr.pack(fill="x", pady=(12, 0))
        # The Layout Options scroll area changes height whenever controls are
        # shown/hidden (e.g. switching daily pages 1 -> 2/3). If the view was
        # scrolled near the bottom, the underlying canvas keeps its old
        # scroll position/region and the (now shorter or reshuffled) content
        # can end up scrolled out of view until the user manually scrolls,
        # which nudges customtkinter into recalculating. Force that
        # recalculation immediately and snap back to the top instead.
        scroll_frame = getattr(self, "_daily_layout_scroll", None)
        if scroll_frame is not None and scroll_frame.winfo_exists():
            try:
                scroll_frame.update_idletasks()
                parent_canvas = getattr(scroll_frame, "_parent_canvas", None)
                if parent_canvas is not None:
                    parent_canvas.configure(scrollregion=parent_canvas.bbox("all"))
                    parent_canvas.yview_moveto(0)
                if hasattr(scroll_frame, "_check_if_scrollbar_needed"):
                    scroll_frame._check_if_scrollbar_needed()
            except Exception:
                pass

    def _ensure_daily_adhd_controls(self):
        """Show ADHD layout options inside Daily Plan when ADHD-as-daily is on.

        Matches the optional ADHD Planner section: Layout = ADHD Planner only,
        then the same schedule / wins / rewards controls.
        """
        scroll = None
        frames = getattr(self, "_daily_control_frames", {})
        for key in ("page1_layout", "extra_layout", "indent"):
            w = frames.get(key)
            if w is not None and w.winfo_exists():
                scroll = w.master
                break
        if scroll is None:
            return
        host = getattr(self, "_daily_adhd_frame", None)
        if host is None or not host.winfo_exists():
            host = ctk.CTkFrame(scroll, fg_color="transparent")
            self._daily_adhd_frame = host

            # Layout (fixed, same pattern as other single-layout sections)
            p_layout_frame = ctk.CTkFrame(host, fg_color="transparent")
            p_layout_frame.pack(fill="x", pady=(0, 15))
            ctk.CTkLabel(
                p_layout_frame, text="Layout", font=(UI_FONT_FAMILY, 11), text_color="gray"
            ).pack(anchor="w")
            if not hasattr(self, "_adhd_daily_layout_var"):
                self._adhd_daily_layout_var = ctk.StringVar(value="ADHD Planner")
            else:
                self._adhd_daily_layout_var.set("ADHD Planner")
            ModernSelect(
                p_layout_frame,
                items=["ADHD Planner"],
                variable=self._adhd_daily_layout_var,
            ).pack(fill="x", pady=(4, 0))

            # Schedule Start
            ss = ctk.CTkFrame(host, fg_color="transparent")
            ss.pack(fill="x", pady=8)
            ctk.CTkLabel(ss, text="Schedule Start", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            e = ctk.CTkEntry(ss, textvariable=self.adhd_start_var, width=60)
            e.pack(fill="x", pady=(4, 0))
            e.bind("<KeyRelease>", lambda _e: self._schedule_preview_update())

            # Time Format
            tf = ctk.CTkFrame(host, fg_color="transparent")
            tf.pack(fill="x", pady=8)
            ctk.CTkLabel(tf, text="Time Format", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            ctk.CTkSegmentedButton(
                tf, values=["12 Hour", "24 Hour"], variable=self.adhd_time_fmt_var,
                selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                command=lambda _v: self.render_live_pdf_preview()
            ).pack(fill="x", pady=(4, 0))

            # Time Difference
            td = ctk.CTkFrame(host, fg_color="transparent")
            td.pack(fill="x", pady=8)
            ctk.CTkLabel(td, text="Time Difference", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            ctk.CTkSegmentedButton(
                td, values=["60 mins", "30 mins"], variable=self.adhd_time_diff_var,
                selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                command=lambda _v: self.render_live_pdf_preview()
            ).pack(fill="x", pady=(4, 0))

            ctk.CTkSwitch(
                host, text="Show Small Wins", variable=self.adhd_show_small_wins_var,
                text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                command=self.render_live_pdf_preview
            ).pack(anchor="w", pady=4)
            swi = ctk.CTkFrame(host, fg_color="transparent")
            swi.pack(fill="x", pady=8)
            ctk.CTkLabel(swi, text="Small Wins Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            ctk.CTkSegmentedButton(
                swi, values=["None", "Numbered", "Checkboxes"], variable=self.adhd_small_wins_indent_var,
                selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                command=lambda _v: self.render_live_pdf_preview()
            ).pack(fill="x", pady=(4, 0))

            ctk.CTkSwitch(
                host, text="Show My Rewards", variable=self.adhd_show_rewards_var,
                text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                command=self.render_live_pdf_preview
            ).pack(anchor="w", pady=4)
            rwi = ctk.CTkFrame(host, fg_color="transparent")
            rwi.pack(fill="x", pady=8)
            ctk.CTkLabel(rwi, text="My Rewards Indent", font=(UI_FONT_FAMILY, 11), text_color="gray").pack(anchor="w")
            ctk.CTkSegmentedButton(
                rwi, values=["None", "Numbered", "Checkboxes"], variable=self.adhd_rewards_indent_var,
                selected_color="#5B87B0", selected_hover_color="#4E789E", unselected_color="#FFFFFF",
                unselected_hover_color="#F3F5F8", text_color="#1A2B3C",
                command=lambda _v: self.render_live_pdf_preview()
            ).pack(fill="x", pady=(4, 0))

            ctk.CTkLabel(
                host,
                text="Extend Brain Dump requires Small Wins or My Rewards off",
                font=(UI_FONT_FAMILY, 11), text_color="#888888"
            ).pack(anchor="w", pady=(6, 0))
            ctk.CTkSwitch(
                host, text="Extend Brain Dump", variable=self.adhd_extend_brain_dump_var,
                text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
                command=self.render_live_pdf_preview
            ).pack(anchor="w", pady=4)

        try:
            host.pack_forget()
        except Exception:
            pass
        host.pack(fill="x", pady=(0, 8))

    def _hide_daily_adhd_controls(self):
        host = getattr(self, "_daily_adhd_frame", None)
        if host is not None and host.winfo_exists():
            try:
                host.pack_forget()
            except Exception:
                pass



    def _refresh_section_layout_menu(self, section_id):
        """Put this section's layouts in the Layout dropdown; keep this section's saved layout."""
        layouts = list(SECTION_LAYOUTS.get(section_id, ["Free Notes", "Split Notes"]))
        layouts = [x for x in layouts if x != "Daily Reflection"]
        if section_id != "projects":
            layouts = [x for x in layouts if x != "Project"]
        if section_id != "tracking":
            layouts = [x for x in layouts if x != "Tracking"]
        if section_id in ("notes", "tasks", "todo", "diagrams"):
            layouts = [x for x in layouts if x != "Structured Log"]
        if not layouts:
            layouts = ["Free Notes"]

        # Always read the layout from THIS section's page cfg — never from a
        # stale daily_layout_var still bound to the previous section.
        sec_pg = SECTION_ID_TO_PAGE.get(section_id) or getattr(self, "current_section_page", 1)
        sub = int(getattr(self, "daily_preview_page", 1) or 1)
        if sub not in (1, 2, 3, 4, 5):
            sub = 1
        saved = None
        try:
            cfg = self.section_page_cfg.get(sec_pg, {}).get(sub)
            if cfg and "layout" in cfg:
                saved = cfg["layout"].get()
        except Exception:
            saved = None
        if not saved or saved not in layouts:
            saved = layouts[0]
            try:
                if cfg and "layout" in cfg:
                    cfg["layout"].set(saved)
            except Exception:
                pass

        # Point the shared alias at this section's layout var BEFORE touching the menu
        try:
            if cfg and "layout" in cfg:
                self.daily_layout_var = cfg["layout"]
        except Exception:
            pass

        try:
            menu = getattr(self, "_page1_layout_menu", None)
            if menu is not None:
                try:
                    menu.configure(values=layouts, variable=self.daily_layout_var)
                except Exception:
                    try:
                        menu.configure(values=layouts)
                    except Exception:
                        pass
                try:
                    menu.set(saved)
                except Exception:
                    pass
            extra = getattr(self, "_extra_layout_menu", None)
            if extra is not None:
                try:
                    extra.configure(values=layouts)
                except Exception:
                    pass
            try:
                self._apply_daily_layout_ui(saved)
            except Exception:
                pass
        except Exception:
            pass

    def _section_layout_kwargs(self, section_id, pcfg=None, page_num=1):
        """Extra draw_daily_page_geometry kwargs driven by section type + page cfg."""
        sid = section_id or ""
        pcfg = pcfg or {}
        def _g(key, default=None):
            v = pcfg.get(key)
            try:
                return v.get() if v is not None else default
            except Exception:
                return default
        dual = sid in ("todo", "diagrams", "ideas")
        triple = sid == "brainstorm"
        learning = sid == "learning"
        return dict(
            dual_split=dual,
            triple_split=triple,
            learning_split=learning,
            split_top_style=_g("split_top_style", "Lines"),
            split_top_indent=_g("split_top_indent", "None"),
            split_bot_style=_g("split_bot_style", "Dots"),
            split_bot_indent=_g("split_bot_indent", "None"),
            split_p1_style=_g("split_p1_style", "Box"),
            split_p1_indent=_g("split_p1_indent", "None"),
            split_p2_style=_g("split_p2_style", "Box"),
            split_p2_indent=_g("split_p2_indent", "None"),
            split_p3_style=_g("split_p3_style", "Box"),
            split_p3_indent=_g("split_p3_indent", "None"),
            learning_left_style=_g("learning_left_style", "Dots"),
            tracking_activity_label=_g("tracking_activity_label", "ACTIVITY"),
            tracking_weekend_day_color=_g("tracking_weekend_day_color", "#333333"),
            tracking_show_month=_g("tracking_show_month", True),
            section_id=sid,
            entry_no=int(page_num or 1),
            project_mt_col=_g("project_mt_col", "#BBBBBB"),
        )

    def _apply_daily_layout_ui(self, layout):
        # Notebook: energy / weather / sunrise-night routines are never offered
        try:
            for _name in ("Energy", "Weather", "Morning Routine", "Evening Routine", "Swap Routines"):
                sw = (getattr(self, "daily_switches", {}) or {}).get(_name)
                if sw is not None and sw.winfo_exists():
                    sw.pack_forget()
            self.show_energy_var.set(False)
            self.show_weather_var.set(False)
            if "Morning Routine" in getattr(self, "daily_toggles", {}):
                self.daily_toggles["Morning Routine"].set(False)
            if "Evening Routine" in getattr(self, "daily_toggles", {}):
                self.daily_toggles["Evening Routine"].set(False)
            if "Swap Routines" in getattr(self, "daily_toggles", {}):
                self.daily_toggles["Swap Routines"].set(False)
        except Exception:
            pass

        """Show/hide Layout Options controls based on daily layout."""
        frames = getattr(self, "_daily_control_frames", {})
        switches = getattr(self, "daily_switches", {})

        def _show(w):
            if w and w.winfo_exists():
                w.pack(fill="x", pady=5)

        def _hide(w):
            if w and w.winfo_exists():
                w.pack_forget()

        def _show_sw(name):
            sw = switches.get(name)
            if sw and sw.winfo_exists():
                sw.pack(anchor="w", padx=0, pady=8)

        def _hide_sw(name):
            sw = switches.get(name)
            if sw and sw.winfo_exists():
                sw.pack_forget()

        def _indent_full():
            if hasattr(self, "daily_indent_btn") and self.daily_indent_btn.winfo_exists():
                self.daily_indent_btn.configure(values=["Numbered", "Checkboxes", "Margin", "None"])

        def _indent_no_check(default=None):
            if hasattr(self, "daily_indent_btn") and self.daily_indent_btn.winfo_exists():
                self.daily_indent_btn.configure(values=["None", "Margin"])
                if self.daily_indent_var.get() not in ("Margin", "None"):
                    self.daily_indent_var.set(default or "None")

        # Journal product: shared layout options for daily pages 1–3
        _hide_sw("Notes Title")
        _hide(frames.get("free_notes_style"))
        for key in ("extra_layout", "extra_notes_style", "extra_indent", "structured_time", "structured_notes",
                    "focus", "indent", "schedule_start", "time_format", "time_diff", "notes_style"):
            _hide(frames.get(key))
        if hasattr(self, "_extra_page_label") and self._extra_page_label.winfo_exists():
            self._extra_page_label.pack_forget()
        for name in list(getattr(self, "daily_toggles", {}).keys()) + ["Notes Title", "Extra Notes Title", "Energy", "Weather"]:
            _hide_sw(name)
        self._hide_daily_adhd_controls()

        _show(frames.get("page1_layout"))
        # Hide reflection / free-notes / structured / split specific frames first
        for key in ("daily_reflection_prompts", "free_notes_style", "free_notes_indent",
                    "structured_time", "structured_notes", "split_box_pos", "notes_title_sw"):
            _hide(frames.get(key))
        sw = self.daily_switches.get("Notes Title")
        if sw and sw.winfo_exists():
            sw.pack_forget()

        # Always hide advanced split frames first
        for key in ("dual_split", "triple_split", "learning_split", "tracking_opts", "project_opts", "split_box_pos"):
            _hide(frames.get(key))

        if layout == "Daily Reflection":
            _show(frames.get("daily_reflection_prompts"))
            for name in ("Energy", "Weather", "Morning Routine", "Evening Routine", "Swap Routines"):
                _hide_sw(name)
            self._repack_daily_colors()
            return
        if layout == "Free Notes":
            _show(frames.get("free_notes_style"))
            _show(frames.get("free_notes_indent"))
            if sw and sw.winfo_exists():
                sw.configure(state=("disabled" if self._notes_title_locked() else "normal"))
                sw.pack(anchor="w", padx=0, pady=8)
            for name in ("Energy", "Weather", "Morning Routine", "Evening Routine", "Swap Routines"):
                _hide_sw(name)
            self._repack_daily_colors()
            return
        if layout == "Structured Log":
            _show(frames.get("structured_time"))
            _show(frames.get("structured_notes"))
            self._repack_daily_colors()
            return
        if layout == "Tracking":
            _show(frames.get("tracking_opts"))
            self._repack_daily_colors()
            return
        if layout == "Project":
            _show(frames.get("project_opts"))
            self._repack_daily_colors()
            return
        if layout == "Split Notes":
            sid = ""
            try:
                sid = SECTION_PAGE_IDS.get(int(getattr(self, "current_section_page", 1) or 1), {}).get("id", "")
            except Exception:
                pass
            if sid == "brainstorm":
                _show(frames.get("triple_split"))
            elif sid == "learning":
                _show(frames.get("learning_split"))
                _show(frames.get("free_notes_indent"))
            elif sid in ("todo", "diagrams", "ideas"):
                _show(frames.get("dual_split"))
            else:
                # Classic split notes (box + lines)
                _show(frames.get("split_box_pos"))
                _show(frames.get("free_notes_style"))
            self._repack_daily_colors()
            return
        self._repack_daily_colors()
        return

        # Page 1: ensure page-1 layout menu is visible
        self._hide_daily_adhd_controls()
        _show(frames.get("page1_layout"))
        # Hide page2/3-only notes title switch
        sw = self.daily_switches.get("Extra Notes Title")
        if sw and sw.winfo_exists():
            sw.pack_forget()
        # Will repack colors after layout-specific controls below


        if layout == "Full Tasks":
            _show(frames.get("focus"))
            _show(frames.get("indent"))
            _hide(frames.get("schedule_start"))
            _hide(frames.get("time_format"))
            _hide(frames.get("time_diff"))
            _hide(frames.get("notes_style"))
            _show_sw("Priorities")
            _show_sw("Reminders")
            _show_sw("Diet Plan")
            _hide_sw("Time Block Grid")
            _hide_sw("Morning Routine")
            _hide_sw("Evening Routine")
            _hide_sw("Swap Routines")
            _indent_full()

        elif layout == "Full Schedule":
            _hide(frames.get("focus"))
            _show(frames.get("indent"))
            _show(frames.get("schedule_start"))
            _show(frames.get("time_format"))
            _show(frames.get("time_diff"))
            _hide(frames.get("notes_style"))
            _hide_sw("Priorities")
            _hide_sw("Reminders")
            _hide_sw("Diet Plan")
            _show_sw("Time Block Grid")
            _show_sw("Morning Routine")
            _show_sw("Evening Routine")
            _show_sw("Swap Routines")
            _indent_no_check()

        elif layout == "Free Notes":
            _hide(frames.get("focus"))
            _show(frames.get("indent"))
            _hide(frames.get("schedule_start"))
            _hide(frames.get("time_format"))
            _hide(frames.get("time_diff"))
            _hide(frames.get("notes_style"))
            _show(frames.get("free_notes_style"))
            _hide_sw("Priorities")
            _hide_sw("Reminders")
            _hide_sw("Diet Plan")
            _hide_sw("Time Block Grid")
            _hide_sw("Morning Routine")
            _hide_sw("Evening Routine")
            _hide_sw("Swap Routines")
            _show_sw("Notes Title")
            if hasattr(self, "daily_indent_btn") and self.daily_indent_btn.winfo_exists():
                self.daily_indent_btn.configure(values=["Numbered", "Checkboxes", "Margin", "None"])
                if self.daily_indent_var.get() not in ("Numbered", "Checkboxes", "Margin", "None"):
                    self.daily_indent_var.set("None")
            self.daily_indent_var.set("None")

        elif layout == "Tasks & Notes":
            _show(frames.get("focus"))
            _show(frames.get("indent"))
            _hide(frames.get("schedule_start"))
            _hide(frames.get("time_format"))
            _hide(frames.get("time_diff"))
            _show(frames.get("notes_style"))
            _show_sw("Priorities")
            _show_sw("Reminders")
            _show_sw("Diet Plan")
            _hide_sw("Time Block Grid")
            _hide_sw("Morning Routine")
            _hide_sw("Evening Routine")
            _hide_sw("Swap Routines")
            _hide_sw("Notes Title")
            _indent_full()
            # Title automatic: Lines → on, Grid/Dots → off
            self.show_notes_title_var.set(self.notes_style_var.get() == "Lines")

        elif layout == "Schedule & Notes":
            _hide(frames.get("focus"))
            _show(frames.get("indent"))
            _show(frames.get("schedule_start"))
            _show(frames.get("time_format"))
            _show(frames.get("time_diff"))
            _show(frames.get("notes_style"))
            _hide_sw("Priorities")
            _hide_sw("Reminders")
            _hide_sw("Diet Plan")
            _show_sw("Time Block Grid")
            _show_sw("Morning Routine")
            _show_sw("Evening Routine")
            _show_sw("Swap Routines")
            _hide_sw("Notes Title")
            _indent_no_check(default="Margin")
            self.show_notes_title_var.set(self.notes_style_var.get() == "Lines")

        elif layout == "Timeline Grid":
            _hide(frames.get("focus"))
            _hide(frames.get("indent"))
            _show(frames.get("schedule_start"))
            _show(frames.get("time_format"))
            _hide(frames.get("time_diff"))
            _hide(frames.get("notes_style"))
            _hide_sw("Priorities")
            _hide_sw("Reminders")
            _hide_sw("Diet Plan")
            _hide_sw("Time Block Grid")
            _hide_sw("Morning Routine")
            _hide_sw("Evening Routine")
            _hide_sw("Swap Routines")
            try:
                if int(self.daily_start_var.get()) == 6:
                    self.daily_start_var.set("12")
            except Exception:
                self.daily_start_var.set("12")

        elif layout == "Dot Grid":
            _hide(frames.get("focus"))
            _hide(frames.get("indent"))
            _hide(frames.get("schedule_start"))
            _hide(frames.get("time_format"))
            _hide(frames.get("time_diff"))
            _hide(frames.get("notes_style"))
            _hide_sw("Priorities")
            _hide_sw("Reminders")
            _hide_sw("Diet Plan")
            _hide_sw("Time Block Grid")
            _hide_sw("Morning Routine")
            _hide_sw("Evening Routine")
            _hide_sw("Swap Routines")

        else:  # Tasks & Schedule
            _show(frames.get("focus"))
            _show(frames.get("indent"))
            _show(frames.get("schedule_start"))
            _show(frames.get("time_format"))
            _show(frames.get("time_diff"))
            _hide(frames.get("notes_style"))
            for name in ("Priorities", "Reminders", "Diet Plan", "Time Block Grid"):
                _show_sw(name)
            for name in ("Morning Routine", "Evening Routine", "Swap Routines", "Energy", "Weather"):
                _hide_sw(name)
            _indent_full()

        # Hard-block notebook-removed options (must run after every layout branch)
        for name in ("Energy", "Weather", "Morning Routine", "Evening Routine", "Swap Routines"):
            _hide_sw(name)
        try:
            self.show_energy_var.set(False)
            self.show_weather_var.set(False)
        except Exception:
            pass

        self._repack_daily_colors()

    def render_live_pdf_preview(self):
        ensure_planner_fonts()
        try:
            global PLANNER_ACADEMIC_YEAR, PLANNER_COVER_YEAR_RANGE
            PLANNER_ACADEMIC_YEAR = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            PLANNER_COVER_YEAR_RANGE = (
                bool(getattr(self, "cover_year_range_var", None) and self.cover_year_range_var.get())
                and not PLANNER_ACADEMIC_YEAR
            )
        except Exception:
            pass
        if not hasattr(self, "preview_frame"):
            return

        if not self.preview_frame.winfo_exists():
            return

        # Clear previous preview
        for w in self.preview_frame.winfo_children():
            w.destroy()

        import tempfile as _tempfile
        _fd, temp_path = _tempfile.mkstemp(prefix="gdverse_daily_preview_", suffix=".pdf")
        os.close(_fd)

        try:
            # Same dynamic configuration as final generation
            selected_optional = [
                p for p, var in self.optional_vars.items() if var.get()
            ]
            # Always include permanent Entries Index
            selected_optional = list(set(selected_optional) | set(MANDATORY_SECTION_PAGES))
            if not any(p in OPTIONAL_SECTION_PAGES for p in selected_optional):
                notes_pg = SECTION_ID_TO_PAGE.get("notes")
                if notes_pg:
                    selected_optional.append(notes_pg)
            global PLANNER_ADHD_AS_DAILY
            PLANNER_ADHD_AS_DAILY = False

            if hasattr(self, "daily_switches") and "Swap Routines" in self.daily_switches:
                swap_switch = self.daily_switches["Swap Routines"]
                if swap_switch.winfo_exists():  # <-- This single line stops the crash!
                    if self.daily_toggles["Morning Routine"].get() or self.daily_toggles["Evening Routine"].get():
                        swap_switch.configure(state="normal")
                    else:
                        swap_switch.configure(state="disabled")
                        self.daily_toggles["Swap Routines"].set(False)

            build_dynamic_configs(selected_optional)

            # ==========================================
            # CREATE THE VECTOR OVERLAY
            # ==========================================

            current_date = planner_range_start(self.selected_year)
            page_num = getattr(self, "daily_preview_page", 1)
            if PLANNER_ADHD_AS_DAILY:
                page_num = 1
                self.daily_preview_page = 1

            pdf = canvas.Canvas(
                temp_path,
                pagesize=(WIDTH, HEIGHT)
            )
            _FORM_CACHE.clear()

            # Same drawing order as final generation
            _ty = int(getattr(self, "selected_year", current_date.year) or current_date.year)
            _sec_pg = int(getattr(self, "current_section_page", 1) or 1)
            _sec = SECTION_PAGE_IDS.get(_sec_pg, {})
            _sec_name = _sec.get("name", "Notes")
            _entry = int(getattr(self, "daily_preview_page", 1) or 1)
            draw_sidebar_tabs(
                pdf, current_date, page_num, target_year=_ty,
                active_pages=selected_optional, active_section_page=_sec_pg,
            )
            begin_content_shift(pdf)
            draw_top_right_icons(pdf, current_date, _sec_pg)
            draw_header_dates(
                pdf, current_date, page_num, target_year=_ty,
                section_name=_sec_name, entry_no=_entry, active_section_page=_sec_pg,
            )

            # Safely capture integer override
            try:
                sched_val = int(self.daily_start_var.get())
            except ValueError:
                sched_val = 6

            try:
                self._save_active_daily_cfg_from_ui()
            except Exception:
                pass
            _pcfg = self.daily_page_cfg.get(int(getattr(self, "daily_preview_page", 1) or 1), None)
            layout = (_pcfg["layout"].get() if _pcfg else self.daily_layout_var.get())
            # Active-page options (pages 1–3 fully independent)
            _fn_style = (_pcfg["free_notes_style"].get() if _pcfg else self.free_notes_style_var.get())
            _fn_indent = (_pcfg["free_notes_indent"].get() if _pcfg else self.free_notes_indent_var.get())
            _show_notes_title = (_pcfg["show_notes_title"].get() if _pcfg else self.show_notes_title_var.get())
            _show_energy = (_pcfg["show_energy"].get() if _pcfg else self.show_energy_var.get())
            _show_weather = (_pcfg["show_weather"].get() if _pcfg else self.show_weather_var.get())
            _first_lab = (_pcfg["first_label"].get() if _pcfg else "TIME")
            _second_lab = (_pcfg["second_label"].get() if _pcfg else "NOTES")
            _split_top = ((_pcfg["split_box_pos"].get() if _pcfg else "Top") == "Top")
            _prompts = [p.get() for p in _pcfg["prompts"]] if _pcfg else [v.get() for v in self.daily_reflection_prompts]
            _ellip = (_pcfg["ellipsis"].get() if _pcfg else self.daily_reflection_ellipsis_var.get())
            _quest = (_pcfg["question"].get() if _pcfg else self.daily_reflection_question_var.get())
            _icons = (_pcfg["icons"].get() if _pcfg else self.daily_reflection_icons_var.get())

            _skip_daily_layout = (
                _sec.get("id") == "entries_index" or _sec_pg in MANDATORY_SECTION_PAGES
            )
            if _skip_daily_layout:
                draw_daily_notes_index_elements(
                    pdf, current_date, 21, force=True,
                    entry_page=int(getattr(self, "daily_preview_page", 1) or 1),
                )
                draw_navigation_buttons(
                    pdf, active_button=int(getattr(self, "daily_preview_page", 1) or 1), centered=True,
                )
                draw_page_chrome(pdf, 1, current_date=current_date, target_year=_ty)
                end_content_shift(pdf)
                # Continue to pdf.save() below (non-index draws are gated)

            show_prio = (
                self.daily_toggles["Priorities"].get()
                if layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes")
                else False
            )
            show_rem = (
                self.daily_toggles["Reminders"].get()
                if layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes")
                else False
            )
            show_sched = layout in ("Tasks & Schedule", "Full Schedule", "Schedule & Notes")
            show_diet = self.daily_toggles["Diet Plan"].get() if layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes") else False
            show_notes_title = (_show_notes_title if "_show_notes_title" in locals() else self.show_notes_title_var.get()) if layout in ("Free Notes", "Tasks & Notes", "Schedule & Notes", "Daily Reflection", "Structured Log", "Split Notes") else True

            if (not _skip_daily_layout) and (not PLANNER_ADHD_AS_DAILY):
                draw_daily_headers(
                    pdf, page_num,
                    focus=self.daily_focus_var.get(),
                    sched_start=sched_val,
                    time_fmt=self.daily_time_fmt_var.get(),
                    time_diff=self.daily_time_diff_var.get(),
                    show_reminders=show_rem,
                    show_priorities=show_prio,
                    layout=layout,
                    show_notes_title=show_notes_title,
                    show_diet_plan=show_diet,
                )
                draw_daily_page_geometry(
                    pdf, page_num,
                    focus=self.daily_focus_var.get(),
                    indent=self.daily_indent_var.get(),
                    time_diff=self.daily_time_diff_var.get(),
                    show_reminders=show_rem,
                    show_diet_plan=show_diet,
                    show_time_block_grid=self.daily_toggles["Time Block Grid"].get() if show_sched else False,
                    show_morning_routine=self.daily_toggles["Morning Routine"].get() if show_sched else False,
                    show_evening_routine=self.daily_toggles["Evening Routine"].get() if show_sched else False,
                    swap_routines=self.daily_toggles["Swap Routines"].get() if show_sched else False,
                    show_priorities=show_prio,
                    layout=layout,
                    sched_start=sched_val,
                    time_fmt=self.daily_time_fmt_var.get(),
                    show_notes_title=show_notes_title,
                    notes_style=self.notes_style_var.get(),
                    free_notes_style=(_fn_style if "_fn_style" in locals() else self.free_notes_style_var.get()),
                    page2_layout=(layout if page_num == 2 else self.page2_layout_var.get()),
                    page2_notes_style=(_fn_style if "_fn_style" in locals() else self.page2_notes_style_var.get()),
                    page2_indent=(_fn_indent if "_fn_indent" in locals() else self.page2_indent_var.get()),
                    page2_first_label=(_first_lab if "_first_lab" in locals() else self.page2_first_label_var.get()),
                    page2_second_label=(_second_lab if "_second_lab" in locals() else self.page2_second_label_var.get()),
                    page2_show_notes_title=(_show_notes_title if "_show_notes_title" in locals() else False),
                    page2_show_energy=(_show_energy if page_num == 2 else self.daily_page_cfg[2]["show_energy"].get()),
                    page2_show_weather=(_show_weather if page_num == 2 else self.daily_page_cfg[2]["show_weather"].get()),
                    page3_layout=(layout if page_num == 3 else self.page3_layout_var.get()),
                    page3_notes_style=(_fn_style if "_fn_style" in locals() else self.page3_notes_style_var.get()),
                    page3_indent=(_fn_indent if "_fn_indent" in locals() else self.page3_indent_var.get()),
                    page3_first_label=(_first_lab if "_first_lab" in locals() else "TIME"),
                    page3_second_label=(_second_lab if "_second_lab" in locals() else "NOTES"),
                    page3_show_notes_title=(_show_notes_title if "_show_notes_title" in locals() else False),
                    page3_show_energy=(_show_energy if page_num == 3 else self.daily_page_cfg[3]["show_energy"].get()),
                    page3_show_weather=(_show_weather if page_num == 3 else self.daily_page_cfg[3]["show_weather"].get()),
                    daily_review_prompts=(_prompts if "_prompts" in locals() else [v.get() for v in self.daily_reflection_prompts]),
                    daily_review_ellipsis=(_ellip if "_ellip" in locals() else self.daily_reflection_ellipsis_var.get()),
                    daily_review_question=(_quest if "_quest" in locals() else self.daily_reflection_question_var.get()),
                    daily_review_icons=(_icons if "_icons" in locals() else self.daily_reflection_icons_var.get()),
                    free_notes_indent=(_fn_indent if "_fn_indent" in locals() else self.free_notes_indent_var.get()),
                    split_box_on_top=(_split_top if "_split_top" in locals() else True),
                    show_energy=(_show_energy if "_show_energy" in locals() else self.show_energy_var.get()), show_weather=(_show_weather if "_show_weather" in locals() else self.show_weather_var.get()),
                    **self._section_layout_kwargs(_sec.get("id") if "_sec" in locals() else None, _pcfg if "_pcfg" in locals() else None, page_num),
                )
            if not locals().get("_skip_daily_layout"):
              draw_tasks_title(pdf, page_num)
              draw_notes_lines(pdf, page_num)
              draw_this_month_title(pdf, page_num)

            # Notebook mode: never overlay legacy planner pages (calendars etc.)
            # onto section sub-pages 1–5.

            # ADHD-as-daily draws the ADHD body on page 1
            if False and PLANNER_ADHD_AS_DAILY:
                draw_adhd_planner_page(
                    pdf, page_num,
                    sched_start=self.adhd_start_var.get(),
                    time_fmt=(self.time_format if self.time_format in ("12 Hour", "24 Hour") else self.adhd_time_fmt_var.get()),
                    time_diff=self.adhd_time_diff_var.get(),
                    show_small_wins=self.adhd_show_small_wins_var.get(),
                    show_rewards=self.adhd_show_rewards_var.get(),
                    small_wins_indent=self.adhd_small_wins_indent_var.get(),
                    rewards_indent=self.adhd_rewards_indent_var.get(),
                    extend_brain_dump=self.adhd_extend_brain_dump_var.get(),
                )

            # Sub-page 1–5 buttons for every notebook section
            if not locals().get("_skip_daily_layout"):
                draw_navigation_buttons(
                    pdf,
                    active_button=int(getattr(self, "daily_preview_page", page_num) or page_num)
                )

            # Page chrome must be drawn BEFORE showPage(), otherwise ReportLab
            # puts it on the next PDF page and it disappears from the live preview.
            # ADHD-as-daily uses the same chrome as optional ADHD (page 23).
            if not locals().get("_skip_daily_layout"):
                _chrome_page = 23 if PLANNER_ADHD_AS_DAILY else 1
                draw_page_chrome(pdf, _chrome_page, current_date=current_date, target_year=self.selected_year)
                end_content_shift(pdf)
            pdf.showPage()

            pdf.save()

            # ==========================================
            # OPEN THE VECTOR PREVIEW
            # ==========================================

            preview_doc = pymupdf.open(temp_path)
            preview_page = preview_doc[0]

            # ==========================================
            # ==========================================
            # HIGH QUALITY RENDERING
            # ==========================================

            # Render the PDF at a very high resolution.
            # IMPORTANT: Do NOT resize this image down to
            # 420x560 before giving it to CustomTkinter.
            #
            # This preserves detail for Windows / CustomTkinter
            # DPI scaling.

            # Preview only: 2× is sharp at the on-screen 420×560 size.
            # (4× was ~4× more pixels and dominated first-load time; final
            # PDF export is unchanged — it never goes through this path.)
            render_scale = 2

            matrix = pymupdf.Matrix(
                render_scale,
                render_scale
            )

            pix = preview_page.get_pixmap(
                matrix=matrix,
                alpha=False
            )

            # Avoid PNG encode/decode round-trip (slow at high res)
            preview_doc.close()
            pil_img = Image.frombytes(
                "RGB", (pix.width, pix.height), pix.samples
            )

            # ==========================================
            # ORIGINAL PERFECT DISPLAY SIZE
            # ==========================================

            display_w = PREVIEW_DISPLAY_W
            display_h = PREVIEW_DISPLAY_H

            # ==========================================
            # DISPLAY
            #
            # High-resolution source
            # Same visible size: 420 x 560
            # ==========================================

            self.live_preview_img = ctk.CTkImage(
                light_image=pil_img,
                dark_image=pil_img,
                size=(display_w, display_h)
            )

            img_lbl = ctk.CTkLabel(
                self.preview_frame,
                image=self.live_preview_img,
                text="",
                fg_color="transparent"
            )
            img_lbl.place(relx=0.5, rely=0.5, anchor="center")

        except Exception as e:

            print("\n========== DAILY PREVIEW ERROR ==========")
            print(type(e).__name__)
            print(str(e))
            print("=========================================\n")

            ctk.CTkLabel(
                self.preview_frame,
                text="[ Preview Error ]",
                text_color="#9AA1AD"
            ).place(
                relx=0.5,
                rely=0.5,
                anchor="center"
            )

        finally:

            try:
                if os.path.exists(temp_path):
                    os.remove(temp_path)
            except Exception:
                pass

    def render_live_page_preview(self, page_num):
        try:
            global PLANNER_ACADEMIC_YEAR, PLANNER_COVER_YEAR_RANGE
            PLANNER_ACADEMIC_YEAR = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            PLANNER_COVER_YEAR_RANGE = (
                bool(getattr(self, "cover_year_range_var", None) and self.cover_year_range_var.get())
                and not PLANNER_ACADEMIC_YEAR
            )
        except Exception:
            pass
        ensure_planner_fonts()
        self.current_preview_page = page_num
        if not hasattr(self, "preview_frame"):
            return

        if not self.preview_frame.winfo_exists():
            return

        # Clear previous preview
        for w in self.preview_frame.winfo_children():
            w.destroy()

        # =====================================================
        # BACKGROUND PDF USED BY THE FINAL GENERATOR
        # =====================================================

        y = self.selected_year
        import tempfile as _tempfile
        _fd, temp_path = _tempfile.mkstemp(prefix=f"gdverse_page_preview_{page_num}_", suffix=".pdf")
        os.close(_fd)

        try:

            # =================================================
            # SAME CONFIGURATION USED BY FINAL GENERATION
            # =================================================

            selected_optional = [
                p for p, var in self.optional_vars.items()
                if var.get()
            ]

            build_dynamic_configs(selected_optional)

            # =================================================
            # PREVIEW DATE
            #
            # Use January 1 of the selected year so the preview
            # has a deterministic starting state.
            # =================================================

            # Civil: Jan 1 of the selected year. Academic: Aug 1 of the
            # selected year (so month/quarter/year line up with the span,
            # e.g. 2026-27 starts Aug 2026 = Q1, and Jan belongs to 2027).
            current_date = planner_range_start(self.selected_year)

            # =================================================
            # CREATE VECTOR CONTENT
            #
            # This is intentionally the same drawing pipeline
            # used by generate_planner_gui().
            # =================================================

            pdf = canvas.Canvas(
                temp_path,
                pagesize=(WIDTH, HEIGHT)
            )
            _FORM_CACHE.clear()

            _sec_pg = int(getattr(self, "current_section_page", 1) or 1)
            _sec = SECTION_PAGE_IDS.get(_sec_pg, {})
            _sec_name = _sec.get("name", "Notes")
            _entry = int(getattr(self, "daily_preview_page", 1) or 1)
            draw_sidebar_tabs(
                pdf, current_date, page_num,
                target_year=getattr(self, "selected_year", current_date.year),
                active_pages=selected_optional, active_section_page=_sec_pg,
            )
            begin_content_shift(pdf)

            draw_top_right_icons(pdf, current_date, _sec_pg)
            draw_header_dates(
                pdf, current_date, page_num,
                target_year=getattr(self, "selected_year", current_date.year),
                section_name=_sec_name, entry_no=_entry, active_section_page=_sec_pg,
            )

            # Safely capture integer override
            try:
                sched_val = int(self.daily_start_var.get())
            except ValueError:
                sched_val = 6

            try:
                self._save_active_daily_cfg_from_ui()
            except Exception:
                pass
            _pg_key = page_num if page_num in (1, 2, 3, 4, 5) else int(getattr(self, "daily_preview_page", 1) or 1)
            _pcfg = self.daily_page_cfg.get(_pg_key, None)
            layout = (_pcfg["layout"].get() if _pcfg else self.daily_layout_var.get())
            _show_energy = (_pcfg["show_energy"].get() if _pcfg else self.show_energy_var.get())
            _show_weather = (_pcfg["show_weather"].get() if _pcfg else self.show_weather_var.get())

            _skip_daily_layout = (
                _sec.get("id") == "entries_index" or _sec_pg in MANDATORY_SECTION_PAGES
            )
            if _skip_daily_layout:
                draw_daily_notes_index_elements(
                    pdf, current_date, 21, force=True,
                    entry_page=int(getattr(self, "daily_preview_page", 1) or 1),
                )
                draw_navigation_buttons(
                    pdf, active_button=int(getattr(self, "daily_preview_page", 1) or 1), centered=True,
                )
                draw_page_chrome(pdf, 1, current_date=current_date, target_year=getattr(self, "selected_year", current_date.year))
                end_content_shift(pdf)
                # Continue to pdf.save() below

            show_prio = (
                self.daily_toggles["Priorities"].get()
                if layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes")
                else False
            )
            show_rem = (
                self.daily_toggles["Reminders"].get()
                if layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes")
                else False
            )
            show_sched = layout in ("Tasks & Schedule", "Full Schedule", "Schedule & Notes")
            show_diet = self.daily_toggles["Diet Plan"].get() if layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes") else False
            show_notes_title = self.show_notes_title_var.get() if layout in ("Free Notes", "Tasks & Notes", "Schedule & Notes") else True

            draw_daily_headers(
                pdf, page_num,
                focus=self.daily_focus_var.get(),
                sched_start=sched_val,
                time_fmt=self.daily_time_fmt_var.get(),
                time_diff=self.daily_time_diff_var.get(),
                show_reminders=show_rem,
                show_priorities=show_prio,
                layout=layout,
                show_notes_title=show_notes_title,
                show_diet_plan=show_diet,
            )
            draw_daily_page_geometry(
                pdf, page_num,
                focus=self.daily_focus_var.get(),
                indent=self.daily_indent_var.get(),
                time_diff=self.daily_time_diff_var.get(),
                show_reminders=show_rem,
                show_diet_plan=show_diet,
                show_time_block_grid=self.daily_toggles["Time Block Grid"].get() if show_sched else False,
                show_morning_routine=self.daily_toggles["Morning Routine"].get() if show_sched else False,
                show_evening_routine=self.daily_toggles["Evening Routine"].get() if show_sched else False,
                swap_routines=self.daily_toggles["Swap Routines"].get() if show_sched else False,
                show_priorities=show_prio,
                layout=layout,
                sched_start=sched_val,
                time_fmt=self.daily_time_fmt_var.get(),
                show_notes_title=show_notes_title,
                notes_style=self.notes_style_var.get(),
                free_notes_style=self.free_notes_style_var.get(),
                page2_layout=(layout if page_num == 2 else self.page2_layout_var.get()),
                page2_notes_style=self.page2_notes_style_var.get(),
                page2_indent=self.page2_indent_var.get(),
                page2_first_label=self.page2_first_label_var.get(),
                page2_second_label=self.page2_second_label_var.get(),
                page2_show_notes_title=False,
                page2_show_energy=(_show_energy if page_num == 2 else self.daily_page_cfg[2]["show_energy"].get()),
                page2_show_weather=(_show_weather if page_num == 2 else self.daily_page_cfg[2]["show_weather"].get()),
                page3_layout=(layout if page_num == 3 else self.page3_layout_var.get()),
                page3_notes_style=self.page3_notes_style_var.get(),
                page3_indent=self.page3_indent_var.get(),
                page3_first_label="TIME",
                page3_second_label="NOTES",
                page3_show_notes_title=False,
                page3_show_energy=(_show_energy if page_num == 3 else self.daily_page_cfg[3]["show_energy"].get()),
                page3_show_weather=(_show_weather if page_num == 3 else self.daily_page_cfg[3]["show_weather"].get()),
                daily_review_prompts=([p.get() for p in _pcfg["prompts"]] if _pcfg else [v.get() for v in self.daily_reflection_prompts]),
                daily_review_ellipsis=(_pcfg["ellipsis"].get() if _pcfg else self.daily_reflection_ellipsis_var.get()),
                daily_review_question=(_pcfg["question"].get() if _pcfg else self.daily_reflection_question_var.get()),
                daily_review_icons=(_pcfg["icons"].get() if _pcfg else self.daily_reflection_icons_var.get()),
                free_notes_indent=(_pcfg["free_notes_indent"].get() if _pcfg else self.free_notes_indent_var.get()),
                split_box_on_top=(((_pcfg["split_box_pos"].get() if _pcfg else "Top") == "Top")),
                show_energy=(_show_energy if page_num in (1, 2, 3) else self.show_energy_var.get()),
                show_weather=(_show_weather if page_num in (1, 2, 3) else self.show_weather_var.get()),
            )

            draw_tasks_title(
                pdf,
                page_num,
                focus="Top 3", indent=self.tasks_page_indent[page_num].get() if page_num in self.tasks_page_indent else "Checkboxes",
            )

            draw_notes_lines(
                pdf,
                page_num,
                style=self.notes_page_style[page_num].get() if page_num in self.notes_page_style else "Lines",
                indent=self.notes_page_indent[page_num].get() if page_num in self.notes_page_indent else "None",
            )

            draw_this_month_title(
                pdf,
                page_num
            )

            # Notebook mode: skip legacy planner page overlays (calendars, trackers, …)

            # Notebook sub-page buttons 1–5
            if page_num in (1, 2, 3, 4, 5):
                draw_navigation_buttons(
                    pdf,
                    active_button=int(getattr(self, "daily_preview_page", page_num) or page_num),
                )

            draw_page_chrome(pdf, page_num, current_date=current_date, target_year=getattr(self, "selected_year", None))

            # Yearly calendar has its specific overview
            if page_num == 6:

                draw_yearly_overview(
                    pdf,
                    current_date,
                    page_num,
                    target_year=getattr(self, "selected_year", None),
                )

            end_content_shift(pdf)
            pdf.showPage()

            pdf.save()

            # =================================================
            # OPEN VECTOR CONTENT
            # =================================================

            preview_doc = pymupdf.open(
                temp_path
            )

            preview_page = preview_doc[0]

            # =================================================
            # HIGH-RES RENDER
            #
            # IMPORTANT:
            # Keep this exactly like your now-working daily
            # preview. Do NOT resize the image before CTkImage.
            # =================================================

            # Preview only — see note above. Export PDF is unaffected.
            render_scale = 2

            matrix = pymupdf.Matrix(
                render_scale,
                render_scale
            )

            pix = preview_page.get_pixmap(
                matrix=matrix,
                alpha=False
            )

            preview_doc.close()
            pil_img = Image.frombytes(
                "RGB", (pix.width, pix.height), pix.samples
            )

            # =================================================
            # ORIGINAL PERFECT DISPLAY SIZE
            # =================================================

            display_w = PREVIEW_DISPLAY_W
            display_h = PREVIEW_DISPLAY_H

            # DO NOT resize pil_img here.
            # CTkImage receives the high-resolution image
            # while displaying it at 420x560.
            # This is what fixed the quality of Daily Plan.

            self.live_preview_img = ctk.CTkImage(
                light_image=pil_img,
                dark_image=pil_img,
                size=(display_w, display_h)
            )

            img_lbl = ctk.CTkLabel(
                self.preview_frame,
                image=self.live_preview_img,
                text="",
                fg_color="transparent"
            )
            img_lbl.place(relx=0.5, rely=0.5, anchor="center")

        except Exception as e:

            print(
                f"Live Page {page_num} Preview Error: "
                f"{type(e).__name__}: {e}"
            )

            ctk.CTkLabel(
                self.preview_frame,
                text=f"[ Preview Error - Page {page_num} ]",
                text_color="#9AA1AD"
            ).place(
                relx=0.5,
                rely=0.5,
                anchor="center"
            )

        finally:

            try:
                if os.path.exists(temp_path):
                    os.remove(temp_path)
            except Exception:
                pass


    def _on_allow_more_sections_changed(self):
        global PLANNER_ALLOW_MORE_SECTIONS
        PLANNER_ALLOW_MORE_SECTIONS = bool(self.allow_more_sections_var.get())
        self._update_sections_capacity_hint()
        # --- FIX: PREVENT DEAD CACHED PATHS FROM PROJECT FILES ---
        _defs = default_cover_paths()
        for i in range(12):
            if not self.cover_styles[i] or not os.path.exists(self.cover_styles[i]):
                self.cover_styles[i] = _defs[i]
        if hasattr(self, 'custom_cover_path') and self.custom_cover_path and not os.path.exists(self.custom_cover_path):
            try:
                self.custom_cover_path = self.cover_styles[self.selected_cover_idx]
            except Exception:
                self.custom_cover_path = _defs[0]
        # ---------------------------------------------------------
        self.update_sidebar_sections()

        # --- ADD THIS BLOCK TO SAVE TO JSON ---
        try:
            self._save_app_prefs()
        except Exception:
            pass
        # --------------------------------------

    def _on_adhd_as_daily_changed(self):
        """Toggle ADHD Planner as the sole daily page (replaces pages 1–3 stack)."""
        global PLANNER_ADHD_AS_DAILY
        on = bool(self.adhd_as_daily_var.get())
        PLANNER_ADHD_AS_DAILY = False
        # Drop optional ADHD section when it becomes the daily page
        if on and 23 in self.optional_vars:
            self.optional_vars[23].set(False)
        # Force daily preview to page 1 (pages 2/3 no longer exist)
        self.daily_preview_page = 1
        if hasattr(self, "daily_page_var"):
            try:
                self.daily_page_var.set("1")
            except Exception:
                pass
        self.update_sidebar_sections()
        # Rebuild current view so layout options / page selector / icons update
        try:
            if getattr(self, "current_view", "") == "daily":
                self.switch_view("daily")
            elif getattr(self, "current_view", "") == "sections":
                self.switch_view("sections")
            elif getattr(self, "current_view", "") == "page_23":
                self.switch_view("daily")
            elif getattr(self, "current_view", "") == "prefs":
                pass  # stay on prefs; sidebar already updated
            else:
                # Refresh icon bar on any live preview
                if getattr(self, "current_preview_page", None) is not None:
                    self.render_live_page_preview(self.current_preview_page)
        except Exception:
            pass
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _update_sections_capacity_hint(self):

        n = sum(1 for v in self.optional_vars.values() if v.get())
        lbl = getattr(self, "_sections_capacity_lbl", None)
        if not lbl or not lbl.winfo_exists():
            return
        limit = int(DEFAULT_OPTIONAL_LIMIT)
        if n <= 0:
            lbl.configure(text="Select at least one optional section", text_color="#B45309")
        elif n >= limit:
            lbl.configure(text=f"{n} / {limit} optional sections — limit reached", text_color="#B45309")
        else:
            lbl.configure(text=f"{n} / {limit} optional sections selected", text_color="#2F5F86")

    def build_sections_view(self):
        """Add Sections page — driven entirely by NOTEBOOK_SECTIONS / optional_vars."""
        self.view_container.grid_columnconfigure(0, weight=1)
        self.view_container.grid_columnconfigure(1, weight=0)
        self.view_container.grid_rowconfigure(0, weight=1)

        card = ctk.CTkFrame(
            self.view_container, fg_color="#FFFFFF", corner_radius=4,
            border_width=1, border_color="#DDE1E7",
        )
        card.grid(row=0, column=0, sticky="nsew", padx=(0, 10))
        card.grid_columnconfigure(0, weight=1)
        card.grid_rowconfigure(5, weight=1)

        ctk.CTkLabel(
            card, text="Add Sections", font=(UI_FONT_FAMILY, 18, "bold"),
            text_color="#254D6E",
        ).grid(row=0, column=0, padx=30, pady=(25, 6), sticky="w")

        ctk.CTkLabel(
            card,
            text=(
                "Choose which notebook sections to include. Entries Index is always present.\n"
                "At least one optional section is required (Notes, To do, and Other are on by default).\n"
                "Add or remove the rest anytime from this list."
            ),
            font=(UI_FONT_FAMILY, 12), text_color="#4B5563", justify="left",
        ).grid(row=1, column=0, padx=30, pady=(0, 10), sticky="w")

        self._sections_capacity_lbl = ctk.CTkLabel(
            card, text="", font=(UI_FONT_FAMILY, 12, "bold"),
            text_color="#2F5F86", justify="left",
        )
        self._sections_capacity_lbl.grid(row=2, column=0, padx=30, pady=(0, 8), sticky="w")
        self._update_sections_capacity_hint()

        # Permanent sections (from config)
        mand_frame = ctk.CTkFrame(card, fg_color="#F8FAFC", corner_radius=3)
        mand_frame.grid(row=3, column=0, padx=30, pady=5, sticky="ew")
        ctk.CTkLabel(
            mand_frame, text="Always included",
            font=(UI_FONT_FAMILY, 11, "bold"), text_color="#1A2B3C",
        ).pack(anchor="w", padx=15, pady=(8, 2))
        permanent_names = [
            sec["name"] for sec in NOTEBOOK_SECTIONS if sec.get("mandatory")
        ]
        ctk.CTkLabel(
            mand_frame,
            text="  ·  ".join(permanent_names) if permanent_names else "—",
            font=(UI_FONT_FAMILY, 11), text_color="#4B5563",
        ).pack(anchor="w", padx=15, pady=(0, 8))

        uncheck_row = ctk.CTkFrame(card, fg_color="transparent")
        uncheck_row.grid(row=4, column=0, padx=30, pady=(4, 4), sticky="ew")

        def _uncheck_all_sections():
            # Leave exactly one optional on (prefer Notes) so the notebook stays valid
            keep = SECTION_ID_TO_PAGE.get("notes")
            for pg, var in self.optional_vars.items():
                var.set(pg == keep)
            if keep is None or keep not in self.optional_vars:
                # Fall back: first optional stays on
                first = True
                for var in self.optional_vars.values():
                    var.set(first)
                    first = False
            self._update_sections_capacity_hint()
            self.update_sidebar_sections()
            try:
                self.render_live_pdf_preview()
            except Exception:
                pass

        ctk.CTkButton(
            uncheck_row, text="Uncheck all sections", width=160, height=30,
            fg_color="transparent", text_color="#254D6E", hover_color="#E8ECF1",
            border_width=1, border_color="#C5CDD8",
            font=(UI_FONT_FAMILY, 11, "bold"),
            command=_uncheck_all_sections,
        ).pack(side="left")

        scroll_frame = ctk.CTkScrollableFrame(card, fg_color="transparent", height=280)
        scroll_frame.grid(row=5, column=0, padx=30, pady=10, sticky="nsew")
        scroll_frame.grid_columnconfigure((0, 1), weight=1)

        # Optional sections from app config — never hardcoded names
        optional_secs = [sec for sec in NOTEBOOK_SECTIONS if not sec.get("mandatory")]
        idx = 0
        for sec in optional_secs:
            pg = SECTION_ID_TO_PAGE.get(sec["id"])
            if pg is None or pg not in self.optional_vars:
                continue
            r, c = divmod(idx, 2)

            def _on_toggle(pn=pg):
                selected = [p for p, v in self.optional_vars.items() if v.get()]
                limit = int(DEFAULT_OPTIONAL_LIMIT)
                if len(selected) > limit:
                    self.optional_vars[pn].set(False)
                    self._update_sections_capacity_hint()
                    return
                # At least one optional required
                if not any(v.get() for v in self.optional_vars.values()):
                    self.optional_vars[pn].set(True)
                    self._update_sections_capacity_hint()
                    return
                self._update_sections_capacity_hint()
                self.update_sidebar_sections()
                try:
                    self.render_live_pdf_preview()
                except Exception:
                    pass

            chk = ctk.CTkCheckBox(
                scroll_frame,
                text=sec["name"],
                variable=self.optional_vars[pg],
                font=(UI_FONT_FAMILY, 12),
                command=_on_toggle,
            )
            chk.grid(row=r, column=c, sticky="w", padx=15, pady=8)
            idx += 1


    def upload_custom_cover(self):
        file_path = filedialog.askopenfilename(
            title="Select Custom Cover Image",
            filetypes=[("Image Files", ("*.png", "*.jpg", "*.jpeg", "*.PNG", "*.JPG", "*.JPEG"))]
        )
        if not file_path:
            return

        # Place into the currently selected slot so the user controls which
        # of the 12 boxes is replaced. Fall back to slot 0 if index is invalid.
        target_slot = self.selected_cover_idx
        if target_slot is None or not (0 <= target_slot < NUM_COVER_SLOTS):
            target_slot = 0

        self.cover_styles[target_slot] = file_path
        self.selected_cover_idx = target_slot
        self.custom_cover_path = file_path

        if hasattr(self, 'lbl_cover_status') and self.lbl_cover_status.winfo_exists():
            self.lbl_cover_status.configure(text=f"Loaded in Slot {target_slot + 1}: {os.path.basename(file_path)}",
                                            text_color="#28A745")
        self.refresh_cover_preview()
        self.refresh_slot_thumbnails()
        self._persist_cover_prefs()

    def select_cover_slot(self, idx):
        self.selected_cover_idx = idx
        path = self.cover_styles[idx] if 0 <= idx < len(self.cover_styles) else None
        path = _resolve_cover_path(path) if path else path
        if path and 0 <= idx < len(self.cover_styles):
            self.cover_styles[idx] = path
        self.custom_cover_path = path

        self.refresh_cover_preview()
        self.refresh_slot_thumbnails()
        self._persist_cover_prefs()

        if hasattr(self, 'lbl_cover_status') and self.lbl_cover_status.winfo_exists():
            if path and os.path.exists(path):
                self.lbl_cover_status.configure(
                    text=f"Slot {idx + 1}: {os.path.basename(path)}", text_color="#28A745")
            elif path:
                self.lbl_cover_status.configure(
                    text=f"Slot {idx + 1}: missing file ({os.path.basename(path)})", text_color="#C0392B")
            else:
                self.lbl_cover_status.configure(
                    text=f"Slot {idx + 1} is empty. Click upload to assign an image.",
                    text_color="gray")

    @staticmethod
    def _cover_ttf_path():
        """Locate Montserrat-SemiBold.ttf the same way ensure_planner_fonts()
        finds it for the PDF (cwd-relative), plus a few fallbacks for when
        the app is launched from a different working directory or frozen
        into an executable. Result is cached after the first successful (or
        failed) lookup so repeated preview redraws don't hit the filesystem."""
        cached = getattr(PlannerApp, "_cover_ttf_path_cache", None)
        if cached is not None:
            return cached
        candidates = [
            "Montserrat-SemiBold.ttf",  # cwd-relative, matches ensure_planner_fonts()
            os.path.join(os.getcwd(), "Montserrat-SemiBold.ttf"),
            os.path.join(os.path.dirname(os.path.abspath(__file__)), "Montserrat-SemiBold.ttf"),
        ]
        if getattr(sys, "frozen", False):
            candidates.append(os.path.join(os.path.dirname(sys.executable), "Montserrat-SemiBold.ttf"))
            meipass = getattr(sys, "_MEIPASS", None)
            if meipass:
                candidates.append(os.path.join(meipass, "Montserrat-SemiBold.ttf"))
        found = ""
        for c in candidates:
            try:
                if c and os.path.exists(c):
                    found = c
                    break
            except Exception:
                continue
        PlannerApp._cover_ttf_path_cache = found
        return found

    @staticmethod
    def _cover_pil_font(size_px):
        """Load the real Montserrat SemiBold glyphs for baking cover preview
        text into an image. This sidesteps relying on the OS/Tk font
        registry (which can silently fall back or fail to resolve the family
        name) so the preview always renders, and always in the right font."""
        ttf_path = PlannerApp._cover_ttf_path()
        if ttf_path:
            try:
                return ImageFont.truetype(ttf_path, max(1, int(round(size_px))))
            except Exception:
                pass
        try:
            return ImageFont.load_default(size=max(1, int(round(size_px))))
        except Exception:
            return ImageFont.load_default()

    @staticmethod
    def _rounded_rect(draw, box, radius, **kwargs):
        """draw.rounded_rectangle with a plain-rectangle fallback for older
        Pillow versions that don't support rounded corners, so the label
        always draws something rather than raising and leaving a blank spot."""
        try:
            draw.rounded_rectangle(box, radius=radius, **kwargs)
        except Exception:
            draw.rectangle(box, **kwargs)

    @classmethod
    def _rounded_label_ctkimage(cls, w, h, radius, fill_hex, stroke_hex, text="",
                                text_color="#000000", font_px=14, stroke_w=1.2, supersample=4, return_pil=False,
                                flat_edge=None):
        """Build a rounded-rect pill (label text baked in) as one RGBA image."""
        w, h = max(1, int(round(w))), max(1, int(round(h)))

        draw_mult = max(4, supersample)
        W, H = w * draw_mult, h * draw_mult
        r = max(0.0, min(radius, w / 2.0, h / 2.0)) * draw_mult
        sw = max(1, int(round(float(stroke_w) * draw_mult)))

        img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        draw = ImageDraw.Draw(img)

        # 1. Outer shape (acts as the stroke)
        cls._rounded_rect(draw, [0, 0, W - 1, H - 1], r, fill=stroke_hex)
        if flat_edge == "left":
            draw.rectangle([0, 0, r, H - 1], fill=stroke_hex)
        elif flat_edge == "right":
            draw.rectangle([W - 1 - r, 0, W - 1, H - 1], fill=stroke_hex)

        # 2. Inner shape (acts as the fill)
        cls._rounded_rect(draw, [sw, sw, W - 1 - sw, H - 1 - sw], max(0.0, r - sw), fill=fill_hex)
        if flat_edge == "left":
            draw.rectangle([0, sw, r, H - 1 - sw], fill=fill_hex)
        elif flat_edge == "right":
            draw.rectangle([W - 1 - r, sw, W - 1, H - 1 - sw], fill=fill_hex)

        # EXACTLY HALFWAY between mathematical center and our first try
        x_nudge = 0
        if flat_edge == "left":
            x_nudge = -(r / 4.0)
        elif flat_edge == "right":
            x_nudge = (r / 4.0)

        # 3. Text (supports newline-separated lines, vertically centered)
        if text:
            font = cls._cover_pil_font(font_px * draw_mult)
            lines = str(text).replace("\r\n", "\n").replace("\r", "\n").split("\n")
            if not lines:
                lines = [""]
            sizes = []
            for ln in lines:
                bbox = draw.textbbox((0, 0), ln, font=font)
                sizes.append((bbox[2] - bbox[0], bbox[3] - bbox[1], bbox))
            line_gap = int(font_px * draw_mult * 0.28)
            total_h = sum(s[1] for s in sizes) + line_gap * max(0, len(lines) - 1)
            y = (H - total_h) / 2.0
            for ln, (tw, th, bbox) in zip(lines, sizes):
                tx = (W - tw) / 2.0 - bbox[0] + x_nudge
                draw.text((tx, y - bbox[1]), ln, font=font, fill=text_color)
                y += th + line_gap

        out_w, out_h = w * supersample, h * supersample
        if draw_mult != supersample:
            img = img.resize((out_w, out_h), Image.Resampling.LANCZOS)

        if return_pil:
            return img

        return ctk.CTkImage(light_image=img, dark_image=img, size=(w, h))

    @classmethod
    def _band_text_ctkimage(cls, w, h, text, text_color, font_px, supersample=4):
        """Centered band label; supports multi-line text (newline-separated)."""
        w, h = max(1, int(round(w))), max(1, int(round(h)))
        W, H = w * supersample, h * supersample
        img = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        draw = ImageDraw.Draw(img)
        font = cls._cover_pil_font(font_px * supersample)
        lines = str(text).replace("\r\n", "\n").replace("\r", "\n").split("\n")
        if not lines:
            lines = [""]
        sizes = []
        for ln in lines:
            bbox = draw.textbbox((0, 0), ln, font=font)
            sizes.append((bbox[2] - bbox[0], bbox[3] - bbox[1], bbox))
        line_gap = int(font_px * supersample * 0.28)
        total_h = sum(s[1] for s in sizes) + line_gap * max(0, len(lines) - 1)
        y = (H - total_h) / 2.0
        for ln, (tw, th, bbox) in zip(lines, sizes):
            tx = (W - tw) / 2.0 - bbox[0]
            draw.text((tx, y - bbox[1]), ln, font=font, fill=text_color)
            y += th + line_gap
        return ctk.CTkImage(light_image=img, dark_image=img, size=(w, h))

    def refresh_cover_preview(self):
        if not (hasattr(self, 'mock_cover_frame') and self.mock_cover_frame.winfo_exists()):
            return
        for w in self.mock_cover_frame.winfo_children():
            w.destroy()

        ensure_planner_fonts()
        import tempfile as _tempfile
        _fd, temp_path = _tempfile.mkstemp(prefix="gdverse_cover_preview_", suffix=".pdf")
        os.close(_fd)

        try:
            pdf = canvas.Canvas(temp_path, pagesize=(WIDTH, HEIGHT))

            translate_on = (
                hasattr(self, "translate_cover_var")
                and self.translate_cover_var.get()
                and getattr(self, "language", "English (US)") not in ("English (US)", "English (UK)")
            )

            global _COVER_TRANSLATE, PLANNER_COVER_YEAR_RANGE, PLANNER_ACADEMIC_YEAR
            _COVER_TRANSLATE = translate_on
            PLANNER_ACADEMIC_YEAR = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            PLANNER_COVER_YEAR_RANGE = (
                bool(getattr(self, "cover_year_range_var", None) and self.cover_year_range_var.get())
                and not PLANNER_ACADEMIC_YEAR
            )

            title_to_draw = self._cover_title_from_field() or "Smart Notebook"

            # Always re-resolve in case Covers/ moved after a project load / update
            if self.custom_cover_path:
                self.custom_cover_path = _resolve_cover_path(self.custom_cover_path)
            draw_cover_page(
                pdf,
                year=self.selected_year,
                custom_cover_path=self.custom_cover_path,
                cover_title=title_to_draw,
                show_title=bool(self.show_cover_title_var.get()) if hasattr(self, "show_cover_title_var") else True,
                show_date=bool(self.show_cover_date_var.get()) if hasattr(self, "show_cover_date_var") else True,
                cover_bg_color=self.cover_bg_color_var.get() if hasattr(self, "cover_bg_color_var") else "#FFFFFF",
                cover_text_color=self.cover_text_color_var.get() if hasattr(self, "cover_text_color_var") else "#000000",
                cover_layout=self.cover_layout_var.get() if hasattr(self, "cover_layout_var") else "Full Banners",
                cover_year_side=self.cover_year_side_var.get() if hasattr(self, "cover_year_side_var") else "Left",
                remove_cover=bool(self.remove_cover_var.get()) if hasattr(self, "remove_cover_var") else False,
            )

            pdf.save()

            preview_doc = pymupdf.open(temp_path)
            preview_page = preview_doc[0]

            matrix = pymupdf.Matrix(2, 2)
            pix = preview_page.get_pixmap(matrix=matrix, alpha=False)
            img_data = pix.tobytes("png")
            preview_doc.close()

            pil_img = Image.open(io.BytesIO(img_data)).convert("RGB")
            self.cover_preview_img = ctk.CTkImage(
                light_image=pil_img,
                dark_image=pil_img,
                size=(180, 240)
            )

            img_lbl = ctk.CTkLabel(
                self.mock_cover_frame,
                image=self.cover_preview_img,
                text="",
                fg_color="transparent"
            )
            img_lbl.place(relx=0, rely=0, relwidth=1, relheight=1)
            self._cover_img_lbl = img_lbl

        except Exception as e:
            print(f"Cover Preview Error: {e}")
        finally:
            if os.path.exists(temp_path):
                try:
                    os.remove(temp_path)
                except Exception:
                    pass

    @staticmethod
    def _crop_to_aspect(pil_img, target_w, target_h):
        """Center-crop (no resizing) so the image matches target_w:target_h,
        keeping full source resolution for a sharp downstream resize."""
        img_w, img_h = pil_img.size
        target_ratio = target_w / target_h
        img_ratio = img_w / img_h

        if img_ratio > target_ratio:
            new_w = int(round(img_h * target_ratio))
            new_h = img_h
        else:
            new_w = img_w
            new_h = int(round(img_w / target_ratio))

        left = (img_w - new_w) / 2
        top = (img_h - new_h) / 2
        return pil_img.crop((left, top, left + new_w, top + new_h))

    @staticmethod
    def _fit_inside_box(pil_img, box_w, box_h, bg=(255, 255, 255)):
        """Scale the image down to fit entirely within box_w x box_h
        (letterboxed, nothing cropped) and render at a higher internal
        resolution so CTkImage's DPI-aware downscale stays sharp."""
        render_mult = 4
        canvas_w, canvas_h = box_w * render_mult, box_h * render_mult

        img_w, img_h = pil_img.size
        scale = min(canvas_w / img_w, canvas_h / img_h)
        new_w = max(1, int(round(img_w * scale)))
        new_h = max(1, int(round(img_h * scale)))
        resized = pil_img.convert("RGB").resize((new_w, new_h), Image.Resampling.LANCZOS)

        canvas = Image.new("RGB", (canvas_w, canvas_h), bg)
        canvas.paste(resized, ((canvas_w - new_w) // 2, (canvas_h - new_h) // 2))
        return canvas

    def refresh_slot_thumbnails(self):
        # NOTE: this used to clear each slot_frame with
        # `for w in frame.winfo_children(): w.destroy()` and then place a
        # separate CTkLabel on top of the frame for the thumbnail/text. But
        # slot_btn (created in build_style_view) is ALSO a child of
        # slot_frame, so that destroy loop destroyed the clickable button
        # itself on every refresh - including the very first call, right
        # after the buttons were created. That's why clicking a slot never
        # did anything. Fix: never destroy the buttons; reconfigure each
        # button's own image/text/colors directly so it (and its click
        # command) stays alive.
        if not hasattr(self, 'slot_buttons'):
            return

        for idx, btn in self.slot_buttons.items():
            if not btn.winfo_exists():
                continue

            path = self.cover_styles[idx] if 0 <= idx < len(self.cover_styles) else None
            if path:
                path = _resolve_cover_path(path)
                if path and 0 <= idx < len(self.cover_styles):
                    self.cover_styles[idx] = path

            if path and os.path.exists(path):
                try:
                    pil_img = load_cover_rgb_image(path)
                    t_w, t_h = 40, 40
                    # The slot is a 1:1 square while covers are usually portrait
                    # (e.g. 3:4), so crop-to-fill would chop off most of the
                    # image. Fit the whole image inside the square instead -
                    # nothing gets cropped, it's just letterboxed.
                    pil_img = self._fit_inside_box(pil_img, t_w, t_h)

                    thumb_img = ctk.CTkImage(light_image=pil_img, dark_image=pil_img, size=(t_w, t_h))
                    self.slot_preview_imgs[idx] = thumb_img
                    btn.configure(image=thumb_img, text="", fg_color="transparent",
                                  hover_color="#E7E9EF")
                except Exception:
                    btn.configure(image=None, text=str(idx + 1), text_color="#FFFFFF",
                                  font=(UI_FONT_FAMILY, 10, "bold"), fg_color="#6B7280",
                                  hover_color="#4B5563")
            else:
                # NOTE: deliberately avoids near-black shades here. A solid
                # black slot used to be indistinguishable from the "cover
                # decoded as black" bug (CMYK/alpha decoding) — using only
                # clearly mid-tone colors makes a genuinely missing file
                # visually obvious instead.
                bg_colors = [
                    "#2F5F86", "#5B7A99", "#6B7280", "#7C8A9E",
                    "#4B5563", "#8592A3", "#374151", "#5C6B7A",
                    "#3A6B8C", "#254D6E", "#7A8CA3", "#4A5A6A",
                ]
                color = bg_colors[idx % len(bg_colors)]
                btn.configure(image=None, text=str(idx + 1), text_color="#FFFFFF",
                             font=(UI_FONT_FAMILY, 10, "bold"), fg_color=color,
                             hover_color=color)

            if idx == self.selected_cover_idx:
                btn.configure(border_color="#2F5F86", border_width=3)
            else:
                # NOTE: CTkButton's border_color does not accept the string
                # "transparent" (unlike fg_color) - it raises
                # ValueError: transparency is not allowed for this attribute.
                # That exception was aborting build_style_view() partway
                # through, which is why the upload button, status label,
                # toggles, and document name card were disappearing. Use the
                # white card background instead; with border_width=0 it's
                # invisible either way.
                btn.configure(border_color="#FFFFFF", border_width=0)

            # Keep slot frames at a fixed 40×40 so thumbnails never stretch the grid
            if hasattr(self, "slot_frames") and idx in self.slot_frames:
                fr = self.slot_frames[idx]
                try:
                    fr.configure(width=40, height=40)
                    fr.grid_propagate(False)
                    fr.pack_propagate(False)
                except Exception:
                    pass

    def build_style_view(self):
        self.view_container.grid_columnconfigure((0, 1), weight=1)
        self.view_container.grid_rowconfigure(0, weight=1)
        self.view_container.grid_rowconfigure(1, weight=0)

        card1 = ctk.CTkFrame(self.view_container, fg_color="#FFFFFF", corner_radius=4, border_width=1,
                             border_color="#DDE1E7")
        card1.grid(row=0, column=0, sticky="nsew", padx=(0, 10), rowspan=2)
        # Scroll so layout / banner colour controls stay reachable when options grow
        # Explicit width=520 for older macOS Tk where width re-sync can fail.
        card1_body = ctk.CTkScrollableFrame(card1, fg_color="transparent", width=520)
        card1_body.pack(fill="both", expand=True, padx=0, pady=0)

        ctk.CTkLabel(card1_body, text="Cover", font=(UI_FONT_FAMILY, 16, "bold"), text_color="#254D6E").pack(
            anchor="w", padx=20, pady=(12, 4))
        ctk.CTkLabel(card1_body, text="This is how your planner will appear in your library.",
                     font=(UI_FONT_FAMILY, 12), text_color="gray").pack(anchor="w", padx=22, pady=(0, 12))

        prev_frame = ctk.CTkFrame(card1_body, fg_color="transparent")
        prev_frame.pack(fill="x", padx=20, pady=10)

        self.mock_cover_frame = ctk.CTkFrame(prev_frame, width=180, height=240, fg_color="white", corner_radius=3)
        self.mock_cover_frame.pack(side="left")
        self.mock_cover_frame.pack_propagate(False)

        btn_grid = ctk.CTkFrame(prev_frame, fg_color="transparent")
        btn_grid.pack(side="left", padx=20, fill="both", expand=True)

        self.slot_buttons = {}
        self.slot_frames = {}
        # 3 rows × 4 columns = 12 cover slots
        for i in range(3):
            for j in range(4):
                slot_idx = i * 4 + j
                slot_frame = ctk.CTkFrame(btn_grid, width=40, height=40, corner_radius=3, fg_color="transparent")
                slot_frame.grid(row=i, column=j, padx=4, pady=4)
                slot_frame.grid_propagate(False)
                self.slot_frames[slot_idx] = slot_frame

                slot_btn = ctk.CTkButton(slot_frame, text="", fg_color="transparent", hover_color="#E7E9EF",
                                         corner_radius=3, command=lambda idx=slot_idx: self.select_cover_slot(idx))
                slot_btn.place(relx=0, rely=0, relwidth=1, relheight=1)
                self.slot_buttons[slot_idx] = slot_btn

        self.refresh_cover_preview()
        self.refresh_slot_thumbnails()

        ctk.CTkButton(btn_grid, text="↑ UPLOAD CUSTOM COVER", fg_color="#2F5F86", hover_color="#254D6E",
                      height=32, command=self.upload_custom_cover).grid(row=3, column=0, columnspan=4, pady=(15, 5),
                                                                        sticky="ew")
        if self.custom_cover_path and os.path.exists(self.custom_cover_path):
            status_text = f"Loaded: {os.path.basename(self.custom_cover_path)}"
            status_color = "#28A745"
        elif self.custom_cover_path:
            status_text = f"Missing: {os.path.basename(self.custom_cover_path)}"
            status_color = "#C0392B"
        else:
            status_text = "Recommended: 1404x1872 px (3:4 ratio)"
            status_color = "gray"
        # Fixed-size status so long filenames don't shove the slot grid sideways
        self.lbl_cover_status = ctk.CTkLabel(
            btn_grid, text=status_text, font=(UI_FONT_FAMILY, 10),
            text_color=status_color, width=180, wraplength=180, justify="left", anchor="w"
        )
        self.lbl_cover_status.grid(row=4, column=0, columnspan=4, sticky="w", pady=(4, 0))
        for c in range(4):
            btn_grid.grid_columnconfigure(c, minsize=48)

        ctk.CTkLabel(
            card1_body,
            text="Note: Cover images that include color will appear in grayscale on reMarkable 2 and Paper Pure.",
            font=(UI_FONT_FAMILY, 11), text_color="#888888", wraplength=420, justify="left"
        ).pack(anchor="w", padx=22, pady=12)

        ctk.CTkSwitch(
            card1_body, text="Show planner title on cover",
            variable=self.show_cover_title_var,
            text_color="#4B5563", progress_color="#2F5F86",
            command=self._on_cover_display_toggled
        ).pack(anchor="w", padx=20, pady=(15, 8))
        ctk.CTkSwitch(
            card1_body, text="Show year on cover",
            variable=self.show_cover_date_var,
            text_color="#4B5563", progress_color="#2F5F86",
            command=self._on_cover_display_toggled
        ).pack(anchor="w", padx=20, pady=5)

        self._cover_year_range_frame = ctk.CTkFrame(card1_body, fg_color="transparent")
        ctk.CTkSwitch(
            self._cover_year_range_frame, text="Show year range",
            variable=self.cover_year_range_var,
            text_color="#4B5563", progress_color="#2F5F86",
            command=self._on_cover_year_range_toggled
        ).pack(anchor="w", padx=0, pady=0)

        ctk.CTkSwitch(
            card1, text="Remove cover (blank black page)",
            variable=self.remove_cover_var,
            text_color="#4B5563", progress_color="#2F5F86",
            command=self._on_cover_display_toggled
        ).pack(anchor="w", padx=20, pady=5)

        # Translate cover: only when language is not English; off by default.
        # When on, cover title is forced to "Smart Notebook" and the entry is locked.
        self._translate_cover_frame = ctk.CTkFrame(card1_body, fg_color="transparent")
        ctk.CTkSwitch(
            self._translate_cover_frame, text="Translate cover title",
            variable=self.translate_cover_var,
            text_color="#4B5563", progress_color="#2F5F86",
            command=self._on_translate_cover_toggled
        ).pack(anchor="w", padx=0, pady=0)
        ctk.CTkLabel(
            self._translate_cover_frame,
            text="Uses “Smart Notebook” (translated) on the cover; title field becomes read-only.",
            font=(UI_FONT_FAMILY, 11), text_color="#888888", justify="left"
        ).pack(anchor="w", padx=0, pady=(2, 0))
        if getattr(self, "language", "English (US)") not in ("English (US)", "English (UK)"):
            self._translate_cover_frame.pack(anchor="w", padx=20, pady=(8, 4))

        # Title / year overlay layout
        self._cover_layout_section_label = ctk.CTkLabel(
            card1_body, text="Title & year layout", font=(UI_FONT_FAMILY, 11),
            text_color="#4B5563")
        self._cover_layout_section_label.pack(anchor="w", padx=20, pady=(12, 4))

        layout_row = ctk.CTkFrame(card1_body, fg_color="transparent")
        layout_row.pack(fill="x", padx=16, pady=(0, 4))
        layout_row.grid_columnconfigure(0, weight=1)  # Force column to respect boundaries

        ctk.CTkSegmentedButton(
            layout_row,
            values=["Full Banners", "Boxed Labels"],
            variable=self.cover_layout_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E",
            unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8",
            text_color="#1A2B3C",
            command=lambda _v: self._on_cover_layout_changed()
        ).grid(row=0, column=0, sticky="ew")  # Changed pack to grid

        self._cover_year_side_frame = ctk.CTkFrame(card1_body, fg_color="transparent")
        ctk.CTkLabel(
            self._cover_year_side_frame, text="Year position (touches page edge)",
            font=(UI_FONT_FAMILY, 11), text_color="#4B5563"
        ).pack(anchor="w", padx=4, pady=(6, 2))

        # New strict container for the button
        year_btn_container = ctk.CTkFrame(self._cover_year_side_frame, fg_color="transparent")
        year_btn_container.pack(fill="x", padx=4)
        year_btn_container.grid_columnconfigure(0, weight=1)

        ctk.CTkSegmentedButton(
            year_btn_container,
            values=["Left", "Right"],
            variable=self.cover_year_side_var,
            selected_color="#5B87B0", selected_hover_color="#4E789E",
            unselected_color="#FFFFFF", unselected_hover_color="#F3F5F8",
            text_color="#1A2B3C",
            command=lambda _v: self._on_cover_year_side_changed()
        ).grid(row=0, column=0, sticky="ew")  # Changed pack to grid

        if self.cover_layout_var.get() == "Boxed Labels":
            self._cover_year_side_frame.pack(fill="x", padx=16, pady=(0, 4))

        self._update_cover_year_range_visibility()

        # Cover background colour
        ctk.CTkLabel(card1_body, text="Banner color", font=(UI_FONT_FAMILY, 11),
                     text_color="#4B5563").pack(anchor="w", padx=20, pady=(12, 4))
        bg_row = ctk.CTkFrame(card1_body, fg_color="transparent")
        bg_row.pack(fill="x", padx=16, pady=(0, 12))
        self._cover_bg_swatch = ctk.CTkButton(
            bg_row, text="", width=28, height=28, corner_radius=4,
            fg_color=self.cover_bg_color_var.get(), hover_color=self.cover_bg_color_var.get(),
            border_width=1, border_color="#CBD0D8",
            command=lambda: self._open_gray_color_picker(
                which="cover_bg", page_num=None,
                on_picked=lambda hx: (
                    self.cover_bg_color_var.set(hx),
                    globals().update({"PLANNER_COVER_BG_COLOR": hx}) if False else None,
                    self._cover_bg_swatch.configure(fg_color=hx, hover_color=hx),
                    self.refresh_cover_preview(),
                )
            )
        )
        self._cover_bg_swatch.pack(side="left", padx=2)
        ctk.CTkButton(
            bg_row, text="Pick…", width=48, height=28, corner_radius=4,
            fg_color="#3A3A3A", hover_color="#505050", text_color="#FFFFFF",
            font=(UI_FONT_FAMILY, 11),
            command=lambda: self._open_gray_color_picker(
                which="cover_bg", page_num=None,
                on_picked=self._on_cover_bg_picked
            )
        ).pack(side="left", padx=6)

        # Cover text colour. title + year labels
        ctk.CTkLabel(card1_body, text="Banner text color", font=(UI_FONT_FAMILY, 11),
                     text_color="#4B5563").pack(anchor="w", padx=20, pady=(4, 4))
        tx_row = ctk.CTkFrame(card1_body, fg_color="transparent")
        tx_row.pack(fill="x", padx=16, pady=(0, 20))
        self._cover_text_swatch = ctk.CTkButton(
            tx_row, text="", width=28, height=28, corner_radius=4,
            fg_color=self.cover_text_color_var.get(), hover_color=self.cover_text_color_var.get(),
            border_width=1, border_color="#CBD0D8",
            command=lambda: self._open_gray_color_picker(
                which="cover_text", page_num=None,
                on_picked=self._on_cover_text_picked
            )
        )
        self._cover_text_swatch.pack(side="left", padx=2)
        ctk.CTkButton(
            tx_row, text="Pick…", width=48, height=28, corner_radius=4,
            fg_color="#3A3A3A", hover_color="#505050", text_color="#FFFFFF",
            font=(UI_FONT_FAMILY, 11),
            command=lambda: self._open_gray_color_picker(
                which="cover_text", page_num=None,
                on_picked=self._on_cover_text_picked
            )
        ).pack(side="left", padx=6)

        # Right column: names + colors share the same width (scrollable so Colors is never clipped)
        right_col = ctk.CTkScrollableFrame(self.view_container, fg_color="transparent")
        right_col.grid(row=0, column=1, sticky="nsew", padx=(10, 0), rowspan=2)
        right_col.grid_columnconfigure(0, weight=1)
        self.view_container.grid_rowconfigure(0, weight=1)

        card2 = ctk.CTkFrame(right_col, fg_color="#FFFFFF", corner_radius=4, border_width=1,
                             border_color="#DDE1E7")
        card2.grid(row=0, column=0, sticky="ew")
        self._cover_title_card = card2
        self._cover_title_heading = ctk.CTkLabel(
            card2, text="Cover Title", font=(UI_FONT_FAMILY, 16, "bold"), text_color="#254D6E")
        self._cover_title_heading.pack(anchor="w", padx=20, pady=(12, 4))
        self._cover_title_hint = ctk.CTkLabel(
            card2,
            text="Default is Daily Journal on one line. Press Enter for a second line.",
            font=(UI_FONT_FAMILY, 12), text_color="gray", justify="left")
        self._cover_title_hint.pack(anchor="w", padx=20, pady=(0, 12))
        # Textbox: expands to 2 lines when the user inserts a single space
        self.doc_name_entry = ctk.CTkTextbox(card2, height=35, wrap="word")
        self.doc_name_entry.pack(fill="x", padx=22, pady=(0, 22))
        self.doc_name_entry.insert("1.0", self.doc_title_str)
        self._sync_cover_title_field_height()

        ctk.CTkLabel(card2, text="File Name", font=(UI_FONT_FAMILY, 16, "bold"), text_color="#254D6E").pack(
            anchor="w", padx=22, pady=(8, 6))
        ctk.CTkLabel(card2,
                     text="Name used for the exported PDF file\n(without the .pdf extension).",
                     font=(UI_FONT_FAMILY, 12), text_color="gray", justify="left").pack(anchor="w", padx=20,
                                                                                        pady=(0, 12))
        self.file_name_entry = ctk.CTkEntry(card2, height=35)
        self.file_name_entry.pack(fill="x", padx=20, pady=(0, 25))
        self.file_name_entry.insert(0, getattr(self, "file_name_str", self.doc_title_str))

        # Live update cover preview when title changes; persist after idle
        self.doc_name_entry.bind("<KeyRelease>", lambda e: self._on_cover_title_changed())
        self.doc_name_entry.bind("<KeyRelease>", lambda e: self._enforce_cover_title_two_lines(e), add="+")
        self.doc_name_entry.bind("<Return>", lambda e: self._on_cover_title_return(e))
        self.doc_name_entry.bind("<KeyPress-space>", lambda e: self.after(10, self._sync_cover_title_field_height))
        self.doc_name_entry.bind("<FocusOut>", lambda e: self._persist_cover_prefs())
        self.file_name_entry.bind("<KeyRelease>", lambda e: self._on_file_name_changed())
        self.file_name_entry.bind("<FocusOut>", lambda e: self._persist_cover_prefs())

        # --- Colors ---
        card3 = ctk.CTkFrame(right_col, fg_color="#FFFFFF", corner_radius=4, border_width=1,
                             border_color="#DDE1E7")
        card3.grid(row=1, column=0, sticky="ew", pady=(15, 0))
        ctk.CTkLabel(card3, text="Colors", font=(UI_FONT_FAMILY, 16, "bold"), text_color="#254D6E").pack(
            anchor="w", padx=20, pady=(12, 4))
        ctk.CTkLabel(card3,
                     text="Affects sidebar tabs, page 1/2/3 buttons,\ntop icon bar, and day boxes.",
                     font=(UI_FONT_FAMILY, 12), text_color="gray", justify="left").pack(anchor="w", padx=20, pady=(0, 12))

        self._build_color_controls(card3, page_num=None)

    def _persist_cover_prefs(self):
        """Save cover & colors + planner prefs so JSON always matches the UI."""
        try:
            # Keep in-memory title/file name in sync if the fields are open
            if hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists():
                try:
                    self.doc_title_str = self._cover_title_from_field() or self.doc_title_str
                except Exception:
                    pass
            if hasattr(self, "file_name_entry") and self.file_name_entry.winfo_exists():
                try:
                    val = self.file_name_entry.get().strip()
                    if val:
                        self.file_name_str = val
                except Exception:
                    pass
            self._save_app_prefs()
        except Exception:
            pass

    def _on_cover_display_toggled(self):
        """Show title / year / remove-cover toggles — refresh preview and persist."""
        self._update_cover_year_range_visibility()
        self.refresh_cover_preview()
        self._persist_cover_prefs()

    def _on_cover_year_range_toggled(self):
        global PLANNER_COVER_YEAR_RANGE
        academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
        PLANNER_COVER_YEAR_RANGE = bool(self.cover_year_range_var.get()) and not academic
        self.refresh_cover_preview()
        self._persist_cover_prefs()

    def _update_cover_year_range_visibility(self):
        """Year-range option under Show year, always above Title & year layout."""
        frame = getattr(self, "_cover_year_range_frame", None)
        if frame is None:
            return
        try:
            if not frame.winfo_exists():
                return
        except Exception:
            return
        show_year = bool(getattr(self, "show_cover_date_var", None) and self.show_cover_date_var.get())
        academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
        if show_year and not academic:
            try:
                frame.pack_forget()
            except Exception:
                pass
            anchor = getattr(self, "_cover_layout_section_label", None)
            # Same vertical rhythm as "Show year on cover" (pady=5);
            # layout section label keeps its original pady=(12, 4).
            try:
                if anchor is not None and anchor.winfo_exists():
                    frame.pack(anchor="w", padx=20, pady=5, before=anchor)
                else:
                    frame.pack(anchor="w", padx=20, pady=5)
            except Exception:
                try:
                    frame.pack(anchor="w", padx=20, pady=5)
                except Exception:
                    pass
        else:
            try:
                frame.pack_forget()
            except Exception:
                pass

    def _on_cover_year_side_changed(self):
        self.refresh_cover_preview()
        self._persist_cover_prefs()

    def _on_cover_layout_changed(self):
        """Show/hide year Left/Right control when Boxed Labels is selected."""
        if hasattr(self, "_cover_year_side_frame") and self._cover_year_side_frame.winfo_exists():
            if self.cover_layout_var.get() == "Boxed Labels":
                self._cover_year_side_frame.pack(fill="x", padx=16, pady=(0, 4))
            else:
                self._cover_year_side_frame.pack_forget()
        self.refresh_cover_preview()
        self._persist_cover_prefs()

    def _on_cover_bg_picked(self, hx):
        global PLANNER_COVER_BG_COLOR
        self.cover_bg_color_var.set(hx)
        PLANNER_COVER_BG_COLOR = hx
        if hasattr(self, "_cover_bg_swatch") and self._cover_bg_swatch.winfo_exists():
            self._cover_bg_swatch.configure(fg_color=hx, hover_color=hx)
        self.refresh_cover_preview()
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_cover_text_picked(self, hx):
        self.cover_text_color_var.set(hx)
        if hasattr(self, "_cover_text_swatch") and self._cover_text_swatch.winfo_exists():
            self._cover_text_swatch.configure(fg_color=hx, hover_color=hx)
        self.refresh_cover_preview()
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _cover_title_from_field(self):
        """Read cover title. Enter starts line 2 only; max two lines total."""
        if not (hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists()):
            return getattr(self, "doc_title_str", "Smart Notebook")
        try:
            raw = self.doc_name_entry.get("1.0", "end-1c")
        except Exception:
            try:
                raw = self.doc_name_entry.get()
            except Exception:
                raw = ""
        raw = (raw or "").replace("\r\n", "\n").replace("\r", "\n")
        parts = raw.split("\n")
        line1 = (parts[0] if parts else "").rstrip()
        # Anything after the first newline is line 2 (no third line)
        line2 = ""
        if len(parts) > 1:
            line2 = " ".join(p.strip() for p in parts[1:] if p is not None).strip()
        if line2:
            return line1 + "\n" + line2
        return line1.strip() or "Smart Notebook"

    def _cover_title_lines(self, title=None):
        """Split title into 1-2 lines using newline only (Enter), not spaces."""
        t = title if title is not None else getattr(self, "doc_title_str", "Smart Notebook")
        t = (t or "Smart Notebook").replace("\r\n", "\n").replace("\r", "\n")
        parts = t.split("\n")
        line1 = (parts[0] if parts else "").rstrip()
        line2 = ""
        if len(parts) > 1:
            line2 = " ".join(p.strip() for p in parts[1:] if p is not None).strip()
        if line2:
            return [line1 if line1 else " ", line2]
        return [line1.strip() or "Smart Notebook"]

    def _sync_cover_title_field_height(self):
        """Expand the title field when a second line (Enter) is present."""
        if not (hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists()):
            return
        try:
            txt = self._cover_title_from_field()
            h = 62 if ("\n" in txt) else 35
            self.doc_name_entry.configure(height=h)
        except Exception:
            pass

    def _enforce_cover_title_two_lines(self, event=None):
        """Block a third line: collapse extra newlines into line 2."""
        if not (hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists()):
            return
        try:
            raw = self.doc_name_entry.get("1.0", "end-1c")
        except Exception:
            return
        norm = (raw or "").replace("\r\n", "\n").replace("\r", "\n")
        if norm.count("\n") <= 1:
            return
        parts = norm.split("\n")
        line1 = parts[0]
        line2 = " ".join(p for p in parts[1:] if p is not None)
        fixed = line1 + "\n" + line2
        try:
            self.doc_name_entry.delete("1.0", "end")
            self.doc_name_entry.insert("1.0", fixed)
            self.doc_name_entry.mark_set("insert", "end-1c")
        except Exception:
            pass

    def _on_cover_title_return(self, event=None):
        """Allow only one Enter (second line). Block further Returns."""
        try:
            raw = self.doc_name_entry.get("1.0", "end-1c")
        except Exception:
            return
        if "\n" in (raw or "").replace("\r\n", "\n").replace("\r", "\n"):
            return "break"  # already has a second line
        return None

    def _on_cover_title_changed(self):
        if hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists():
            if not (hasattr(self, "translate_cover_var") and self.translate_cover_var.get()):
                self.doc_title_str = self._cover_title_from_field()
            self._sync_cover_title_field_height()

        # Cancel the previous timer if the user is still typing
        if hasattr(self, "_cover_preview_timer"):
            try:
                self.after_cancel(self._cover_preview_timer)
            except Exception:
                pass

        # Wait 400 milliseconds after they stop typing before generating the heavy PDF preview
        self._cover_preview_timer = self.after(400, self.refresh_cover_preview)
        # Debounced JSON persist so title/year/layout choices survive restarts
        if hasattr(self, "_cover_prefs_timer"):
            try:
                self.after_cancel(self._cover_prefs_timer)
            except Exception:
                pass
        self._cover_prefs_timer = self.after(800, self._persist_cover_prefs)

    def _on_file_name_changed(self):
        if hasattr(self, "file_name_entry") and self.file_name_entry.winfo_exists():
            try:
                val = self.file_name_entry.get().strip()
                if val:
                    self.file_name_str = val
            except Exception:
                pass
        if hasattr(self, "_cover_prefs_timer"):
            try:
                self.after_cancel(self._cover_prefs_timer)
            except Exception:
                pass
        self._cover_prefs_timer = self.after(800, self._persist_cover_prefs)

    def _on_translate_cover_toggled(self):
        """When Translate cover is on (non-English only), lock title to Smart Notebook and grey the option."""
        translate_on = bool(self.translate_cover_var.get()) and getattr(
            self, "language", "English (US)"
        ) not in ("English (US)", "English (UK)")
        if hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists():
            if translate_on:
                self.doc_name_entry.configure(state="normal")
                self.doc_name_entry.delete("1.0", "end")
                self.doc_name_entry.insert("1.0", "Smart Notebook")
                self.doc_name_entry.configure(
                    state="disabled",
                    text_color="#9CA3AF",
                    fg_color="#F3F4F6",
                    border_color="#E5E7EB",
                )
                self.doc_title_str = "Smart Notebook"
            else:
                self.doc_name_entry.configure(
                    state="normal",
                    text_color=("#1A1A1A", "#E5E5E5"),
                    fg_color=("#F9F9FA", "#343638"),
                    border_color=("#979DA2", "#565B5E"),
                )
                if not self._cover_title_from_field():
                    self.doc_name_entry.insert("1.0", self.doc_title_str or "Smart Notebook")
        if hasattr(self, "_cover_title_heading") and self._cover_title_heading.winfo_exists():
            self._cover_title_heading.configure(
                text_color="#9CA3AF" if translate_on else "#254D6E"
            )
        if hasattr(self, "_cover_title_hint") and self._cover_title_hint.winfo_exists():
            self._cover_title_hint.configure(
                text_color="#C0C4C9" if translate_on else "gray"
            )
        if hasattr(self, "_cover_title_card") and self._cover_title_card.winfo_exists():
            self._cover_title_card.configure(
                border_color="#E5E7EB" if translate_on else "#DDE1E7",
                fg_color="#F9FAFB" if translate_on else "#FFFFFF",
            )
        self.refresh_cover_preview()
        self._persist_cover_prefs()


    def _refresh_color_previews(self, page_num=None):
        """Refresh live PDF preview after a color change."""
        if page_num is not None:
            self.render_live_page_preview(page_num)
        elif getattr(self, "current_preview_page", None) is not None:
            self.render_live_page_preview(self.current_preview_page)
        elif getattr(self, "current_view", None) == "daily":
            self.render_live_pdf_preview()

    def _on_tab_color_changed(self, which, hex_color, page_num=None):
        global PLANNER_ACTIVE_TAB_COLOR, PLANNER_INACTIVE_TAB_COLOR
        hex_color = (hex_color or "").strip()
        if not hex_color.startswith("#"):
            hex_color = "#" + hex_color
        hex_color = hex_color[:7]
        if which == "active":
            self.active_tab_color_var.set(hex_color)
            PLANNER_ACTIVE_TAB_COLOR = hex_color
        else:
            self.inactive_tab_color_var.set(hex_color)
            PLANNER_INACTIVE_TAB_COLOR = hex_color
        self._refresh_color_previews(page_num)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_inactive_icon_bar_toggled(self, page_num=None):
        global PLANNER_SHOW_INACTIVE_ICON_BAR
        PLANNER_SHOW_INACTIVE_ICON_BAR = bool(self.show_inactive_icon_bar_var.get())
        self._refresh_color_previews(page_num)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_inactive_day_boxes_toggled(self, page_num=None):
        global PLANNER_SHOW_INACTIVE_DAY_BOXES
        PLANNER_SHOW_INACTIVE_DAY_BOXES = bool(self.show_inactive_day_boxes_var.get())
        self._refresh_color_previews(page_num)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_daily_weekend_date_black_on_active_toggled(self):
        global PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE
        PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE = bool(
            self.daily_weekend_date_black_on_active_var.get()
        )
        cp = getattr(self, "current_preview_page", None)
        if cp in (1, 2, 3):
            self.render_live_page_preview(cp)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_monthly_index_fill_changed(self, hex_color):
        global PLANNER_MONTHLY_INDEX_DATE_FILL
        hx = _to_gray_hex(hex_color or "#EEEEEE")
        self.monthly_index_date_fill_var.set(hx[:7])
        PLANNER_MONTHLY_INDEX_DATE_FILL = hx[:7]
        self.render_live_page_preview(21)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_monthly_index_weekend_day_changed(self, hex_color):
        global PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR
        hx = _to_gray_hex(hex_color or "#333333")
        self.monthly_index_weekend_day_color_var.set(hx[:7])
        PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR = hx[:7]
        self.render_live_page_preview(21)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_monthly_index_weekend_white_bg_toggled(self, page_num=21):
        global PLANNER_MONTHLY_INDEX_WEEKEND_WHITE_BG
        PLANNER_MONTHLY_INDEX_WEEKEND_WHITE_BG = bool(self.monthly_index_weekend_white_bg_var.get())
        try:
            self.render_live_page_preview(page_num)
        except Exception:
            pass


    def _on_calendar_color_changed(self, which, hex_color, page_num=None):
        """Live-update weekend shade / weekend date / daily weekend / list weekend colors."""
        global PLANNER_WEEKEND_SHADE_COLOR, PLANNER_WEEKEND_DATE_COLOR
        global PLANNER_DAILY_WEEKEND_BOX_COLOR, PLANNER_DAILY_WEEKEND_DATE_COLOR
        global PLANNER_LIST_WEEKEND_DATE_COLOR
        hex_color = (hex_color or "").strip()
        if not hex_color.startswith("#"):
            hex_color = "#" + hex_color
        hex_color = hex_color[:7]
        if which == "weekend_shade":
            if page_num in getattr(self, "page_weekend_shade_color", {}):
                self.page_weekend_shade_color[page_num].set(hex_color)
            else:
                self.weekend_shade_color_var.set(hex_color)
                PLANNER_WEEKEND_SHADE_COLOR = hex_color
        elif which in ("weekend_date", "calendar_text"):
            if page_num in getattr(self, "page_weekend_date_color", {}):
                self.page_weekend_date_color[page_num].set(hex_color)
            else:
                self.weekend_date_color_var.set(hex_color)
                PLANNER_WEEKEND_DATE_COLOR = hex_color
        elif which == "daily_weekend_box":
            self.daily_weekend_box_color_var.set(hex_color)
            PLANNER_DAILY_WEEKEND_BOX_COLOR = hex_color
        elif which == "daily_weekend_date":
            self.daily_weekend_date_color_var.set(hex_color)
            PLANNER_DAILY_WEEKEND_DATE_COLOR = hex_color
        elif which == "list_weekend_date":
            if page_num in getattr(self, "page_list_weekend_date_color", {}):
                self.page_list_weekend_date_color[page_num].set(hex_color)
            else:
                self.list_weekend_date_color_var.set(hex_color)
                PLANNER_LIST_WEEKEND_DATE_COLOR = hex_color
        # Refresh previews
        if page_num in (4, 5, 6) or page_num in (14, 15, 19, 20, 21, 22, 25):
            self.render_live_page_preview(page_num)
        elif which in ("daily_weekend_box", "daily_weekend_date"):
            if getattr(self, "current_view", None) == "daily":
                self.render_live_pdf_preview()
        elif getattr(self, "current_preview_page", None) is not None:
            self.render_live_page_preview(self.current_preview_page)
        elif page_num is None:
            cv = getattr(self, "current_view", None)
            core = {"monthly_cal": 4, "quarterly_over": 5, "yearly_cal": 6}
            if cv in core:
                self.render_live_page_preview(core[cv])
            elif cv == "daily":
                self.render_live_pdf_preview()
        # Persist global calendar/weekend colors to app prefs. Per-page overrides
        # remain session-only until the user saves a .gdverse project (same as
        # optional sections); globals match tab/cover color auto-save behavior.
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _on_shade_weekends_toggled(self, page_num=None):
        global PLANNER_SHADE_WEEKENDS
        if page_num in getattr(self, "page_shade_weekends", {}):
            # Per-page toggle only affects that page
            pass
        else:
            PLANNER_SHADE_WEEKENDS = bool(self.shade_weekends_var.get())
            for pn in (4, 5, 6):
                if pn in self.page_shade_weekends:
                    self.page_shade_weekends[pn].set(PLANNER_SHADE_WEEKENDS)
        if page_num in (4, 5, 6):
            self.render_live_page_preview(page_num)
        try:
            self._save_app_prefs()
        except Exception:
            pass

    def _apply_calendar_weekend_colors_global(self):
        _r = self._apply_calendar_weekend_colors_global__impl()
        try:
            self._refresh_swatch_rows()
        except Exception:
            pass
        return _r

    def _undo_calendar_weekend_colors_global(self):
        _r = self._undo_calendar_weekend_colors_global__impl()
        try:
            self._refresh_swatch_rows()
        except Exception:
            pass
        return _r

    def _apply_list_weekend_colors_global(self):
        _r = self._apply_list_weekend_colors_global__impl()
        try:
            self._refresh_swatch_rows()
        except Exception:
            pass
        return _r

    def _undo_list_weekend_colors_global(self):
        _r = self._undo_list_weekend_colors_global__impl()
        try:
            self._refresh_swatch_rows()
        except Exception:
            pass
        return _r

    def _apply_daily_weekend_colors_global(self):
        _r = self._apply_daily_weekend_colors_global__impl()
        try:
            self._refresh_swatch_rows()
        except Exception:
            pass
        return _r

    def _undo_daily_weekend_colors_global(self):
        _r = self._undo_daily_weekend_colors_global__impl()
        try:
            self._refresh_swatch_rows()
        except Exception:
            pass
        return _r

    def _app_only_swatch_value(self, which):
        """Current value for swatch targets that exist only in the Smart Notebook."""
        if which == "monthly_index_fill":
            return self.monthly_index_date_fill_var.get()
        if which == "monthly_index_weekend_day":
            return self.monthly_index_weekend_day_color_var.get()
        if which == "project_mt":
            v = getattr(self, "_project_mt_col_var", None)
            return v.get() if v is not None else None
        if which == "tracking_weekend_day":
            v = self.daily_page_cfg[1].get("tracking_weekend_day_color")
            return v.get() if v is not None else None
        return None

    def _apply_app_only_swatch(self, which, hx):
        """Store a picked/selected color for the Smart Notebook-only swatch targets."""
        if which == "monthly_index_fill":
            self._on_monthly_index_fill_changed(hx)
            return True
        if which == "monthly_index_weekend_day":
            self._on_monthly_index_weekend_day_changed(hx)
            return True
        if which == "project_mt":
            try:
                self._project_mt_col_var.set(hx)
            except Exception:
                pass
            return True
        if which == "tracking_weekend_day":
            v = self.daily_page_cfg[1].get("tracking_weekend_day_color")
            if v is not None:
                v.set(hx)
            try:
                self.render_live_pdf_preview()
            except Exception:
                pass
            return True
        return False

    def _apply_calendar_weekend_colors_global__impl(self):
        """Push current global calendar weekend colors to pages 4–6; snapshot for Undo."""
        global PLANNER_WEEKEND_SHADE_COLOR, PLANNER_WEEKEND_DATE_COLOR, PLANNER_SHADE_WEEKENDS
        snap = {
            "shade_on": {pn: self.page_shade_weekends[pn].get() for pn in (4, 5, 6)},
            "shade_color": {pn: self.page_weekend_shade_color[pn].get() for pn in (4, 5, 6)},
            "date_color": {pn: self.page_weekend_date_color[pn].get() for pn in (4, 5, 6)},
        }
        self._calendar_color_apply_snapshot = snap
        sc = self.weekend_shade_color_var.get() or "#EEEEEE"
        dc = self.weekend_date_color_var.get() or "#333333"
        on = bool(self.shade_weekends_var.get())
        PLANNER_WEEKEND_SHADE_COLOR = sc
        PLANNER_WEEKEND_DATE_COLOR = dc
        PLANNER_SHADE_WEEKENDS = on
        for pn in (4, 5, 6):
            self.page_shade_weekends[pn].set(on)
            self.page_weekend_shade_color[pn].set(sc)
            self.page_weekend_date_color[pn].set(dc)
        if hasattr(self, "_undo_cal_weekend_btn") and self._undo_cal_weekend_btn.winfo_exists():
            self._undo_cal_weekend_btn.configure(state="normal")
        cv = getattr(self, "current_view", None)
        core = {"monthly_cal": 4, "quarterly_over": 5, "yearly_cal": 6}
        if cv in core:
            self.render_live_page_preview(core[cv])
        try:
            self._save_app_prefs()
        except Exception:
            pass
    def _apply_daily_weekend_colors_global__impl(self):
        """Commit daily-pages weekend date color; snapshot prior committed value for Undo."""
        global PLANNER_DAILY_WEEKEND_DATE_COLOR
        current = self.daily_weekend_date_color_var.get() or "#333333"
        self._daily_weekend_color_apply_snapshot = getattr(
            self, "_daily_weekend_date_committed", "#333333"
        )
        self._daily_weekend_date_committed = current
        PLANNER_DAILY_WEEKEND_DATE_COLOR = current
        self.daily_weekend_date_color_var.set(current)
        if hasattr(self, "_undo_daily_weekend_btn") and self._undo_daily_weekend_btn.winfo_exists():
            self._undo_daily_weekend_btn.configure(state="normal")
        cp = getattr(self, "current_preview_page", None)
        if cp in (1, 2, 3):
            self.render_live_page_preview(cp)
        try:
            self._save_app_prefs()
        except Exception:
            pass
    def _apply_list_weekend_colors_global__impl(self):
        """Push global list weekend date color to meal/wellness/review/spending/trackers/schedule."""
        global PLANNER_LIST_WEEKEND_DATE_COLOR
        pages = (14, 15, 19, 20, 21, 22, 25)
        snap = {pn: self.page_list_weekend_date_color[pn].get() for pn in pages}
        self._list_weekend_color_apply_snapshot = snap
        dc = self.list_weekend_date_color_var.get() or "#333333"
        PLANNER_LIST_WEEKEND_DATE_COLOR = dc
        for pn in pages:
            self.page_list_weekend_date_color[pn].set(dc)
        if hasattr(self, "_undo_list_weekend_btn") and self._undo_list_weekend_btn.winfo_exists():
            self._undo_list_weekend_btn.configure(state="normal")
        cp = getattr(self, "current_preview_page", None)
        if cp in pages:
            self.render_live_page_preview(cp)
        try:
            self._save_app_prefs()
        except Exception:
            pass
    def _undo_calendar_weekend_colors_global__impl(self):
        snap = self._calendar_color_apply_snapshot
        if not snap:
            return
        for pn in (4, 5, 6):
            self.page_shade_weekends[pn].set(snap["shade_on"][pn])
            self.page_weekend_shade_color[pn].set(snap["shade_color"][pn])
            self.page_weekend_date_color[pn].set(snap["date_color"][pn])
        self._calendar_color_apply_snapshot = None
        if hasattr(self, "_undo_cal_weekend_btn") and self._undo_cal_weekend_btn.winfo_exists():
            self._undo_cal_weekend_btn.configure(state="disabled")
        cv = getattr(self, "current_view", None)
        core = {"monthly_cal": 4, "quarterly_over": 5, "yearly_cal": 6}
        if cv in core:
            self.render_live_page_preview(core[cv])
        try:
            self._save_app_prefs()
        except Exception:
            pass
    def _undo_daily_weekend_colors_global__impl(self):
        snap = self._daily_weekend_color_apply_snapshot
        if not snap:
            return
        global PLANNER_DAILY_WEEKEND_DATE_COLOR
        self.daily_weekend_date_color_var.set(snap)
        PLANNER_DAILY_WEEKEND_DATE_COLOR = snap
        self._daily_weekend_date_committed = snap
        self._daily_weekend_color_apply_snapshot = None
        if hasattr(self, "_undo_daily_weekend_btn") and self._undo_daily_weekend_btn.winfo_exists():
            self._undo_daily_weekend_btn.configure(state="disabled")
        cp = getattr(self, "current_preview_page", None)
        if cp in (1, 2, 3):
            self.render_live_page_preview(cp)
        try:
            self._save_app_prefs()
        except Exception:
            pass
    def _undo_list_weekend_colors_global__impl(self):
        snap = self._list_weekend_color_apply_snapshot
        if not snap:
            return
        for pn, val in snap.items():
            self.page_list_weekend_date_color[pn].set(val)
        self._list_weekend_color_apply_snapshot = None
        if hasattr(self, "_undo_list_weekend_btn") and self._undo_list_weekend_btn.winfo_exists():
            self._undo_list_weekend_btn.configure(state="disabled")
        cp = getattr(self, "current_preview_page", None)
        if cp in snap:
            self.render_live_page_preview(cp)
        try:
            self._save_app_prefs()
        except Exception:
            pass
    def _refresh_swatch_rows(self):
        """Re-sync every swatch row's highlight + hex entry with the real variable values."""
        for which, page_num, btn_refs, frame, holder in list(getattr(self, "_swatch_rows", [])):
            try:
                if not frame.winfo_exists():
                    continue
                cur = (self._swatch_current_value(which, page_num) or "#FFFFFF").upper()
                for b, h in btn_refs:
                    if (h or "#FFFFFF").upper() == cur:
                        b.configure(border_width=2, border_color="#2F5F86")
                    else:
                        b.configure(border_width=1, border_color="#CBD0D8")
                ent = holder.get("entry")
                if ent is not None and ent.winfo_exists():
                    ent.delete(0, "end")
                    ent.insert(0, cur)
            except Exception:
                pass
    def _regray_all_colors(self):
        """Convert any non-gray color (old Paper Pro saves/prefs) to gray, in vars + globals."""
        def _fix_var(v, tab=False):
            try:
                cur = v.get()
                if tab:
                    if cur and not _is_tab_gray(cur):
                        v.set(_to_gray_hex(cur, snap=False))
                elif cur and not _is_grayish(cur):
                    v.set(_to_gray_hex(cur))
            except Exception:
                pass
        for name in ("active_tab_color_var", "inactive_tab_color_var"):
            if hasattr(self, name):
                _fix_var(getattr(self, name), tab=True)
        for name in ("cover_bg_color_var",
                     "cover_text_color_var", "weekend_shade_color_var", "weekend_date_color_var",
                     "daily_weekend_box_color_var", "daily_weekend_date_color_var",
                     "list_weekend_date_color_var", "index_no_column_color_var",
                     "major_tasks_no_column_color_var", "resources_no_column_color_var",
                     "monthly_index_date_fill_var", "monthly_index_weekend_day_color_var"):
            if hasattr(self, name):
                _fix_var(getattr(self, name))
        for dname in ("page_weekend_shade_color", "page_weekend_date_color", "page_list_weekend_date_color"):
            for v in getattr(self, dname, {}).values():
                _fix_var(v)
        if hasattr(self, "_project_mt_col_var"):
            _fix_var(self._project_mt_col_var)
        _tw = self.daily_page_cfg[1].get("tracking_weekend_day_color") if hasattr(self, "daily_page_cfg") else None
        if _tw is not None:
            _fix_var(_tw)
        _g = globals()
        for gname in ("PLANNER_ACTIVE_TAB_COLOR", "PLANNER_INACTIVE_TAB_COLOR"):
            cur = _g.get(gname)
            if cur and not _is_tab_gray(cur):
                _g[gname] = _to_gray_hex(cur, snap=False)
        for gname in ("PLANNER_COVER_BG_COLOR",
                      "PLANNER_WEEKEND_SHADE_COLOR", "PLANNER_WEEKEND_DATE_COLOR",
                      "PLANNER_DAILY_WEEKEND_BOX_COLOR", "PLANNER_DAILY_WEEKEND_DATE_COLOR",
                      "PLANNER_LIST_WEEKEND_DATE_COLOR", "PLANNER_INDEX_NO_COLUMN_COLOR",
                      "PLANNER_MAJOR_TASKS_NO_COLUMN_COLOR", "PLANNER_RESOURCES_NO_COLUMN_COLOR",
                      "PLANNER_MONTHLY_INDEX_DATE_FILL", "PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR"):
            cur = _g.get(gname)
            if cur and not _is_grayish(cur):
                _g[gname] = _to_gray_hex(cur)
    def _swatch_current_value(self, which, page_num=None):
        if which == "active":
            return self.active_tab_color_var.get()
        if which == "inactive":
            return self.inactive_tab_color_var.get()
        if which == "weekend_shade":
            if page_num in getattr(self, "page_weekend_shade_color", {}):
                return self.page_weekend_shade_color[page_num].get()
            return self.weekend_shade_color_var.get()
        if which in ("weekend_date", "calendar_text"):
            if page_num in getattr(self, "page_weekend_date_color", {}):
                return self.page_weekend_date_color[page_num].get()
            return self.weekend_date_color_var.get()
        if which == "daily_weekend_box":
            return self.daily_weekend_box_color_var.get()
        if which == "daily_weekend_date":
            return self.daily_weekend_date_color_var.get()
        if which == "list_weekend_date":
            if page_num in getattr(self, "page_list_weekend_date_color", {}):
                return self.page_list_weekend_date_color[page_num].get()
            return self.list_weekend_date_color_var.get()
        if which == "index_no_column":
            return self.index_no_column_color_var.get()
        if which == "major_tasks_no_column":
            return self.major_tasks_no_column_color_var.get()
        if which == "resources_no_column":
            return self.resources_no_column_color_var.get() or "#FFFFFF"
        return self._app_only_swatch_value(which) or "#A6AEB7"
    def _build_color_controls(self, parent, page_num=None):
        """Shared color UI: swatches + custom hex + toggles. Used in Style and each section creator."""
        # Active color row
        ctk.CTkLabel(parent, text="Active tabs", font=(UI_FONT_FAMILY, 12), text_color="#4B5563").pack(
            anchor="w", padx=20, pady=(4, 4))
        self._pack_swatch_row(parent, which="active", page_num=page_num)

        # Inactive color row
        ctk.CTkLabel(parent, text="Inactive tabs", font=(UI_FONT_FAMILY, 12), text_color="#4B5563").pack(
            anchor="w", padx=20, pady=(10, 4))
        self._pack_swatch_row(parent, which="inactive", page_num=page_num)

        # Toggles
        ctk.CTkSwitch(
            parent, text="Fill inactive top icon bars",
            variable=self.show_inactive_icon_bar_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=lambda: self._on_inactive_icon_bar_toggled(page_num)
        ).pack(anchor="w", padx=20, pady=(12, 4))
        ctk.CTkSwitch(
            parent, text="Fill inactive day boxes (pages 1–3)",
            variable=self.show_inactive_day_boxes_var,
            text_color="#4B5563", font=(UI_FONT_FAMILY, 12), progress_color="#2F5F86",
            command=lambda: self._on_inactive_day_boxes_toggled(page_num)
        ).pack(anchor="w", padx=20, pady=(4, 16))
        # Calendar / list weekend colors live only on daily pages, calendar pages 4–6,
        # and the day-list pages — not in the shared style Colors card.

    def _open_gray_color_picker(self, which="active", page_num=None, on_picked=None):
        """Grayscale-only color picker (Remarkable 2). Floating panel. background stays visible for live updates.
        Cancel restores the color that was active when the picker opened."""
        if which == "active":
            current = self.active_tab_color_var.get()
        elif which == "inactive":
            current = self.inactive_tab_color_var.get()
        elif which == "cover_bg":
            current = self.cover_bg_color_var.get()
        elif which == "cover_text":
            current = self.cover_text_color_var.get()
        elif which == "weekend_shade":
            if page_num in getattr(self, "page_weekend_shade_color", {}):
                current = self.page_weekend_shade_color[page_num].get()
            else:
                current = self.weekend_shade_color_var.get()
        elif which in ("weekend_date", "calendar_text"):
            if page_num in getattr(self, "page_weekend_date_color", {}):
                current = self.page_weekend_date_color[page_num].get()
            else:
                current = self.weekend_date_color_var.get()
        elif which == "daily_weekend_box":
            current = self.daily_weekend_box_color_var.get()
        elif which == "daily_weekend_date":
            current = self.daily_weekend_date_color_var.get()
        elif which == "list_weekend_date":
            if page_num in getattr(self, "page_list_weekend_date_color", {}):
                current = self.page_list_weekend_date_color[page_num].get()
            else:
                current = self.list_weekend_date_color_var.get()
        elif which == "index_no_column":
            current = self.index_no_column_color_var.get()
        elif which == "major_tasks_no_column":
            current = self.major_tasks_no_column_color_var.get()
        elif which == "resources_no_column":
            current = self.resources_no_column_color_var.get() or "#FFFFFF"
        else:
            current = self._app_only_swatch_value(which) or "#A6AEB7"
        original_hex = (current or "#A6AEB7")
        if not original_hex.startswith("#"):
            original_hex = "#" + original_hex
        current = original_hex.lstrip("#")
        try:
            v0 = int(round((int(current[0:2], 16) + int(current[2:4], 16) + int(current[4:6], 16)) / 3))
            if which not in ("active", "inactive"):
                v0 = int(round(v0 / 17.0)) * 17
        except Exception:
            v0 = 166
            original_hex = f"#{v0:02X}{v0:02X}{v0:02X}"

        # Close any existing picker (without restoring — user opened a new one)
        if hasattr(self, "_color_picker_box") and self._color_picker_box.winfo_exists():
            try:
                self._color_picker_box.destroy()
            except Exception:
                pass

        # Floating panel only. do NOT dim/block the rest of the UI
        box = ctk.CTkFrame(self, fg_color="#2B2B2B", corner_radius=4, width=420, height=340,
                           border_width=1, border_color="#4B5563")
        box.place(relx=0.55, rely=0.45, anchor="center")
        box.pack_propagate(False)
        self._color_picker_box = box
        overlay = box  # so existing destroy() calls still work

        ctk.CTkLabel(box, text="Color Picker", font=(UI_FONT_FAMILY, 16, "bold"),
                     text_color="#FFFFFF").pack(anchor="w", padx=20, pady=(16, 8))
        ctk.CTkLabel(box, text="Grayscale only (white → black) for reMarkable 2 / Paper Pure",
                     font=(UI_FONT_FAMILY, 11), text_color="#AAAAAA").pack(anchor="w", padx=20, pady=(0, 10))

        body = ctk.CTkFrame(box, fg_color="transparent")
        body.pack(fill="x", padx=20)

        # Gradient bar (drawn as many small segments)
        grad = ctk.CTkFrame(body, fg_color="transparent", height=28)
        grad.pack(fill="x", pady=(0, 8))
        for i in range(32):
            g = int(255 * i / 31)
            hx = f"#{g:02X}{g:02X}{g:02X}"
            ctk.CTkFrame(grad, width=11, height=28, fg_color=hx, corner_radius=0).pack(side="left")

        # Preview + fields
        mid = ctk.CTkFrame(body, fg_color="transparent")
        mid.pack(fill="x", pady=8)
        preview = ctk.CTkFrame(mid, width=72, height=72, corner_radius=3,
                               fg_color=f"#{v0:02X}{v0:02X}{v0:02X}", border_width=1, border_color="#4B5563")
        preview.pack(side="left", padx=(0, 16))
        preview.pack_propagate(False)

        fields = ctk.CTkFrame(mid, fg_color="transparent")
        fields.pack(side="left", fill="x", expand=True)

        _tab_exact = which in ("active", "inactive")
        val_var = ctk.IntVar(value=v0)
        hex_var = ctk.StringVar(value=f"#{v0:02X}{v0:02X}{v0:02X}")

        def _apply_live(hx):
            """Apply color temporarily for live preview (OK commits; Cancel reverts)."""
            if which in ("active", "inactive"):
                self._on_tab_color_changed(which, hx, page_num)
            elif which in ("cover_bg", "cover_text") and on_picked:
                on_picked(hx)
            elif which in ("weekend_shade", "weekend_date", "calendar_text", "daily_weekend_box", "daily_weekend_date", "list_weekend_date",
                         "index_no_column", "major_tasks_no_column", "resources_no_column"):
                self._on_calendar_color_changed(which, hx, page_num)
            else:
                self._apply_app_only_swatch(which, hx)
                if on_picked:
                    on_picked(hx)

        def _sync_from_val(v=None, live=True):
            try:
                v = int(val_var.get())
            except Exception:
                v = 0
            if _tab_exact:
                v = max(0, min(255, v))   # tabs: identical to gui.py
            else:
                v = max(0, min(15, int(round(v / 17.0)))) * 17  # snap to the 16 e-ink gray levels
                val_var.set(v)
            hx = f"#{v:02X}{v:02X}{v:02X}"
            hex_var.set(hx)
            preview.configure(fg_color=hx)
            try:
                r_entry.delete(0, "end"); r_entry.insert(0, str(v))
                g_entry.delete(0, "end"); g_entry.insert(0, str(v))
                b_entry.delete(0, "end"); b_entry.insert(0, str(v))
            except Exception:
                pass
            # Live update while dragging (all supported which values)
            if live:
                _apply_live(hx)

        slider = ctk.CTkSlider(fields, from_=0, to=255, number_of_steps=(255 if _tab_exact else 15),
                               variable=val_var, command=lambda _v: _sync_from_val(),
                               progress_color="#888888", button_color="#DDE1E7")
        slider.pack(fill="x", pady=(0, 8))

        row_hex = ctk.CTkFrame(fields, fg_color="transparent")
        row_hex.pack(fill="x", pady=2)
        ctk.CTkLabel(row_hex, text="#", text_color="#CBD0D8", width=20).pack(side="left")
        hex_entry = ctk.CTkEntry(row_hex, textvariable=hex_var, width=90, height=28)
        hex_entry.pack(side="left")

        def _from_hex(_e=None):
            s = hex_var.get().strip().lstrip("#")
            if len(s) == 6:
                try:
                    # Force grayscale: average channels
                    r = int(s[0:2], 16); g = int(s[2:4], 16); b = int(s[4:6], 16)
                    v = int(round((r + g + b) / 3))
                    val_var.set(v)
                    _sync_from_val()
                except Exception:
                    pass
        hex_entry.bind("<Return>", _from_hex)
        hex_entry.bind("<FocusOut>", _from_hex)

        row_rgb = ctk.CTkFrame(fields, fg_color="transparent")
        row_rgb.pack(fill="x", pady=6)
        def _rgb_field(parent, label):
            f = ctk.CTkFrame(parent, fg_color="transparent")
            f.pack(side="left", padx=(0, 8))
            ctk.CTkLabel(f, text=label, text_color="#AAAAAA", width=16).pack(side="left")
            e = ctk.CTkEntry(f, width=48, height=28)
            e.pack(side="left")
            e.insert(0, str(v0))
            return e
        r_entry = _rgb_field(row_rgb, "R")
        g_entry = _rgb_field(row_rgb, "G")
        b_entry = _rgb_field(row_rgb, "B")

        def _from_rgb(_e=None):
            try:
                r = int(r_entry.get() or 0)
                g = int(g_entry.get() or 0)
                b = int(b_entry.get() or 0)
                v = int(round((max(0, min(255, r)) + max(0, min(255, g)) + max(0, min(255, b))) / 3))
                val_var.set(v)
                _sync_from_val()
            except Exception:
                pass
        for e in (r_entry, g_entry, b_entry):
            e.bind("<Return>", _from_rgb)
            e.bind("<FocusOut>", _from_rgb)

        btns = ctk.CTkFrame(box, fg_color="transparent")
        btns.pack(side="bottom", fill="x", padx=20, pady=16)

        def _ok():
            hx = hex_var.get().strip()
            if not hx.startswith("#"):
                hx = "#" + hx
            if which in ("active", "inactive"):
                self._on_tab_color_changed(which, hx, page_num)
            elif which in ("weekend_shade", "weekend_date", "calendar_text", "daily_weekend_box", "daily_weekend_date", "list_weekend_date",
                         "index_no_column", "major_tasks_no_column", "resources_no_column"):
                self._on_calendar_color_changed(which, hx, page_num)
            self._apply_app_only_swatch(which, hx)
            if on_picked:
                on_picked(hx)
            try:
                overlay.destroy()
            except Exception:
                pass

        def _cancel():
            # Restore the color that was active when the picker opened
            _apply_live(original_hex)
            try:
                overlay.destroy()
            except Exception:
                pass

        ctk.CTkButton(btns, text="Cancel", width=90, fg_color="#444444", hover_color="#4B5563",
                      command=_cancel).pack(side="right", padx=(8, 0))
        ctk.CTkButton(btns, text="OK", width=90, fg_color="#2F5F86", hover_color="#254D6E",
                      command=_ok).pack(side="right")

        _sync_from_val(live=False)

    def _pack_swatch_row(self, parent, which="active", page_num=None):
        """Row of color swatches + picker + Custom expand with hex entry."""
        if which == "active":
            current = self.active_tab_color_var.get()
        elif which == "inactive":
            current = self.inactive_tab_color_var.get()
        elif which == "weekend_shade":
            if page_num in getattr(self, "page_weekend_shade_color", {}):
                current = self.page_weekend_shade_color[page_num].get()
            else:
                current = self.weekend_shade_color_var.get()
        elif which in ("weekend_date", "calendar_text"):
            if page_num in getattr(self, "page_weekend_date_color", {}):
                current = self.page_weekend_date_color[page_num].get()
            else:
                current = self.weekend_date_color_var.get()
        elif which == "daily_weekend_box":
            current = self.daily_weekend_box_color_var.get()
        elif which == "daily_weekend_date":
            current = self.daily_weekend_date_color_var.get()
        elif which == "list_weekend_date":
            if page_num in getattr(self, "page_list_weekend_date_color", {}):
                current = self.page_list_weekend_date_color[page_num].get()
            else:
                current = self.list_weekend_date_color_var.get()
        elif which == "index_no_column":
            current = self.index_no_column_color_var.get()
        elif which == "major_tasks_no_column":
            current = self.major_tasks_no_column_color_var.get()
        elif which == "resources_no_column":
            current = self.resources_no_column_color_var.get() or "#FFFFFF"
        else:
            current = self._app_only_swatch_value(which) or "#A6AEB7"
        current = (current or "").upper()

        row = ctk.CTkFrame(parent, fg_color="transparent")
        row.pack(fill="x", padx=16, pady=2)

        # Swatches
        swatch_frame = ctk.CTkFrame(row, fg_color="transparent")
        swatch_frame.pack(side="top", fill="x")

        btn_refs = []
        # Register so highlights can be re-synced after Reset / Load / Undo
        # (otherwise a stale "Black" highlight can remain while the real value is red).
        if not hasattr(self, "_swatch_rows"):
            self._swatch_rows = []
        self._swatch_rows = [r for r in self._swatch_rows if r[3].winfo_exists()]
        _entry_holder = {}
        self._swatch_rows.append((which, page_num, btn_refs, swatch_frame, _entry_holder))

        def _select(hx, btn_refs):
            if which in ("active", "inactive"):
                self._on_tab_color_changed(which, hx, page_num)
            elif which in ("weekend_shade", "weekend_date", "calendar_text", "daily_weekend_box", "daily_weekend_date", "list_weekend_date",
                             "index_no_column", "major_tasks_no_column", "resources_no_column"):
                self._on_calendar_color_changed(which, hx, page_num)
            else:
                self._apply_app_only_swatch(which, hx)
            for b, h in btn_refs:
                if h.upper() == hx.upper():
                    b.configure(border_width=2, border_color="#2F5F86")
                else:
                    b.configure(border_width=1, border_color="#CBD0D8")

        if which == "active":
            _swatch_list = ACTIVE_TAB_SWATCHES
        elif which == "inactive":
            _swatch_list = INACTIVE_TAB_SWATCHES
        elif which in ("weekend_date", "calendar_text", "daily_weekend_date", "list_weekend_date"):
            _swatch_list = WEEKEND_DATE_SWATCHES
        elif which == "daily_weekend_box":
            _swatch_list = WEEKEND_BOX_SWATCHES
        elif which == "weekend_shade":
            _swatch_list = CALENDAR_SHADE_SWATCHES
        elif which in ("index_no_column", "major_tasks_no_column"):
            _swatch_list = COLUMN_SHADE_SWATCHES
        elif which == "resources_no_column":
            _swatch_list = COLUMN_SHADE_SWATCHES
        elif which == "monthly_index_fill":
            _swatch_list = CALENDAR_SHADE_SWATCHES
        elif which == "monthly_index_weekend_day":
            _swatch_list = WEEKEND_DATE_SWATCHES
        elif which == "project_mt":
            _swatch_list = COLUMN_SHADE_SWATCHES
        elif which == "tracking_weekend_day":
            _swatch_list = WEEKEND_DATE_SWATCHES
        else:
            _swatch_list = GRAY_SWATCHES
        for lab, hx in _swatch_list:
            hx_key = (hx or "#FFFFFF").upper()
            cur_key = (current or "#FFFFFF").upper()
            # Treat empty as white for selection highlight
            if not cur_key:
                cur_key = "#FFFFFF"
            border = 2 if hx_key == cur_key else 1
            bcolor = "#2F5F86" if hx_key == cur_key else "#CBD0D8"
            disp = hx if hx else "#FFFFFF"
            btn = ctk.CTkButton(
                swatch_frame, text="", width=22, height=22, corner_radius=4,
                fg_color=disp, hover_color=disp,
                border_width=border, border_color=bcolor,
                command=lambda h=hx: _select(h if h else "#FFFFFF", btn_refs)
            )
            btn.pack(side="left", padx=2, pady=2)
            btn_refs.append((btn, hx if hx else "#FFFFFF"))

        # Color picker button
        def _picked(hx):
            for b, h in btn_refs:
                b.configure(border_width=1, border_color="#CBD0D8")
            if hasattr(entry, "delete"):
                try:
                    entry.delete(0, "end")
                    entry.insert(0, hx.upper())
                except Exception:
                    pass

        ctk.CTkButton(
            swatch_frame, text="Pick…", width=48, height=22, corner_radius=4,
            fg_color="#3A3A3A", hover_color="#505050", text_color="#FFFFFF",
            font=(UI_FONT_FAMILY, 11),
            command=lambda: self._open_gray_color_picker(which, page_num, on_picked=_picked)
        ).pack(side="left", padx=(6, 2), pady=2)

        # Custom expand
        custom_wrap = ctk.CTkFrame(parent, fg_color="transparent")
        custom_wrap.pack(fill="x", padx=20, pady=(4, 0))
        expanded = {"on": False}
        hex_row = ctk.CTkFrame(custom_wrap, fg_color="transparent")

        def _toggle():
            expanded["on"] = not expanded["on"]
            if expanded["on"]:
                toggle_btn.configure(text="▾ Custom hex")
                hex_row.pack(fill="x", pady=(4, 0))
            else:
                toggle_btn.configure(text="▸ Custom hex")
                hex_row.pack_forget()

        toggle_btn = ctk.CTkButton(
            custom_wrap, text="▸ Custom hex", anchor="w",
            fg_color="transparent", text_color="#1A2B3C", hover_color="#F1F3F7",
            font=(UI_FONT_FAMILY, 11), height=24, command=_toggle
        )
        toggle_btn.pack(anchor="w")

        entry = ctk.CTkEntry(hex_row, width=100, height=28, placeholder_text="#A6AEB7")
        entry.pack(side="left", padx=(0, 8))
        entry.insert(0, current)
        _entry_holder["entry"] = entry

        def _apply_custom():
            val = entry.get().strip()
            if not val:
                return
            if not val.startswith("#"):
                val = "#" + val
            if len(val) not in (4, 7):
                return
            val = _to_gray_hex(val, snap=(which not in ("active", "inactive")))  # grayscale only
            try:
                entry.delete(0, "end")
                entry.insert(0, val)
            except Exception:
                pass
            if which in ("active", "inactive"):
                self._on_tab_color_changed(which, val, page_num)
            elif which in ("weekend_shade", "weekend_date", "calendar_text", "daily_weekend_box", "daily_weekend_date", "list_weekend_date",
                           "index_no_column", "major_tasks_no_column", "resources_no_column"):
                self._on_calendar_color_changed(which, val, page_num)
            else:
                self._apply_app_only_swatch(which, val)
            for b, h in btn_refs:
                b.configure(border_width=1, border_color="#CBD0D8")

        ctk.CTkButton(
            hex_row, text="Apply", width=60, height=28,
            fg_color="#2F5F86", hover_color="#254D6E",
            command=_apply_custom
        ).pack(side="left")


    def _calendar_year_menu_items(self):
        """Year dropdown: civil 2026–2028; academic 2026/27, 2027/28, 2028/29."""
        academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
        if academic:
            return [
                {"value": "2026", "label": "2026/27"},
                {"value": "2027", "label": "2027/28"},
                {"value": "2028", "label": "2028/29"},
            ]
        return ["2026", "2027", "2028"]

    def _year_menu_display_value(self, year=None):
        """Closed-field value for the year menu (matches items' value keys)."""
        y = int(year if year is not None else getattr(self, "selected_year", 2026) or 2026)
        academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
        if y < 2026:
            y = 2026
        if y > 2028:
            y = 2028
        return str(y)

    def _rebuild_year_menu_items(self):
        """Refresh Calendar Year dropdown labels after academic toggle."""
        items = self._calendar_year_menu_items()
        y = int(getattr(self, "selected_year", 2026) or 2026)
        academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
        if y < 2026:
            y = 2026
        if y > 2028:
            y = 2028
            self.selected_year = 2028
        for menu_attr in ("_prefs_year_select", "_wizard_year_menu"):
            m = getattr(self, menu_attr, None)
            if m is None:
                continue
            try:
                if not m.winfo_exists():
                    continue
                m.configure(values=items)
                m.set(self._year_menu_display_value(y))
            except Exception:
                pass
        # Keep prefs menu map in sync
        try:
            menus = getattr(self, "_prefs_menus", {}) or {}
            if "_prefs_year_select" in dir(self) and self._prefs_year_select is not None:
                menus["Calendar Year"] = self._prefs_year_select
        except Exception:
            pass

    def _on_academic_year_toggled(self):
        global PLANNER_ACADEMIC_YEAR, PLANNER_COVER_YEAR_RANGE
        PLANNER_ACADEMIC_YEAR = bool(self.academic_year_var.get())
        # Academic mode offers 2026/27 – 2028/29 (same base years as civil)
        y = int(getattr(self, "selected_year", 2026) or 2026)
        if y < 2026:
            self.selected_year = 2027
        elif y > 2028:
            self.selected_year = 2028
        # Year-range cover option is civil-only
        PLANNER_COVER_YEAR_RANGE = (
            bool(getattr(self, "cover_year_range_var", None) and self.cover_year_range_var.get())
            and not PLANNER_ACADEMIC_YEAR
        )
        self._rebuild_year_menu_items()
        self._refresh_academic_year_hint()
        try:
            self._update_cover_year_range_visibility()
        except Exception:
            pass
        try:
            self._save_app_prefs()
        except Exception:
            pass
        try:
            self.refresh_all_previews()
        except Exception:
            pass

    def build_prefs_view(self):
        self.view_container.grid_columnconfigure(0, weight=1)
        self.view_container.grid_columnconfigure(1, weight=0)
        self.view_container.grid_rowconfigure(0, weight=1)
        # Scrollable so Reset Planner (and all settings) stay reachable on short windows
        scroll = ctk.CTkScrollableFrame(self.view_container, fg_color="transparent")
        scroll.grid(row=0, column=0, sticky="nsew")
        c0 = ctk.CTkFrame(scroll, fg_color="transparent")
        c0.pack(fill="x", padx=(0, 10), pady=(0, 20))
        c_doc = ctk.CTkFrame(c0, fg_color="#FFFFFF", corner_radius=4, border_width=1, border_color="#DDE1E7")
        c_doc.pack(fill="x")
        ctk.CTkLabel(c_doc, text="Planner Settings", font=(UI_FONT_FAMILY, 16, "bold"),
                     text_color="#254D6E").pack(anchor="w", padx=20, pady=(12, 4))
        ctk.CTkLabel(c_doc, text="General settings that apply to this notebook as a whole.", font=(UI_FONT_FAMILY, 12),
                     text_color="gray").pack(anchor="w", padx=20, pady=(0, 0))

        def setting(label, values, current, command):
            ctk.CTkLabel(c_doc, text=label, font=(UI_FONT_FAMILY, 10), text_color="gray").pack(anchor="w", padx=20)
            menu = ModernSelect(c_doc, items=list(values), command=command)
            menu.pack(fill="x", padx=20, pady=(0, 15))
            menu.set(current)
            if not hasattr(self, "_prefs_menus"):
                self._prefs_menus = {}
            self._prefs_menus[label] = menu
            if label == "Time Format":
                self.prefs_time_format_menu = menu

        _week_items = [
            {"value": "Monday Start", "label": "Monday Start"},
            {"value": "Sunday Start", "label": "Sunday Start"},
        ]
        _hand_items = [
            {"value": "Right Handed", "label": "Right Handed",
             "subtitle": "Side tabs will be on the left side."},
            {"value": "Left Handed", "label": "Left Handed",
             "subtitle": "Side tabs will be on the right side."},
        ]

        # Prefs menus only change the closed-field display until APPLY is pressed.
        ctk.CTkLabel(c_doc, text="Calendar Year", font=(UI_FONT_FAMILY, 10), text_color="gray").pack(anchor="w", padx=20)
        _year_now = int(getattr(self, "selected_year", 2026) or 2026)
        # Academic mode offers 2026/27 – 2028/29
        if bool(self.academic_year_var.get()) and _year_now > 2028:
            _year_now = 2028
            self.selected_year = 2028
        self._prefs_year_select = ModernSelect(
            c_doc,
            items=self._calendar_year_menu_items(),
            command=None,
        )
        # Match original spacing under Calendar Year (no reserved gap for hint)
        self._prefs_year_select.pack(fill="x", padx=20, pady=(0, 15))
        self._prefs_year_select.set(self._year_menu_display_value(_year_now))
        if not hasattr(self, "_prefs_menus"):
            self._prefs_menus = {}
        self._prefs_menus["Calendar Year"] = self._prefs_year_select

        # Hint only appears when Academic year is ON — not packed while off, so
        # it does not create extra space between Calendar Year and Week Start.
        self._academic_year_hint = ctk.CTkLabel(
            c_doc,
            text="",
            font=(UI_FONT_FAMILY, 11),
            text_color="#6B7280",
            justify="left",
        )
        self._refresh_academic_year_hint()

        ctk.CTkLabel(c_doc, text="Week Start", font=(UI_FONT_FAMILY, 10), text_color="gray").pack(anchor="w", padx=20)
        self._prefs_week_select = ModernSelect(c_doc, items=_week_items, command=None)
        self._prefs_week_select.pack(fill="x", padx=20, pady=(0, 15))
        self._prefs_week_select.set(self.week_start)
        if not hasattr(self, "_prefs_menus"):
            self._prefs_menus = {}
        self._prefs_menus["Week Start"] = self._prefs_week_select

        ctk.CTkLabel(c_doc, text="Handedness", font=(UI_FONT_FAMILY, 10), text_color="gray").pack(anchor="w", padx=20)
        self._prefs_hand_select = ModernSelect(c_doc, items=_hand_items, command=None)
        self._prefs_hand_select.pack(fill="x", padx=20, pady=(0, 15))
        self._prefs_hand_select.set(self.handedness)
        self._prefs_menus["Handedness"] = self._prefs_hand_select

        setting("Language", LANGUAGE_OPTIONS, self.language, None)
        ctk.CTkButton(c_doc, text="APPLY", fg_color="#2F5F86", hover_color="#254D6E", font=ui_font(weight="bold"),
                      command=self._apply_prefs_from_menus).pack(padx=22, pady=(6, 18), fill="x")

        # Academic year formatting removed from Smart Notebook settings

        # Reset entire planner to defaults
        ctk.CTkLabel(
            c_doc,
            text="Reset Planner",
            font=(UI_FONT_FAMILY, 16, "bold"),
            text_color="#254D6E"
        ).pack(anchor="w", padx=20, pady=(10, 4))
        ctk.CTkLabel(
            c_doc,
            text="Restores all settings to their defaults: colors, language, time format,\n"
                 "layouts, handedness, optional sections, and template options.",
            font=(UI_FONT_FAMILY, 12),
            text_color="gray",
            justify="left"
        ).pack(anchor="w", padx=20, pady=(0, 10))
        ctk.CTkButton(
            c_doc,
            text="RESET PLANNER",
            fg_color="#C0392B",
            hover_color="#A93226",
            font=ui_font(weight="bold"),
            command=self._confirm_reset_planner
        ).pack(padx=20, pady=(0, 25), fill="x")

    def _confirm_reset_planner(self):
        """Show a confirmation overlay before wiping settings."""
        if hasattr(self, "_reset_overlay") and self._reset_overlay.winfo_exists():
            return
        self._reset_overlay = ctk.CTkFrame(self, fg_color="#2F5F86")
        self._reset_overlay.place(relx=0, rely=0, relwidth=1, relheight=1)
        box = ctk.CTkFrame(self._reset_overlay, fg_color="white", corner_radius=4, width=420, height=200)
        box.place(relx=0.5, rely=0.5, anchor="center")
        box.pack_propagate(False)
        ctk.CTkLabel(box, text="Reset this planner?", font=(UI_FONT_FAMILY, 18, "bold"),
                     text_color="#254D6E").pack(pady=(28, 8))
        ctk.CTkLabel(
            box,
            text="This will restore every setting to its default.\nThis cannot be undone.",
            font=(UI_FONT_FAMILY, 12), text_color="#4B5563", justify="center"
        ).pack(pady=(0, 16))
        row = ctk.CTkFrame(box, fg_color="transparent")
        row.pack()
        ctk.CTkButton(row, text="Cancel", width=100, fg_color="transparent", text_color="#4B5563",
                      hover_color="#EEF0F4", command=self._reset_overlay.destroy).pack(side="left", padx=8)
        ctk.CTkButton(row, text="Reset", width=100, fg_color="#C0392B", hover_color="#A93226",
                      font=ui_font(weight="bold"), command=self._do_reset_planner).pack(side="left", padx=8)

    def _do_reset_planner(self):
        """Reset all planner settings to factory defaults and rebuild the UI.

        Covers every surface the user can change: planner settings, covers &
        colors, per-page weekend/calendar colors, and every section's layout
        options. The reset is written to gdverse_app_config.json so a later
        restart does not revive the pre-reset values.
        """
        global PLANNER_WEEK_START, PLANNER_LANGUAGE, PLANNER_TIME_FORMAT, PLANNER_HANDEDNESS
        global PLANNER_ACTIVE_TAB_COLOR, PLANNER_INACTIVE_TAB_COLOR
        global PLANNER_SHOW_INACTIVE_ICON_BAR, PLANNER_SHOW_INACTIVE_DAY_BOXES, PLANNER_COVER_BG_COLOR
        global PLANNER_ALLOW_MORE_SECTIONS, PLANNER_ADHD_AS_DAILY, PLANNER_ACADEMIC_YEAR
        global PLANNER_SHADE_WEEKENDS, PLANNER_WEEKEND_SHADE_COLOR, PLANNER_WEEKEND_DATE_COLOR
        global PLANNER_DAILY_WEEKEND_BOX_COLOR, PLANNER_DAILY_WEEKEND_DATE_COLOR, PLANNER_LIST_WEEKEND_DATE_COLOR
        global PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE, PLANNER_MONTHLY_INDEX_DATE_FILL, PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR

        if hasattr(self, "_reset_overlay") and self._reset_overlay.winfo_exists():
            self._reset_overlay.destroy()

        # --- Core prefs (Planner settings) ---
        self.selected_year = 2027
        self.week_start = "Monday Start"
        self.handedness = "Right Handed"
        self.language = "English (US)"
        self.time_format = "24 Hour"
        PLANNER_WEEK_START = self.week_start
        PLANNER_LANGUAGE = self.language  # PDF/document language only; desktop GUI remains English.
        PLANNER_TIME_FORMAT = self.time_format
        PLANNER_HANDEDNESS = self.handedness

        # --- Covers & names ---
        self.doc_title_str = "Smart Notebook"
        self.file_name_str = "Smart Notebook"
        self.cover_styles = default_cover_paths()
        self.selected_cover_idx = 0
        self.custom_cover_path = self.cover_styles[0]
        self.show_cover_title_var.set(True)
        self.show_cover_date_var.set(True)
        if hasattr(self, "cover_year_range_var"):
            self.cover_year_range_var.set(False)
        global PLANNER_COVER_YEAR_RANGE
        PLANNER_COVER_YEAR_RANGE = False
        if hasattr(self, "remove_cover_var"):
            self.remove_cover_var.set(False)
        self.cover_layout_var.set("Full Banners")
        self.cover_year_side_var.set("Left")
        self.cover_bg_color_var.set("#FFFFFF")
        self.cover_text_color_var.set("#000000")
        if hasattr(self, "translate_cover_var"):
            self.translate_cover_var.set(False)
        self.allow_more_sections_var.set(False)
        PLANNER_ALLOW_MORE_SECTIONS = False
        if hasattr(self, "adhd_as_daily_var"):
            self.adhd_as_daily_var.set(False)
        PLANNER_ADHD_AS_DAILY = False
        if hasattr(self, "academic_year_var"):
            self.academic_year_var.set(False)
        PLANNER_ACADEMIC_YEAR = False
        PLANNER_COVER_BG_COLOR = "#FFFFFF"

        # --- Tab / chrome colors (Cover & colors + every section's color card) ---
        self.active_tab_color_var.set("#A6AEB7")
        self.inactive_tab_color_var.set("#EAEAEA")
        self.show_inactive_icon_bar_var.set(False)
        self.show_inactive_day_boxes_var.set(False)
        PLANNER_ACTIVE_TAB_COLOR = "#A6AEB7"
        PLANNER_INACTIVE_TAB_COLOR = "#EAEAEA"
        PLANNER_SHOW_INACTIVE_ICON_BAR = False
        PLANNER_SHOW_INACTIVE_DAY_BOXES = False

        # --- Global weekend / calendar colors ---
        if hasattr(self, "shade_weekends_var"):
            self.shade_weekends_var.set(True)
        PLANNER_SHADE_WEEKENDS = True
        if hasattr(self, "weekend_shade_color_var"):
            self.weekend_shade_color_var.set("#F0F0F0")
        PLANNER_WEEKEND_SHADE_COLOR = "#F0F0F0"
        if hasattr(self, "weekend_date_color_var"):
            self.weekend_date_color_var.set("#333333")
        PLANNER_WEEKEND_DATE_COLOR = "#333333"
        if hasattr(self, "daily_weekend_box_color_var"):
            self.daily_weekend_box_color_var.set("#F5F5F5")
        PLANNER_DAILY_WEEKEND_BOX_COLOR = "#F5F5F5"
        if hasattr(self, "daily_weekend_date_color_var"):
            self.daily_weekend_date_color_var.set("#333333")
        PLANNER_DAILY_WEEKEND_DATE_COLOR = "#333333"
        if hasattr(self, "daily_weekend_date_black_on_active_var"):
            self.daily_weekend_date_black_on_active_var.set(True)
        PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE = True
        if hasattr(self, "list_weekend_date_color_var"):
            self.list_weekend_date_color_var.set("#333333")
        self.monthly_index_date_fill_var.set("#EEEEEE")
        if hasattr(self, "monthly_index_weekend_day_color_var"):
            self.monthly_index_weekend_day_color_var.set("#333333")
        PLANNER_MONTHLY_INDEX_DATE_FILL = "#EEEEEE"
        PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR = "#333333"
        PLANNER_LIST_WEEKEND_DATE_COLOR = "#333333"
        if 21 in getattr(self, "page_list_weekend_date_color", {}):
            self.page_list_weekend_date_color[21].set("#000000")

        # --- Per-page calendar (4/5/6) weekend overrides ---
        for pn in (4, 5, 6):
            if pn in getattr(self, "page_shade_weekends", {}):
                self.page_shade_weekends[pn].set(True)
            if pn in getattr(self, "page_weekend_shade_color", {}):
                self.page_weekend_shade_color[pn].set("#F0F0F0")
            if pn in getattr(self, "page_weekend_date_color", {}):
                self.page_weekend_date_color[pn].set("#333333")

        # --- Per-page list weekend date colors ---
        for pn in (14, 15, 16, 19, 20, 21, 22, 25):
            if pn in getattr(self, "page_list_weekend_date_color", {}):
                # Monthly Index (21): black weekend dates by default
                self.page_list_weekend_date_color[pn].set("#000000" if pn == 21 else "#333333")

        # Drop Apply/Undo snapshots so Undo cannot revive pre-reset colors
        self._calendar_color_apply_snapshot = None
        self._list_weekend_color_apply_snapshot = None
        self._daily_weekend_color_apply_snapshot = None
        self._daily_weekend_date_committed = "#333333"

        # Optional sections → notebook defaults
        _default_on = {"notes", "tasks", "ideas", "other"}
        for pg, var in self.optional_vars.items():
            sid = SECTION_PAGE_IDS.get(pg, {}).get("id")
            var.set(sid in _default_on)

        # --- Per-section layout defaults ---
        try:
            for _sec_pg, _sec in SECTION_PAGE_IDS.items():
                _sid = _sec["id"]
                _defs = SECTION_DEFAULTS.get(_sid, {})
                _layouts = SECTION_LAYOUTS.get(_sid, ["Free Notes"])
                _def_layout = _defs.get("layout", _layouts[0] if _layouts else "Free Notes")
                for _sub in (1, 2, 3, 4, 5):
                    cfg = self.section_page_cfg.get(_sec_pg, {}).get(_sub)
                    if not cfg:
                        continue
                    cfg["layout"].set(_def_layout)
                    if "free_notes_style" in cfg:
                        cfg["free_notes_style"].set(_defs.get("free_notes_style", "Lines"))
                    if "free_notes_indent" in cfg:
                        cfg["free_notes_indent"].set(_defs.get("free_notes_indent", "None"))
                    if "first_label" in cfg:
                        cfg["first_label"].set(_defs.get("first_label", "TIME"))
                    if "second_label" in cfg:
                        cfg["second_label"].set(_defs.get("second_label", "NOTES"))
                    for k in ("split_top_style", "split_top_indent", "split_bot_style", "split_bot_indent",
                              "split_p1_style", "split_p1_indent", "split_p2_style", "split_p2_indent",
                              "split_p3_style", "split_p3_indent"):
                        if k in cfg and k.replace("split_", "").replace("_style","").replace("_indent","") is not None:
                            if k in _defs:
                                cfg[k].set(_defs[k])
        except Exception:
            pass
        # --- Daily layout defaults (pages 1/2/3) ---
        self.daily_layout_var.set("Free Notes")
        self.daily_focus_var.set("Top 3")
        self.daily_indent_var.set("Checkboxes")
        self.daily_start_var.set("6")
        self.daily_time_fmt_var.set("24 Hour")
        self.daily_time_diff_var.set("60 mins")
        self.daily_toggles["Priorities"].set(True)
        self.daily_toggles["Reminders"].set(True)
        self.daily_toggles["Diet Plan"].set(False)
        self.daily_toggles["Time Block Grid"].set(True)
        self.daily_toggles["Morning Routine"].set(False)
        self.daily_toggles["Evening Routine"].set(False)
        self.daily_toggles["Swap Routines"].set(False)
        self.show_notes_title_var.set(False)
        self.show_energy_var.set(True)
        self.show_weather_var.set(True)
        self.notes_style_var.set("Lines")
        self.free_notes_style_var.set("Lines")
        self.daily_preview_page = 1
        self.daily_page_var.set("1")
        # The "Page 1/2/3" buttons live in the persistent header (not
        # rebuilt on view switches), so their highlighted/selected color
        # has to be explicitly reset too — otherwise they keep showing
        # whichever page was last selected (e.g. "3") even though the
        # daily view itself now correctly renders page 1. Reuse the same
        # logic normal page-tab clicks use so the two can't drift apart.
        if hasattr(self, "_daily_page_btns"):
            for p, b in self._daily_page_btns.items():
                if p == "1":
                    b.configure(fg_color="#2F5F86", text_color="#FFFFFF", hover_color="#254D6E")
                else:
                    b.configure(fg_color="#EEF0F4", text_color="#1A2B3C", hover_color="#E7E9EF")

        self.page2_layout_var.set("Free Notes")
        self.page2_notes_style_var.set("Lines")
        self.page2_indent_var.set("None")
        self.page2_first_label_var.set("TIME")
        self.page2_second_label_var.set("NOTES")
        self.page2_show_notes_title_var.set(False)
        self.daily_page_cfg[2]["show_energy"].set(False)
        self.daily_page_cfg[2]["show_weather"].set(False)
        self.page3_layout_var.set("Free Notes")
        self.page3_notes_style_var.set("Lines")
        self.page3_indent_var.set("None")
        self.page3_first_label_var.set("TIME")
        self.page3_second_label_var.set("NOTES")
        self.page3_show_notes_title_var.set(False)
        self.daily_page_cfg[3]["show_energy"].set(False)
        self.daily_page_cfg[3]["show_weather"].set(False)
        for _pg in (1, 2, 3):
            self.daily_page_cfg[_pg]["layout"].set("Free Notes")
            self.daily_page_cfg[_pg]["show_notes_title"].set(False)
        self.daily_page_cfg[1]["show_energy"].set(True)
        self.daily_page_cfg[1]["show_weather"].set(True)

        for p in (7, 8, 9):
            if p in self.notes_page_style:
                self.notes_page_style[p].set("Lines")
            if p in self.notes_page_indent:
                self.notes_page_indent[p].set("None")
        for p in (10, 11, 12):
            if p in self.tasks_page_indent:
                self.tasks_page_indent[p].set("Checkboxes")

        defaults_prompts = [
            "How did this week feel overall",
            "What progress stood out this week",
            "What drained or distracted me",
            "What will I focus on next week",
        ]
        for i, v in enumerate(self.review_prompts):
            v.set(defaults_prompts[i])
        self.review_ellipsis_var.set(True)
        self.review_question_var.set(False)

        m_defaults = [
            "How did this month shape me",
            "What meaningful progress did I make",
            "What patterns held me back",
            "What intention will guide next month",
        ]
        if hasattr(self, "monthly_review_prompts"):
            for i, v in enumerate(self.monthly_review_prompts):
                v.set(m_defaults[i])
            self.monthly_review_ellipsis_var.set(True)
            self.monthly_review_question_var.set(False)

        d_defaults = [
            "How am I feeling right now",
            "What did I move forward today",
            "What insight am I taking with me",
            "What will I do differently tomorrow",
        ]
        if hasattr(self, "daily_reflection_prompts"):
            for i, v in enumerate(self.daily_reflection_prompts):
                if i < len(d_defaults):
                    v.set(d_defaults[i])
            self.daily_reflection_ellipsis_var.set(True)
            self.daily_reflection_question_var.set(False)
            self.daily_reflection_icons_var.set(False)
        if hasattr(self, "daily_page_cfg"):
            for _pg, cfg in self.daily_page_cfg.items():
                for i, v in enumerate(cfg.get("prompts", [])):
                    if i < len(d_defaults):
                        v.set(d_defaults[i])
                cfg.get("ellipsis", ctk.BooleanVar(value=True)).set(True)
                cfg.get("question", ctk.BooleanVar(value=False)).set(False)
                if "icons" in cfg:
                    cfg["icons"].set(False)

        self.schedule_time_fmt_var.set("24 Hour")
        self.schedule_start_var.set("6")
        self.schedule_time_diff_var.set("60 mins")

        for p in list(self.plan_targets_indent.keys()):
            self.plan_targets_indent[p].set("Margin")
            self.plan_tasks_indent[p].set("Margin")

        self.annual_notes_lines_var.set(False)
        self.annual_indent_var.set("Numbered")
        self.adhd_start_var.set("6")
        self.adhd_time_fmt_var.set("24 Hour")
        self.adhd_time_diff_var.set("60 mins")
        self.adhd_show_small_wins_var.set(True)
        self.adhd_show_rewards_var.set(True)
        self.adhd_small_wins_indent_var.set("None")
        self.adhd_rewards_indent_var.set("None")
        self.adhd_extend_brain_dump_var.set(False)

        # Clear per-page layout undo snapshots so they cannot revive old options
        if hasattr(self, "_layout_snapshots"):
            self._layout_snapshots = {}

        # Persist factory defaults so restart / next launch does not reload
        # the pre-reset colors and settings from gdverse_app_config.json.
        try:
            self._save_app_prefs(wizard_completed=True)
        except Exception:
            pass

        self.update_sidebar_sections()
        self.switch_view("prefs")
        self._sync_prefs_menus_from_state()
        self.after(50, self.refresh_all_previews)
        try:
            self._regray_all_colors()
            self._refresh_swatch_rows()
        except Exception:
            pass

    def _academic_year_hint_text(self):
        y = int(getattr(self, "selected_year", 2026) or 2026)
        return f"Academic year: August {y} – July {y + 1}"

    def _refresh_academic_year_hint(self):
        hint = getattr(self, "_academic_year_hint", None)
        if hint is None:
            return
        try:
            if not hint.winfo_exists():
                return
            academic_on = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            if academic_on:
                hint.configure(text=self._academic_year_hint_text())
                # Pack just under the year select if not already visible
                if not hint.winfo_ismapped():
                    try:
                        year_w = getattr(self, "_prefs_year_select", None)
                        if year_w is not None and year_w.winfo_exists():
                            hint.pack(anchor="w", padx=20, pady=(0, 15), after=year_w)
                        else:
                            hint.pack(anchor="w", padx=20, pady=(0, 15))
                    except Exception:
                        hint.pack(anchor="w", padx=20, pady=(0, 15))
            else:
                # Hide completely — no leftover gap between year and week start
                hint.configure(text="")
                hint.pack_forget()
        except Exception:
            pass

    def apply_calendar_year(self, value, persist=True):
        """Apply calendar year from Planner settings (or wizard)."""
        try:
            year = int(str(value).strip()[:4])
        except Exception:
            return
        if year < 2000 or year > 2100:
            return
        academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
        if year < 2026:
            year = 2026
        if academic:
            # Academic offers 2026/27, 2027/28, 2028/29
            if year > 2028:
                year = 2028
        else:
            # Civil offers 2026, 2027, 2028
            if year > 2028:
                year = 2028
        self.selected_year = year
        # Keep any visible year menu in sync (label may be 2026/27)
        try:
            menus = getattr(self, "_prefs_menus", {}) or {}
            m = menus.get("Calendar Year")
            if m is not None and m.winfo_exists():
                m.set(self._year_menu_display_value(year))
        except Exception:
            pass
        self._refresh_academic_year_hint()
        if persist and not getattr(self, "_suppress_pref_save", False):
            try:
                self._save_app_prefs()
            except Exception:
                pass
        # Prefs page has no live preview; still attempt refresh so other views update if present
        try:
            self.refresh_all_previews()
        except Exception:
            pass

    def apply_week_start(self, value, persist=True):
        global PLANNER_WEEK_START
        self.week_start = value
        PLANNER_WEEK_START = value
        if persist and not getattr(self, "_suppress_pref_save", False):
            self._save_app_prefs()

    def apply_handedness(self, value, persist=True):
        global PLANNER_HANDEDNESS
        self.handedness = value
        PLANNER_HANDEDNESS = value
        if persist and not getattr(self, "_suppress_pref_save", False):
            self._save_app_prefs()

    def apply_language(self, value, persist=True):
        # Document/PDF language only. The desktop application UI remains English.
        global PLANNER_LANGUAGE
        self.language = value
        PLANNER_LANGUAGE = value
        # Show/hide Translate cover control when Cover & colors is open
        if hasattr(self, "_translate_cover_frame") and self._translate_cover_frame.winfo_exists():
            if value not in ("English (US)", "English (UK)"):
                self._translate_cover_frame.pack(anchor="w", padx=20, pady=(8, 4))
            else:
                self.translate_cover_var.set(False)
                self._translate_cover_frame.pack_forget()
                if hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists():
                    try:
                        self.doc_name_entry.configure(state="normal")
                    except Exception:
                        pass
                self.refresh_cover_preview()
        if persist and not getattr(self, "_suppress_pref_save", False):
            self._save_app_prefs()

    def apply_time_format(self, value, persist=True):
        global PLANNER_TIME_FORMAT
        self.time_format = value

        # Force Daily + Weekly Schedule to match if a strict global rule is selected
        if value in ["12 Hour", "24 Hour"]:
            PLANNER_TIME_FORMAT = value
            if hasattr(self, 'daily_time_fmt_var'):
                self.daily_time_fmt_var.set(value)
            if hasattr(self, 'schedule_time_fmt_var'):
                self.schedule_time_fmt_var.set(value)
            if hasattr(self, 'adhd_time_fmt_var'):
                self.adhd_time_fmt_var.set(value)
        if persist and not getattr(self, "_suppress_pref_save", False):
            self._save_app_prefs()

    def _load_app_prefs(self):
        """Load first-run / global planner preferences. Returns dict or {}."""
        path = app_config_path()
        try:
            if os.path.exists(path):
                with open(path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    return data
        except Exception as e:
            print("App prefs load error:", e)
        return {}

    def _save_app_prefs(self, wizard_completed=None):
        """Persist global planner preferences (not the full project)."""
        try:
            existing = self._load_app_prefs()
            done = existing.get("wizard_completed", False)
            if wizard_completed is not None:
                done = bool(wizard_completed)
            data = {
                "version": 2,
                "wizard_completed": done,
                "selected_year": int(getattr(self, "selected_year", 2026)),
                "week_start": getattr(self, "week_start", "Monday Start"),
                "handedness": getattr(self, "handedness", "Right Handed"),
                "language": getattr(self, "language", "English (US)"),
                "time_format": getattr(self, "time_format", "24 Hour"),
                "doc_title_str": getattr(self, "doc_title_str", "DailyPlanner"),
                "file_name_str": getattr(self, "file_name_str", "Smart Notebook"),
                # --- Planner settings ---
                "allow_more_sections": bool(self.allow_more_sections_var.get()) if hasattr(self, "allow_more_sections_var") else False,
                "adhd_as_daily": bool(self.adhd_as_daily_var.get()) if hasattr(self, "adhd_as_daily_var") else False,
                "active_tab_color": self.active_tab_color_var.get() if hasattr(self, "active_tab_color_var") else "#A6AEB7",
                "inactive_tab_color": self.inactive_tab_color_var.get() if hasattr(self, "inactive_tab_color_var") else "#EAEAEA",
                "show_inactive_icon_bar": bool(self.show_inactive_icon_bar_var.get()) if hasattr(self, "show_inactive_icon_bar_var") else False,
                "show_inactive_day_boxes": bool(self.show_inactive_day_boxes_var.get()) if hasattr(self, "show_inactive_day_boxes_var") else False,
                "academic_year": bool(self.academic_year_var.get()) if hasattr(self, "academic_year_var") else False,
                "shade_weekends": bool(self.shade_weekends_var.get()) if hasattr(self, "shade_weekends_var") else True,
                "weekend_shade_color": self.weekend_shade_color_var.get() if hasattr(self, "weekend_shade_color_var") else "#F0F0F0",
                "weekend_date_color": self.weekend_date_color_var.get() if hasattr(self, "weekend_date_color_var") else "#333333",
                "daily_weekend_box_color": self.daily_weekend_box_color_var.get() if hasattr(self, "daily_weekend_box_color_var") else "#F5F5F5",
                "daily_weekend_date_color": self.daily_weekend_date_color_var.get() if hasattr(self, "daily_weekend_date_color_var") else "#333333",
                "daily_weekend_date_black_on_active": bool(self.daily_weekend_date_black_on_active_var.get()) if hasattr(self, "daily_weekend_date_black_on_active_var") else True,
                "list_weekend_date_color": self.list_weekend_date_color_var.get() if hasattr(self, "list_weekend_date_color_var") else "#333333",
                # --- Covers & colors ---
                "cover_bg_color": self.cover_bg_color_var.get() if hasattr(self, "cover_bg_color_var") else "#FFFFFF",
                "cover_text_color": self.cover_text_color_var.get() if hasattr(self, "cover_text_color_var") else "#000000",
                "show_cover_title": bool(self.show_cover_title_var.get()) if hasattr(self, "show_cover_title_var") else True,
                "show_cover_date": bool(self.show_cover_date_var.get()) if hasattr(self, "show_cover_date_var") else True,
                "cover_year_range": bool(self.cover_year_range_var.get()) if hasattr(self, "cover_year_range_var") else False,
                "remove_cover": bool(self.remove_cover_var.get()) if hasattr(self, "remove_cover_var") else False,
                "cover_layout": self.cover_layout_var.get() if hasattr(self, "cover_layout_var") else "Full Banners",
                "cover_year_side": self.cover_year_side_var.get() if hasattr(self, "cover_year_side_var") else "Left",
                "translate_cover": bool(self.translate_cover_var.get()) if hasattr(self, "translate_cover_var") else False,
                "custom_cover_path": getattr(self, "custom_cover_path", None),
                "selected_cover_idx": getattr(self, "selected_cover_idx", 0),
                "cover_styles": list(getattr(self, "cover_styles", [None] * 12)),
                # Selected notebook sections (persists across app restarts)
                "optional_sections": {
                    str(p): bool(var.get())
                    for p, var in (getattr(self, "optional_vars", {}) or {}).items()
                },
            }
            with open(app_config_path(), "w", encoding="utf-8") as f:
                json.dump(data, f, indent=2)
        except Exception as e:
            print("App prefs save error:", e)

    def _apply_app_prefs(self, data):
        """Apply global prefs into the live session (does not touch project layout)."""
        global PLANNER_WEEK_START, PLANNER_HANDEDNESS, PLANNER_LANGUAGE, PLANNER_TIME_FORMAT
        global PLANNER_ACADEMIC_YEAR, PLANNER_ADHD_AS_DAILY
        if not isinstance(data, dict):
            return
        if data.get("selected_year"):
            try:
                y = int(data["selected_year"])
                if y < 2026:
                    y = 2026
                if y > 2028:
                    y = 2028
                self.selected_year = y
            except Exception:
                pass
        if data.get("week_start"):
            # Avoid recursive save loops while bulk-applying
            self.week_start = data["week_start"]
            PLANNER_WEEK_START = self.week_start
        if data.get("handedness"):
            self.handedness = data["handedness"]
            PLANNER_HANDEDNESS = self.handedness
        if data.get("language"):
            self.language = data["language"]
            PLANNER_LANGUAGE = self.language
        if data.get("time_format"):
            self.time_format = data["time_format"]
            if self.time_format in ("12 Hour", "24 Hour"):
                PLANNER_TIME_FORMAT = self.time_format
                if hasattr(self, "daily_time_fmt_var"):
                    self.daily_time_fmt_var.set(self.time_format)
                if hasattr(self, "schedule_time_fmt_var"):
                    self.schedule_time_fmt_var.set(self.time_format)
                if hasattr(self, "adhd_time_fmt_var"):
                    self.adhd_time_fmt_var.set(self.time_format)
        # Colors / planner settings from global prefs
        def _set_bool(var_name, key, default=False):
            if hasattr(self, var_name) and key in data:
                getattr(self, var_name).set(bool(data.get(key, default)))
        def _set_str(var_name, key, default=""):
            if hasattr(self, var_name) and data.get(key):
                getattr(self, var_name).set(data[key])

        _set_bool("allow_more_sections_var", "allow_more_sections")
        if "allow_more_sections" in data:
            global PLANNER_ALLOW_MORE_SECTIONS
            PLANNER_ALLOW_MORE_SECTIONS = bool(data.get("allow_more_sections", False))
        _set_bool("adhd_as_daily_var", "adhd_as_daily")
        _set_bool("academic_year_var", "academic_year")
        if hasattr(self, "academic_year_var"):
            PLANNER_ACADEMIC_YEAR = bool(self.academic_year_var.get())
            if int(getattr(self, "selected_year", 2026) or 2026) > 2028:
                self.selected_year = 2028
        if hasattr(self, "adhd_as_daily_var"):
            PLANNER_ADHD_AS_DAILY = False
            if PLANNER_ADHD_AS_DAILY and 23 in getattr(self, "optional_vars", {}):
                self.optional_vars[23].set(False)
        _set_str("active_tab_color_var", "active_tab_color")
        _set_str("inactive_tab_color_var", "inactive_tab_color")
        _set_bool("show_inactive_icon_bar_var", "show_inactive_icon_bar")
        _set_bool("show_inactive_day_boxes_var", "show_inactive_day_boxes")
        _set_bool("shade_weekends_var", "shade_weekends", True)
        _set_str("weekend_shade_color_var", "weekend_shade_color")
        _set_str("weekend_date_color_var", "weekend_date_color")
        _set_str("daily_weekend_box_color_var", "daily_weekend_box_color")
        _set_str("daily_weekend_date_color_var", "daily_weekend_date_color")
        _set_bool("daily_weekend_date_black_on_active_var", "daily_weekend_date_black_on_active")
        _set_str("list_weekend_date_color_var", "list_weekend_date_color")
        _set_str("cover_bg_color_var", "cover_bg_color")
        _set_str("cover_text_color_var", "cover_text_color")
        _set_bool("show_cover_title_var", "show_cover_title", True)
        _set_bool("show_cover_date_var", "show_cover_date", True)
        _set_bool("cover_year_range_var", "cover_year_range", False)
        _set_bool("remove_cover_var", "remove_cover", False)
        if data.get("cover_layout") in ("Full Banners", "Boxed Labels") and hasattr(self, "cover_layout_var"):
            self.cover_layout_var.set(data["cover_layout"])
        if data.get("cover_year_side") in ("Left", "Right") and hasattr(self, "cover_year_side_var"):
            self.cover_year_side_var.set(data["cover_year_side"])
        _set_bool("translate_cover_var", "translate_cover", False)
        try:
            global PLANNER_COVER_YEAR_RANGE
            PLANNER_COVER_YEAR_RANGE = (
                bool(getattr(self, "cover_year_range_var", None) and self.cover_year_range_var.get())
                and not bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            )
        except Exception:
            pass
        if data.get("doc_title_str"):
            self.doc_title_str = data["doc_title_str"]
        if data.get("file_name_str"):
            self.file_name_str = data["file_name_str"]
        if "custom_cover_path" in data:
            self.custom_cover_path = _resolve_cover_path(data.get("custom_cover_path"))
        if "selected_cover_idx" in data:
            try:
                self.selected_cover_idx = int(data.get("selected_cover_idx") or 0)
            except Exception:
                pass
        if isinstance(data.get("cover_styles"), list):
            styles = list(data["cover_styles"])
            while len(styles) < 12:
                styles.append(None)
            self.cover_styles = [_resolve_cover_path(p) for p in styles[:12]]
        if hasattr(self, "active_tab_color_var"):
            global PLANNER_ACTIVE_TAB_COLOR, PLANNER_INACTIVE_TAB_COLOR
            PLANNER_ACTIVE_TAB_COLOR = self.active_tab_color_var.get()
            PLANNER_INACTIVE_TAB_COLOR = self.inactive_tab_color_var.get()
        # Sync globals used at draw time for weekend colors
        global PLANNER_DAILY_WEEKEND_BOX_COLOR, PLANNER_DAILY_WEEKEND_DATE_COLOR, PLANNER_LIST_WEEKEND_DATE_COLOR
        global PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE
        if hasattr(self, "daily_weekend_box_color_var"):
            PLANNER_DAILY_WEEKEND_BOX_COLOR = self.daily_weekend_box_color_var.get()
        if hasattr(self, "daily_weekend_date_color_var"):
            PLANNER_DAILY_WEEKEND_DATE_COLOR = self.daily_weekend_date_color_var.get()
        if hasattr(self, "daily_weekend_date_black_on_active_var"):
            PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE = bool(
                self.daily_weekend_date_black_on_active_var.get()
            )
        if hasattr(self, "list_weekend_date_color_var"):
            PLANNER_LIST_WEEKEND_DATE_COLOR = self.list_weekend_date_color_var.get()

        # Restore enabled optional sections from config
        opt = data.get("optional_sections")
        if isinstance(opt, dict) and getattr(self, "optional_vars", None):
            for pk, on in opt.items():
                try:
                    p = int(pk)
                except Exception:
                    continue
                if p in self.optional_vars:
                    try:
                        self.optional_vars[p].set(bool(on))
                    except Exception:
                        pass
            try:
                self.update_sidebar_sections()
            except Exception:
                pass
        try:
            self._regray_all_colors()
            self._refresh_swatch_rows()
        except Exception:
            pass

    def _on_adhd_section_toggle(self, page_num=24):
        # If both optional sections are on, force Extend Brain Dump off
        if self.adhd_show_small_wins_var.get() and self.adhd_show_rewards_var.get():
            self.adhd_extend_brain_dump_var.set(False)
        self.render_live_page_preview(page_num)

    def _on_adhd_extend_brain(self, page_num=24):
        # Only allow when at least one of Small Wins / My Rewards is off
        if self.adhd_extend_brain_dump_var.get():
            if self.adhd_show_small_wins_var.get() and self.adhd_show_rewards_var.get():
                self.adhd_extend_brain_dump_var.set(False)
        self.render_live_page_preview(page_num)

    def _on_adhd_time_fmt_changed(self, val, page_num=24):

        self.time_format = "Custom (Page Specific)"
        if hasattr(self, 'prefs_time_format_menu') and self.prefs_time_format_menu.winfo_exists():
            self.prefs_time_format_menu.set("Custom (Page Specific)")
        self.render_live_page_preview(page_num)

    def _on_schedule_time_fmt_changed(self, val, page_num=20):

        self.time_format = "Custom (Page Specific)"
        if hasattr(self, 'prefs_time_format_menu') and self.prefs_time_format_menu.winfo_exists():
            self.prefs_time_format_menu.set("Custom (Page Specific)")
        self.render_live_page_preview(page_num)

    def _on_daily_time_fmt_changed(self, val):

        # Triggered when the user clicks the 12/24 segmented button on the Daily Page
        self.time_format = "Custom (Page Specific)"
        if hasattr(self, 'prefs_time_format_menu') and self.prefs_time_format_menu.winfo_exists():
            self.prefs_time_format_menu.set("Custom (Page Specific)")
        self.render_live_pdf_preview()

    def _apply_prefs_from_menus(self):
        """Read Planner settings menus into session state, then refresh previews."""
        menus = getattr(self, "_prefs_menus", {}) or {}
        try:
            m = menus.get("Calendar Year")
            if m is not None and m.winfo_exists():
                self.apply_calendar_year(m.get(), persist=True)
        except Exception:
            pass
        try:
            m = menus.get("Week Start")
            if m is not None and m.winfo_exists():
                self.apply_week_start(m.get(), persist=True)
        except Exception:
            pass
        try:
            m = menus.get("Handedness")
            if m is not None and m.winfo_exists():
                self.apply_handedness(m.get(), persist=True)
        except Exception:
            pass
        try:
            m = menus.get("Language")
            if m is not None and m.winfo_exists():
                self.apply_language(m.get(), persist=True)
        except Exception:
            pass
        try:
            m = menus.get("Time Format")
            if m is not None and m.winfo_exists():
                self.apply_time_format(m.get(), persist=True)
        except Exception:
            pass
        # Academic year is a switch (not a menu) — sync global from the var
        try:
            global PLANNER_ACADEMIC_YEAR, PLANNER_COVER_YEAR_RANGE
            PLANNER_ACADEMIC_YEAR = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            PLANNER_COVER_YEAR_RANGE = (
                bool(getattr(self, "cover_year_range_var", None) and self.cover_year_range_var.get())
                and not PLANNER_ACADEMIC_YEAR
            )
            self._refresh_academic_year_hint()
            self._save_app_prefs()
        except Exception:
            pass
        self.refresh_all_previews()

    def refresh_all_previews(self):
        try:
            # Refresh the page the user is actually viewing. This is especially
            # important for Daily Plan, whose preview must immediately reflect
            # the selected time format and language.
            page_num = getattr(self, "current_preview_page", None)
            if page_num is not None and hasattr(self, "render_live_page_preview"):
                self.render_live_page_preview(page_num)
            elif hasattr(self, "render_live_pdf_preview"):
                self.render_live_pdf_preview()
        except Exception as e:
            print("Preview refresh error:", e)

    def _schedule_preview_update(self, *args):
        if hasattr(self, '_preview_timer'):
            self.after_cancel(self._preview_timer)
        self._preview_timer = self.after(500, self.refresh_all_previews)

    # --- IN-WINDOW OVERLAY MODALS ---
    def open_startup_wizard(self):
        self.overlay = ctk.CTkFrame(self, fg_color="#2F5F86")
        self.overlay.place(relx=0, rely=0, relwidth=1, relheight=1)

        self.modal1 = ctk.CTkFrame(self.overlay, fg_color="white", corner_radius=4, width=500, height=520)
        self.modal1.place(relx=0.5, rely=0.5, anchor="center")
        self.modal1.pack_propagate(False)

        ctk.CTkLabel(self.modal1, text="Welcome! Set up your planner", font=(UI_FONT_FAMILY, 20, "bold"),
                     text_color="#254D6E").pack(pady=(28, 8))
        ctk.CTkLabel(self.modal1,
                     text="Choose your year, week start, handedness, and language below.\nYou can change any of these later under Planner settings.",
                     font=(UI_FONT_FAMILY, 11), text_color="#4B5563", justify="center").pack(pady=(0, 12))

        form = ctk.CTkFrame(self.modal1, fg_color="transparent")
        form.pack(pady=(4, 0), padx=40, fill="x")
        form.grid_columnconfigure(0, weight=1)

        _week_items = [
            {"value": "Monday Start", "label": "Monday Start"},
            {"value": "Sunday Start", "label": "Sunday Start"},
        ]
        _hand_items = [
            {"value": "Right Handed", "label": "Right Handed",
             "subtitle": "Side tabs will be on the left side."},
            {"value": "Left Handed", "label": "Left Handed",
             "subtitle": "Side tabs will be on the right side."},
        ]

        ctk.CTkLabel(form, text="Calendar Year", font=(UI_FONT_FAMILY, 10), text_color="gray").grid(
            row=0, column=0, sticky="w", pady=(0, 2))
        self._wizard_year_menu = ModernSelect(
            form, items=self._calendar_year_menu_items(),
            command=lambda val: setattr(self, "selected_year", int(str(val).strip()[:4])))
        self._wizard_year_menu.grid(row=1, column=0, pady=(0, 10), sticky="ew")
        self._wizard_year_menu.set(self._year_menu_display_value(self.selected_year))

        ctk.CTkLabel(form, text="Week Start", font=(UI_FONT_FAMILY, 10), text_color="gray").grid(
            row=2, column=0, sticky="w", pady=(0, 2))
        self._wizard_week_menu = ModernSelect(form, items=_week_items, command=self.apply_week_start)
        self._wizard_week_menu.grid(row=3, column=0, pady=(0, 10), sticky="ew")
        self._wizard_week_menu.set(self.week_start)

        ctk.CTkLabel(form, text="Handedness", font=(UI_FONT_FAMILY, 10), text_color="gray").grid(
            row=4, column=0, sticky="w", pady=(0, 2))
        self._wizard_hand_menu = ModernSelect(form, items=_hand_items, command=self.apply_handedness)
        self._wizard_hand_menu.grid(row=5, column=0, pady=(0, 10), sticky="ew")
        self._wizard_hand_menu.set(self.handedness)

        ctk.CTkLabel(form, text="Language", font=(UI_FONT_FAMILY, 10), text_color="gray").grid(
            row=6, column=0, sticky="w", pady=(0, 2))
        self._wizard_lang_menu = ModernSelect(form, items=list(LANGUAGE_OPTIONS), command=self.apply_language)
        self._wizard_lang_menu.grid(row=7, column=0, pady=(0, 10), sticky="ew")
        self._wizard_lang_menu.set(self.language)

        ctk.CTkButton(
            self.modal1, text="GET STARTED", fg_color="#2F5F86", hover_color="#254D6E",
            width=160, height=38, font=ui_font(weight="bold"),
            command=self._finish_wizard_from_setup
        ).pack(side="bottom", pady=(8, 24))

    def _apply_wizard_settings(self):
        """Force-read the wizard dropdowns and apply them (globals + instance).
        Called before the first modal is destroyed so the widgets still exist."""
        try:
            if hasattr(self, "_wizard_year_menu") and self._wizard_year_menu.winfo_exists():
                self.selected_year = int(self._wizard_year_menu.get())
            if hasattr(self, "_wizard_week_menu") and self._wizard_week_menu.winfo_exists():
                self.apply_week_start(self._wizard_week_menu.get())
            if hasattr(self, "_wizard_hand_menu") and self._wizard_hand_menu.winfo_exists():
                self.apply_handedness(self._wizard_hand_menu.get())
            if hasattr(self, "_wizard_lang_menu") and self._wizard_lang_menu.winfo_exists():
                self.apply_language(self._wizard_lang_menu.get())
        except Exception as e:
            print("Wizard apply error:", e)

    def _finish_wizard_from_setup(self):
        """Apply setup choices and close. no tutorial step."""
        self._apply_wizard_settings()
        self.finish_startup_wizard()

    def finish_startup_wizard(self):
        """Close welcome immediately, then build Daily on the next event-loop tick.

        Overlay used to stay up while Daily UI + first PDF preview were built on
        the main thread (felt like a freeze). Dropping it first restores the
        responsive feel; planner output is unchanged.
        """
        self._wizard_completed = True
        self._save_app_prefs(wizard_completed=True)
        self.configure(fg_color="#F3F4F6")
        if hasattr(self, "overlay") and self.overlay.winfo_exists():
            try:
                self.overlay.destroy()
            except Exception:
                pass
        self.update_idletasks()
        # Let the UI process the overlay removal before the heavier Daily build.
        self.after(1, self._enter_main_ui_after_wizard)

    def _enter_main_ui_after_wizard(self):
        try:
            self.switch_view("daily")
        except Exception as e:
            print("Post-wizard daily build error:", e)

    def close_wizard_open_tutorial(self):
        # Apply selections from the first modal before destroying it
        self._apply_wizard_settings()
        self.modal1.destroy()

        self.modal2 = ctk.CTkFrame(self.overlay, fg_color="white", corner_radius=4, width=480, height=280)
        self.modal2.place(relx=0.5, rely=0.5, anchor="center")
        self.modal2.pack_propagate(False)

        ctk.CTkLabel(self.modal2, text="Let's get started!", font=(UI_FONT_FAMILY, 20, "bold"),
                     text_color="#254D6E").pack(pady=(35, 10))
        ctk.CTkLabel(self.modal2,
                     text="To get you familiarized with this platform, I created a quick interactive tutorial to\nteach you how to use its different features.\n\nPlease read the instructions carefully, it will only take a couple of minutes to\ncomplete them. If you have purchased any other products from us, you will see a\nsimilar tutorial for those as well.",
                     font=(UI_FONT_FAMILY, 11), text_color="#4B5563", justify="center").pack(pady=(0, 20))

        btn_frame = ctk.CTkFrame(self.modal2, fg_color="transparent")
        btn_frame.pack()
        ctk.CTkButton(btn_frame, text="SKIP TUTORIAL", fg_color="transparent", text_color="#1A2B3C",
                      hover_color="#F1F3F7", width=100, font=ui_font(weight="bold"),
                      command=self.finish_startup_wizard).pack(pady=2)
        ctk.CTkButton(btn_frame, text="START", fg_color="#2F5F86", hover_color="#254D6E", width=100, height=34,
                      font=ui_font(weight="bold"), command=self.finish_startup_wizard).pack(pady=2)


    def _project_state_dict(self):
        """Serializable planner configuration (not the PDF itself)."""
        return {
            "version": 7,
            "selected_year": self.selected_year,
            "week_start": self.week_start,
            "handedness": self.handedness,
            "language": self.language,
            "time_format": self.time_format,
            "doc_title_str": self.doc_title_str,
            "file_name_str": self.file_name_str,
            "cover_bg_color": self.cover_bg_color_var.get(),
            "cover_text_color": self.cover_text_color_var.get(),
            "show_cover_title": self.show_cover_title_var.get(),
            "show_cover_date": self.show_cover_date_var.get(),
            "remove_cover": self.remove_cover_var.get() if hasattr(self, "remove_cover_var") else False,
            "cover_layout": self.cover_layout_var.get(),
            "cover_year_side": self.cover_year_side_var.get(),
            "translate_cover": bool(self.translate_cover_var.get()),
            "active_tab_color": self.active_tab_color_var.get(),
            "inactive_tab_color": self.inactive_tab_color_var.get(),
            "show_inactive_icon_bar": self.show_inactive_icon_bar_var.get(),
            "show_inactive_day_boxes": self.show_inactive_day_boxes_var.get(),
            # Global calendar / weekend settings
            "academic_year": bool(self.academic_year_var.get()) if hasattr(self, "academic_year_var") else False,
            "shade_weekends": bool(self.shade_weekends_var.get()),
            "weekend_shade_color": self.weekend_shade_color_var.get(),
            "weekend_date_color": self.weekend_date_color_var.get(),
            "daily_weekend_box_color": self.daily_weekend_box_color_var.get(),
            "daily_weekend_date_color": self.daily_weekend_date_color_var.get(),
            "daily_weekend_date_black_on_active": bool(self.daily_weekend_date_black_on_active_var.get()) if hasattr(self, "daily_weekend_date_black_on_active_var") else True,
            "list_weekend_date_color": self.list_weekend_date_color_var.get(),
            "monthly_index_date_fill": self.monthly_index_date_fill_var.get(),
            "monthly_index_weekend_day_color": self.monthly_index_weekend_day_color_var.get(),
            "monthly_index_weekend_white_bg": bool(self.monthly_index_weekend_white_bg_var.get()) if hasattr(self, "monthly_index_weekend_white_bg_var") else False,
            # Per-page calendar (4/5/6)
            "page_shade_weekends": {str(k): bool(v.get()) for k, v in self.page_shade_weekends.items()},
            "page_weekend_shade_color": {str(k): v.get() for k, v in self.page_weekend_shade_color.items()},
            "page_weekend_date_color": {str(k): v.get() for k, v in self.page_weekend_date_color.items()},
            # Per-page list weekend date colors
            "page_list_weekend_date_color": {str(k): v.get() for k, v in self.page_list_weekend_date_color.items()},
            "optional_pages": {str(k): v.get() for k, v in self.optional_vars.items()},
            "daily_layout": self.daily_layout_var.get(),
            "daily_preview_page": int(getattr(self, "daily_preview_page", 1) or 1),
            "daily_reflection_icons": self.daily_reflection_icons_var.get(),
            "daily_focus": self.daily_focus_var.get(),
            "daily_indent": self.daily_indent_var.get(),
            "daily_start": self.daily_start_var.get(),
            "daily_time_fmt": self.daily_time_fmt_var.get(),
            "daily_time_diff": self.daily_time_diff_var.get(),
            "notes_style": self.notes_style_var.get(),
            # Legacy aliases (page 1) — full per-page state is in daily_pages
            "free_notes_style": self.daily_page_cfg[1]["free_notes_style"].get(),
            "show_notes_title": self.daily_page_cfg[1]["show_notes_title"].get(),
            "show_energy": self.daily_page_cfg[1]["show_energy"].get(),
            "show_weather": self.daily_page_cfg[1]["show_weather"].get(),
            "daily_toggles": {k: v.get() for k, v in self.daily_toggles.items()},
            # Independent settings for every daily stack page (legacy alias)
            "daily_pages": {
                str(pg): {
                    "layout": cfg["layout"].get(),
                    "free_notes_style": cfg["free_notes_style"].get(),
                    "free_notes_indent": cfg["free_notes_indent"].get(),
                    "show_notes_title": bool(cfg["show_notes_title"].get()),
                    "show_energy": bool(cfg["show_energy"].get()),
                    "show_weather": bool(cfg["show_weather"].get()),
                    "first_label": cfg["first_label"].get(),
                    "second_label": cfg["second_label"].get(),
                    "split_box_pos": cfg["split_box_pos"].get(),
                    "prompts": [p.get() for p in cfg["prompts"]],
                    "ellipsis": bool(cfg["ellipsis"].get()),
                    "question": bool(cfg["question"].get()),
                    "icons": bool(cfg["icons"].get()),
                }
                for pg, cfg in self.daily_page_cfg.items()
            },
            # Full per-section × sub-page config for Smart Notebook
            "section_pages": {
                str(sec): {
                    str(sub): {
                        k: (
                            [p.get() for p in v] if isinstance(v, list)
                            else (bool(v.get()) if hasattr(v, "get") and isinstance(v.get(), bool)
                                  else (v.get() if hasattr(v, "get") else v))
                        )
                        for k, v in cfg.items()
                    }
                    for sub, cfg in pages.items()
                }
                for sec, pages in self.section_page_cfg.items()
            },
            "optional_sections": {
                str(p): bool(var.get()) for p, var in self.optional_vars.items()
            },
            # Legacy page2/page3 keys (older project files)
            "page2": {
                "layout": self.daily_page_cfg[2]["layout"].get(),
                "style": self.daily_page_cfg[2]["free_notes_style"].get(),
                "indent": self.daily_page_cfg[2]["free_notes_indent"].get(),
                "first": self.daily_page_cfg[2]["first_label"].get(),
                "second": self.daily_page_cfg[2]["second_label"].get(),
                "notes_title": self.daily_page_cfg[2]["show_notes_title"].get(),
                "energy": self.daily_page_cfg[2]["show_energy"].get(),
                "weather": self.daily_page_cfg[2]["show_weather"].get(),
            },
            "page3": {
                "layout": self.daily_page_cfg[3]["layout"].get(),
                "style": self.daily_page_cfg[3]["free_notes_style"].get(),
                "indent": self.daily_page_cfg[3]["free_notes_indent"].get(),
                "first": self.daily_page_cfg[3]["first_label"].get(),
                "second": self.daily_page_cfg[3]["second_label"].get(),
                "notes_title": self.daily_page_cfg[3]["show_notes_title"].get(),
                "energy": self.daily_page_cfg[3]["show_energy"].get(),
                "weather": self.daily_page_cfg[3]["show_weather"].get(),
            },
            "notes_page_style": {str(k): v.get() for k, v in self.notes_page_style.items()},
            "notes_page_indent": {str(k): v.get() for k, v in self.notes_page_indent.items()},
            "tasks_page_indent": {str(k): v.get() for k, v in self.tasks_page_indent.items()},
            # Annual overview (page 13)
            "annual_indent": self.annual_indent_var.get(),
            "annual_notes_lines": bool(self.annual_notes_lines_var.get()),
            # Weekly / monthly / quarterly review
            "review_prompts": [v.get() for v in self.review_prompts],
            "review_ellipsis": bool(self.review_ellipsis_var.get()),
            "review_question": bool(self.review_question_var.get()),
            "monthly_review_prompts": [v.get() for v in self.monthly_review_prompts],
            "monthly_review_ellipsis": bool(self.monthly_review_ellipsis_var.get()),
            "monthly_review_question": bool(self.monthly_review_question_var.get()),
            "review_habits_label": self.review_habits_label_var.get(),
            "review_habits_cols": [v.get() for v in self.review_habits_cols],
            "monthly_habits_label": self.monthly_habits_label_var.get(),
            "monthly_habits_cols": [v.get() for v in self.monthly_habits_cols],
            "quarterly_review_prompts": [v.get() for v in self.quarterly_review_prompts],
            "quarterly_review_ellipsis": bool(self.quarterly_review_ellipsis_var.get()),
            "quarterly_review_question": bool(self.quarterly_review_question_var.get()),
            "cover_year_range": bool(self.cover_year_range_var.get()) if hasattr(self, "cover_year_range_var") else False,
            # Weekly schedule
            "schedule_start": self.schedule_start_var.get(),
            "schedule_time_fmt": self.schedule_time_fmt_var.get(),
            "schedule_time_diff": self.schedule_time_diff_var.get(),
            # ADHD planner page
            "adhd_start": self.adhd_start_var.get(),
            "adhd_time_fmt": self.adhd_time_fmt_var.get(),
            "adhd_time_diff": self.adhd_time_diff_var.get(),
            "adhd_show_small_wins": bool(self.adhd_show_small_wins_var.get()),
            "adhd_show_rewards": bool(self.adhd_show_rewards_var.get()),
            "adhd_small_wins_indent": self.adhd_small_wins_indent_var.get(),
            "adhd_rewards_indent": self.adhd_rewards_indent_var.get(),
            "adhd_extend_brain_dump": bool(self.adhd_extend_brain_dump_var.get()),
            # Plan pages 24/25
            "plan_targets_indent": {str(k): v.get() for k, v in self.plan_targets_indent.items()},
            "plan_tasks_indent": {str(k): v.get() for k, v in self.plan_tasks_indent.items()},
            "custom_cover_path": self.custom_cover_path,
            "selected_cover_idx": self.selected_cover_idx,
            "cover_styles": list(self.cover_styles),
            "cover_style_names": [os.path.basename(p) if p else None for p in (self.cover_styles or [])],
            "custom_cover_name": os.path.basename(self.custom_cover_path) if self.custom_cover_path else None,
            "allow_more_sections": self.allow_more_sections_var.get(),
            "adhd_as_daily": bool(self.adhd_as_daily_var.get()) if hasattr(self, "adhd_as_daily_var") else False,
        }

    def _apply_project_state(self, data):
        if not isinstance(data, dict):
            return
        # Project file wins for this session. Do not overwrite the user's global
        # app prefs (those stay as last Planner settings / welcome choices).
        self._suppress_pref_save = True
        try:
            try:
                self.selected_year = int(data.get("selected_year", self.selected_year))
            except Exception:
                pass
            if self.selected_year < 2026:
                self.selected_year = 2027
            if self.selected_year > 2028:
                self.selected_year = 2028
            if data.get("week_start"):
                self.apply_week_start(data["week_start"], persist=False)
            if data.get("handedness"):
                self.apply_handedness(data["handedness"], persist=False)
            if data.get("language"):
                self.apply_language(data["language"], persist=False)
            if data.get("time_format"):
                self.apply_time_format(data["time_format"], persist=False)
        finally:
            self._suppress_pref_save = False
        self.doc_title_str = data.get("doc_title_str", self.doc_title_str)
        self.file_name_str = data.get("file_name_str", self.file_name_str)
        # Reflect cover title (incl. optional 2nd line) in the title field if open
        if hasattr(self, "doc_name_entry") and self.doc_name_entry.winfo_exists():
            try:
                self.doc_name_entry.delete("1.0", "end")
                self.doc_name_entry.insert("1.0", self.doc_title_str or "Smart Notebook")
                self._sync_cover_title_field_height()
            except Exception:
                pass
        if data.get("cover_bg_color"):
            self.cover_bg_color_var.set(data["cover_bg_color"])
        if data.get("cover_text_color"):
            self.cover_text_color_var.set(data["cover_text_color"])
        self.show_cover_title_var.set(bool(data.get("show_cover_title", True)))
        self.show_cover_date_var.set(bool(data.get("show_cover_date", True)))
        if hasattr(self, "remove_cover_var"):
            self.remove_cover_var.set(bool(data.get("remove_cover", False)))
        if data.get("cover_layout") in ("Full Banners", "Boxed Labels"):
            self.cover_layout_var.set(data["cover_layout"])
        if data.get("cover_year_side") in ("Left", "Right"):
            self.cover_year_side_var.set(data["cover_year_side"])
        if data.get("active_tab_color"):
            self.active_tab_color_var.set(data["active_tab_color"])
            global PLANNER_ACTIVE_TAB_COLOR
            PLANNER_ACTIVE_TAB_COLOR = data["active_tab_color"]
        if data.get("inactive_tab_color"):
            self.inactive_tab_color_var.set(data["inactive_tab_color"])
            global PLANNER_INACTIVE_TAB_COLOR
            PLANNER_INACTIVE_TAB_COLOR = data["inactive_tab_color"]
        self.show_inactive_icon_bar_var.set(bool(data.get("show_inactive_icon_bar", False)))
        self.show_inactive_day_boxes_var.set(bool(data.get("show_inactive_day_boxes", False)))
        for k, val in (data.get("optional_pages") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.optional_vars:
                self.optional_vars[ki].set(bool(val))
        self.daily_reflection_icons_var.set(bool(data.get("daily_reflection_icons", False)))
        if data.get("daily_focus"):
            self.daily_focus_var.set(data["daily_focus"])
        if data.get("daily_indent"):
            self.daily_indent_var.set(data["daily_indent"])
        if data.get("daily_start") is not None:
            self.daily_start_var.set(str(data["daily_start"]))
        if data.get("daily_time_fmt"):
            self.daily_time_fmt_var.set(data["daily_time_fmt"])
        if data.get("daily_time_diff"):
            self.daily_time_diff_var.set(data["daily_time_diff"])
        if data.get("notes_style"):
            self.notes_style_var.set(data["notes_style"])
        for k, val in (data.get("daily_toggles") or {}).items():
            if k in self.daily_toggles:
                self.daily_toggles[k].set(bool(val))

        def _apply_one_daily_page(pg, d, legacy=False):
            if not isinstance(d, dict) or pg not in self.daily_page_cfg:
                return
            cfg = self.daily_page_cfg[pg]
            if legacy:
                if d.get("layout"):
                    cfg["layout"].set(d["layout"])
                if d.get("style"):
                    cfg["free_notes_style"].set(d["style"])
                if d.get("indent"):
                    cfg["free_notes_indent"].set(d["indent"])
                if "first" in d:
                    cfg["first_label"].set(d.get("first") or "TIME")
                if "second" in d:
                    cfg["second_label"].set(d.get("second") or "NOTES")
                if "notes_title" in d:
                    cfg["show_notes_title"].set(bool(d["notes_title"]))
                if "energy" in d:
                    cfg["show_energy"].set(bool(d["energy"]))
                if "weather" in d:
                    cfg["show_weather"].set(bool(d["weather"]))
                return
            if d.get("layout"):
                cfg["layout"].set(d["layout"])
            if d.get("free_notes_style"):
                cfg["free_notes_style"].set(d["free_notes_style"])
            if d.get("free_notes_indent"):
                cfg["free_notes_indent"].set(d["free_notes_indent"])
            if "show_notes_title" in d:
                cfg["show_notes_title"].set(bool(d["show_notes_title"]))
            if "show_energy" in d:
                cfg["show_energy"].set(bool(d["show_energy"]))
            if "show_weather" in d:
                cfg["show_weather"].set(bool(d["show_weather"]))
            if "first_label" in d:
                cfg["first_label"].set(d.get("first_label") or "TIME")
            if "second_label" in d:
                cfg["second_label"].set(d.get("second_label") or "NOTES")
            if d.get("split_box_pos") in ("Top", "Bottom"):
                cfg["split_box_pos"].set(d["split_box_pos"])
            if "ellipsis" in d:
                cfg["ellipsis"].set(bool(d["ellipsis"]))
            if "question" in d:
                cfg["question"].set(bool(d["question"]))
            prompts = d.get("prompts") or []
            for i, val in enumerate(prompts):
                if i < len(cfg["prompts"]):
                    cfg["prompts"][i].set(val if val is not None else "")

        daily_pages = data.get("daily_pages") or {}
        if daily_pages:
            for k, d in daily_pages.items():
                try:
                    pg = int(k)
                except Exception:
                    continue
                _apply_one_daily_page(pg, d, legacy=False)
        else:
            _apply_one_daily_page(1, {
                "layout": data.get("daily_layout") or "Free Notes",
                "free_notes_style": data.get("free_notes_style") or "Lines",
                "show_notes_title": data.get("show_notes_title", False),
                "show_energy": data.get("show_energy", True),
                "show_weather": data.get("show_weather", True),
            }, legacy=False)
            _apply_one_daily_page(2, data.get("page2") or {}, legacy=True)
            _apply_one_daily_page(3, data.get("page3") or {}, legacy=True)

        # Full notebook section × sub-page restore
        section_pages = data.get("section_pages") or {}
        if section_pages:
            for sk, pages in section_pages.items():
                try:
                    sec = int(sk)
                except Exception:
                    continue
                if sec not in self.section_page_cfg:
                    continue
                for subk, d in (pages or {}).items():
                    try:
                        sub = int(subk)
                    except Exception:
                        continue
                    cfg = self.section_page_cfg[sec].get(sub)
                    if not cfg or not isinstance(d, dict):
                        continue
                    for key, val in d.items():
                        if key not in cfg:
                            continue
                        try:
                            if isinstance(cfg[key], list) and isinstance(val, list):
                                for i, v in enumerate(val):
                                    if i < len(cfg[key]):
                                        cfg[key][i].set(v if v is not None else "")
                            elif hasattr(cfg[key], "set"):
                                cfg[key].set(val)
                        except Exception:
                            pass
        optional_sections = data.get("optional_sections") or {}
        if optional_sections:
            for pk, on in optional_sections.items():
                try:
                    p = int(pk)
                except Exception:
                    continue
                if p in self.optional_vars:
                    self.optional_vars[p].set(bool(on))

        # "Sunrise and night icons" is per page. Older files stored one global
        # value (daily_reflection_icons) that applied to every page.
        _legacy_icons = bool(data.get("daily_reflection_icons", False))
        for _ip in (1, 2, 3):
            _idict = daily_pages.get(str(_ip), daily_pages.get(_ip)) if daily_pages else None
            if isinstance(_idict, dict) and "icons" in _idict:
                self.daily_page_cfg[_ip]["icons"].set(bool(_idict["icons"]))
            else:
                self.daily_page_cfg[_ip]["icons"].set(_legacy_icons)

        try:
            pg = int(data.get("daily_preview_page", 1) or 1)
        except Exception:
            pg = 1
        if pg not in self.daily_page_cfg:
            pg = 1
        self.daily_preview_page = pg
        if hasattr(self, "daily_page_var"):
            try:
                self.daily_page_var.set(str(pg))
            except Exception:
                pass
        # Page 1/2/3 header buttons must show the loaded page as selected
        if hasattr(self, "_daily_page_btns"):
            for _p, _b in self._daily_page_btns.items():
                try:
                    if _p == str(pg):
                        _b.configure(fg_color="#2F5F86", text_color="#FFFFFF", hover_color="#254D6E")
                    else:
                        _b.configure(fg_color="#EEF0F4", text_color="#1A2B3C", hover_color="#E7E9EF")
                except Exception:
                    pass
        # Re-point the shared daily controls (and prompt entries) at the loaded
        # page's cfg now, whichever view is showing, so stale UI text can never
        # overwrite the loaded per-page values (also when the Daily view is stashed).
        try:
            self._bind_daily_page_controls()
        except Exception:
            pass
        for k, val in (data.get("notes_page_style") or {}).items():
            ki = int(k)
            if ki in self.notes_page_style:
                self.notes_page_style[ki].set(val)
        for k, val in (data.get("notes_page_indent") or {}).items():
            ki = int(k)
            if ki in self.notes_page_indent:
                self.notes_page_indent[ki].set(val)
        for k, val in (data.get("tasks_page_indent") or {}).items():
            ki = int(k)
            if ki in self.tasks_page_indent:
                self.tasks_page_indent[ki].set(val)
        defaults = default_cover_paths()
        loaded_styles = data.get("cover_styles")
        name_list = data.get("cover_style_names") or []
        if isinstance(loaded_styles, list) and loaded_styles:
            styles = list(loaded_styles[:NUM_COVER_SLOTS])
            while len(styles) < NUM_COVER_SLOTS:
                styles.append(defaults[len(styles)])
            resolved = []
            for i, p in enumerate(styles):
                r = _resolve_cover_path(p)
                if (not r or not os.path.exists(r)) and i < len(name_list) and name_list[i]:
                    r = _resolve_cover_path(name_list[i])
                if not r or not os.path.exists(r):
                    r = defaults[i] if i < len(defaults) else r
                resolved.append(r)
            self.cover_styles = resolved
        else:
            self.cover_styles = list(defaults)
        self.selected_cover_idx = int(data.get("selected_cover_idx", 0) or 0)
        if not (0 <= self.selected_cover_idx < NUM_COVER_SLOTS):
            self.selected_cover_idx = 0
        path = data.get("custom_cover_path") or data.get("custom_cover_name")
        if path:
            self.custom_cover_path = _resolve_cover_path(path)
            if not self.custom_cover_path or not os.path.exists(self.custom_cover_path):
                self.custom_cover_path = self.cover_styles[self.selected_cover_idx]
        else:
            self.custom_cover_path = self.cover_styles[self.selected_cover_idx]
        if "allow_more_sections" in data:
            self.allow_more_sections_var.set(bool(data["allow_more_sections"]))
            global PLANNER_ALLOW_MORE_SECTIONS
            PLANNER_ALLOW_MORE_SECTIONS = bool(data["allow_more_sections"])
        if "adhd_as_daily" in data and hasattr(self, "adhd_as_daily_var"):
            self.adhd_as_daily_var.set(bool(data["adhd_as_daily"]))
            global PLANNER_ADHD_AS_DAILY
            PLANNER_ADHD_AS_DAILY = bool(data["adhd_as_daily"])
            if PLANNER_ADHD_AS_DAILY and 23 in self.optional_vars:
                self.optional_vars[23].set(False)

        # --- Cover translate ---
        if "translate_cover" in data:
            self.translate_cover_var.set(bool(data["translate_cover"]))
            try:
                self._on_translate_cover_toggled()
            except Exception:
                pass

        # --- Global / per-page weekend & calendar colors ---
        global PLANNER_SHADE_WEEKENDS, PLANNER_WEEKEND_SHADE_COLOR, PLANNER_WEEKEND_DATE_COLOR
        global PLANNER_DAILY_WEEKEND_BOX_COLOR, PLANNER_DAILY_WEEKEND_DATE_COLOR, PLANNER_LIST_WEEKEND_DATE_COLOR
        # These were assigned below without a global declaration, so the loaded
        # value never reached the drawing code (it only changed a local copy).
        global PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE, PLANNER_SHOW_INACTIVE_ICON_BAR, PLANNER_SHOW_INACTIVE_DAY_BOXES
        PLANNER_SHOW_INACTIVE_ICON_BAR = bool(self.show_inactive_icon_bar_var.get())
        PLANNER_SHOW_INACTIVE_DAY_BOXES = bool(self.show_inactive_day_boxes_var.get())
        # Academic year formatting (this chat)
        if "academic_year" in data and hasattr(self, "academic_year_var"):
            global PLANNER_ACADEMIC_YEAR
            self.academic_year_var.set(bool(data["academic_year"]))
            PLANNER_ACADEMIC_YEAR = bool(data["academic_year"])
            if int(getattr(self, "selected_year", 2026) or 2026) > 2028:
                self.selected_year = 2028

        if "shade_weekends" in data:
            self.shade_weekends_var.set(bool(data["shade_weekends"]))
            PLANNER_SHADE_WEEKENDS = bool(data["shade_weekends"])
        if data.get("weekend_shade_color"):
            self.weekend_shade_color_var.set(data["weekend_shade_color"])
            PLANNER_WEEKEND_SHADE_COLOR = data["weekend_shade_color"]
        if data.get("weekend_date_color"):
            self.weekend_date_color_var.set(data["weekend_date_color"])
            PLANNER_WEEKEND_DATE_COLOR = data["weekend_date_color"]
        if data.get("daily_weekend_box_color"):
            self.daily_weekend_box_color_var.set(data["daily_weekend_box_color"])
            PLANNER_DAILY_WEEKEND_BOX_COLOR = data["daily_weekend_box_color"]
        if data.get("daily_weekend_date_color"):
            self.daily_weekend_date_color_var.set(data["daily_weekend_date_color"])
            PLANNER_DAILY_WEEKEND_DATE_COLOR = data["daily_weekend_date_color"]
        if "daily_weekend_date_black_on_active" in data:
            val = bool(data["daily_weekend_date_black_on_active"])
            if hasattr(self, "daily_weekend_date_black_on_active_var"):
                self.daily_weekend_date_black_on_active_var.set(val)
            PLANNER_DAILY_WEEKEND_DATE_BLACK_ON_ACTIVE = val
        if data.get("list_weekend_date_color"):
            self.list_weekend_date_color_var.set(data["list_weekend_date_color"])
            PLANNER_LIST_WEEKEND_DATE_COLOR = data["list_weekend_date_color"]
        for k, val in (data.get("page_shade_weekends") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.page_shade_weekends:
                self.page_shade_weekends[ki].set(bool(val))
        for k, val in (data.get("page_weekend_shade_color") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.page_weekend_shade_color and val:
                self.page_weekend_shade_color[ki].set(val)
        for k, val in (data.get("page_weekend_date_color") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.page_weekend_date_color and val:
                self.page_weekend_date_color[ki].set(val)
        if data.get("monthly_index_date_fill"):
            self.monthly_index_date_fill_var.set(data["monthly_index_date_fill"])
            global PLANNER_MONTHLY_INDEX_DATE_FILL, PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR, PLANNER_MONTHLY_INDEX_WEEKEND_WHITE_BG
            PLANNER_MONTHLY_INDEX_DATE_FILL = data["monthly_index_date_fill"]
        if data.get("monthly_index_weekend_day_color"):
            self.monthly_index_weekend_day_color_var.set(data["monthly_index_weekend_day_color"])
            PLANNER_MONTHLY_INDEX_WEEKEND_DAY_COLOR = data["monthly_index_weekend_day_color"]
        if "monthly_index_weekend_white_bg" in data:
            val = bool(data["monthly_index_weekend_white_bg"])
            if hasattr(self, "monthly_index_weekend_white_bg_var"):
                self.monthly_index_weekend_white_bg_var.set(val)
            PLANNER_MONTHLY_INDEX_WEEKEND_WHITE_BG = val
        for k, val in (data.get("page_list_weekend_date_color") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.page_list_weekend_date_color and val:
                self.page_list_weekend_date_color[ki].set(val)

        # --- Section-specific layout options ---
        if data.get("annual_indent"):
            self.annual_indent_var.set(data["annual_indent"])
        if "annual_notes_lines" in data:
            self.annual_notes_lines_var.set(bool(data["annual_notes_lines"]))
        prompts = data.get("review_prompts")
        if isinstance(prompts, list):
            for i, val in enumerate(prompts):
                if i < len(self.review_prompts):
                    self.review_prompts[i].set(val or "")
        if "review_ellipsis" in data:
            self.review_ellipsis_var.set(bool(data["review_ellipsis"]))
        if "review_question" in data:
            self.review_question_var.set(bool(data["review_question"]))
        mprompts = data.get("monthly_review_prompts")
        if isinstance(mprompts, list):
            for i, val in enumerate(mprompts):
                if i < len(self.monthly_review_prompts):
                    self.monthly_review_prompts[i].set(val or "")
        if "monthly_review_ellipsis" in data:
            self.monthly_review_ellipsis_var.set(bool(data["monthly_review_ellipsis"]))
        if "monthly_review_question" in data:
            self.monthly_review_question_var.set(bool(data["monthly_review_question"]))
        qprompts = data.get("quarterly_review_prompts")
        if isinstance(qprompts, list):
            for i, val in enumerate(qprompts):
                if i < len(self.quarterly_review_prompts):
                    self.quarterly_review_prompts[i].set(val or "")
        if "quarterly_review_ellipsis" in data:
            self.quarterly_review_ellipsis_var.set(bool(data["quarterly_review_ellipsis"]))
        if "quarterly_review_question" in data:
            self.quarterly_review_question_var.set(bool(data["quarterly_review_question"]))
        if data.get("review_habits_label") is not None:
            self.review_habits_label_var.set(data["review_habits_label"] or "")
        hcols = data.get("review_habits_cols")
        if isinstance(hcols, list):
            for i, val in enumerate(hcols):
                if i < len(self.review_habits_cols):
                    self.review_habits_cols[i].set(val or "")
        if data.get("monthly_habits_label") is not None:
            self.monthly_habits_label_var.set(data["monthly_habits_label"] or "")
        mhcols = data.get("monthly_habits_cols")
        if isinstance(mhcols, list):
            for i, val in enumerate(mhcols):
                if i < len(self.monthly_habits_cols):
                    self.monthly_habits_cols[i].set(val or "")
        if "cover_year_range" in data and hasattr(self, "cover_year_range_var"):
            self.cover_year_range_var.set(bool(data["cover_year_range"]))
            global PLANNER_COVER_YEAR_RANGE
            academic = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            PLANNER_COVER_YEAR_RANGE = bool(data["cover_year_range"]) and not academic
        if data.get("schedule_start") is not None:
            self.schedule_start_var.set(str(data["schedule_start"]))
        if data.get("schedule_time_fmt"):
            self.schedule_time_fmt_var.set(data["schedule_time_fmt"])
        if data.get("schedule_time_diff"):
            self.schedule_time_diff_var.set(data["schedule_time_diff"])
        if data.get("adhd_start") is not None:
            self.adhd_start_var.set(str(data["adhd_start"]))
        if data.get("adhd_time_fmt"):
            self.adhd_time_fmt_var.set(data["adhd_time_fmt"])
        if data.get("adhd_time_diff"):
            self.adhd_time_diff_var.set(data["adhd_time_diff"])
        if "adhd_show_small_wins" in data:
            self.adhd_show_small_wins_var.set(bool(data["adhd_show_small_wins"]))
        if "adhd_show_rewards" in data:
            self.adhd_show_rewards_var.set(bool(data["adhd_show_rewards"]))
        if data.get("adhd_small_wins_indent"):
            self.adhd_small_wins_indent_var.set(data["adhd_small_wins_indent"])
        if data.get("adhd_rewards_indent"):
            self.adhd_rewards_indent_var.set(data["adhd_rewards_indent"])
        if "adhd_extend_brain_dump" in data:
            self.adhd_extend_brain_dump_var.set(bool(data["adhd_extend_brain_dump"]))
        for k, val in (data.get("plan_targets_indent") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.plan_targets_indent and val:
                self.plan_targets_indent[ki].set(val)
        for k, val in (data.get("plan_tasks_indent") or {}).items():
            try:
                ki = int(k)
            except Exception:
                continue
            if ki in self.plan_tasks_indent and val:
                self.plan_tasks_indent[ki].set(val)

        self.update_sidebar_sections()
        # Rebuild the active view so every control (colors, menus, titles, toggles)
        # reflects the loaded values. switch_view() ignores a request for the view
        # that is already showing, so clear current_view first; this also keeps it
        # from copying the old on-screen title/file-name text over the loaded ones.
        target = self.current_view if getattr(self, "current_view", None) else "daily"
        # Drop the stashed Daily view: it still holds pre-load widgets and would
        # come back stale the next time Daily is opened. It is rebuilt on demand.
        for _w in (getattr(self, "_stashed_daily_widgets", None) or []):
            try:
                _w.destroy()
            except Exception:
                pass
        self._stashed_daily_widgets = []
        self._stashed_daily_preview = None
        self.current_view = None
        self.switch_view(target)
        self._sync_prefs_menus_from_state()
        if target == "daily":
            try:
                self._bind_daily_page_controls()
            except Exception:
                pass
            self.after(30, lambda: self._apply_daily_layout_ui(self.daily_layout_var.get()))
            self.after(60, self.render_live_pdf_preview)
        try:
            self._regray_all_colors()
            self._refresh_swatch_rows()
        except Exception:
            pass

    def _sync_prefs_menus_from_state(self):
        """Push current prefs onto any visible Planner settings menus."""
        menus = getattr(self, "_prefs_menus", {}) or {}
        mapping = {
            "Calendar Year": self._year_menu_display_value(self.selected_year),
            "Week Start": self.week_start,
            "Handedness": self.handedness,
            "Language": self.language,
            "Time Format": self.time_format,
        }
        for label, val in mapping.items():
            m = menus.get(label)
            if m is not None:
                try:
                    if m.winfo_exists():
                        m.set(val)
                except Exception:
                    pass

    def save_project(self):

        import json
        from tkinter import messagebox
        # Flush the active daily page's UI vars into daily_page_cfg first so
        # prompts/layout toggles for the page currently on screen are not lost.
        try:
            self._save_active_daily_cfg_from_ui()
        except Exception:
            pass
        # Title / file name typed on the Style view are only stored when leaving
        # that view; flush them so the saved project matches what is on screen.
        try:
            if hasattr(self, 'doc_name_entry') and self.doc_name_entry.winfo_exists():
                _t = self._cover_title_from_field()
                if _t:
                    self.doc_title_str = _t
            if hasattr(self, 'file_name_entry') and self.file_name_entry.winfo_exists():
                _f = self.file_name_entry.get().strip()
                if _f:
                    self.file_name_str = _f
        except Exception:
            pass
        suggested = (self.file_name_str or self.doc_title_str or "planner").strip() or "planner"
        if suggested.lower().endswith(".pdf"):
            suggested = suggested[:-4]
        suggested = suggested + ".gdverse"
        path = filedialog.asksaveasfilename(
            title="Save planner project",
            defaultextension=".gdverse",
            filetypes=[("GlobalDigiVerse project", "*.gdverse"), ("JSON", "*.json"), ("All files", "*.*")],
            initialfile=suggested,
        )
        if not path:
            return
        try:
            # Serialize first, then write to a temp file and swap it in, so a
            # failure can never leave a half-written / emptied project file.
            _payload = json.dumps(self._project_state_dict(), indent=2)
            _tmp = path + ".tmp"
            with open(_tmp, "w", encoding="utf-8") as f:
                f.write(_payload)
            os.replace(_tmp, path)
        except Exception as e:
            print("Save project failed:", e)
            try:
                if os.path.exists(path + ".tmp"):
                    os.remove(path + ".tmp")
            except Exception:
                pass
            try:
                messagebox.showerror("Save project", f"The project could not be saved.\n\n{e}")
            except Exception:
                pass

    def open_project(self):
        import json
        from tkinter import messagebox
        path = filedialog.askopenfilename(
            title="Open planner project",
            filetypes=[("GlobalDigiVerse project", "*.gdverse"), ("JSON", "*.json"), ("All files", "*.*")],
        )
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if not isinstance(data, dict):
                raise ValueError("This is not a valid planner project file.")
            self._apply_project_state(data)
        except Exception as e:
            print("Open project failed:", e)
            try:
                messagebox.showerror("Open project", f"The project could not be fully loaded.\n\n{e}")
            except Exception:
                pass

    def open_generation_modal(self):
        if hasattr(self, 'doc_name_entry') and self.doc_name_entry.winfo_exists():
            val = self._cover_title_from_field()
            if val:
                self.doc_title_str = val
        if hasattr(self, 'file_name_entry') and self.file_name_entry.winfo_exists():
            fval = self.file_name_entry.get().strip()
            if fval:
                self.file_name_str = fval
        # Sync tab colors into globals for generation
        global PLANNER_ACTIVE_TAB_COLOR, PLANNER_INACTIVE_TAB_COLOR, PLANNER_SHOW_INACTIVE_ICON_BAR, PLANNER_SHOW_INACTIVE_DAY_BOXES
        PLANNER_ACTIVE_TAB_COLOR = self.active_tab_color_var.get()
        PLANNER_INACTIVE_TAB_COLOR = self.inactive_tab_color_var.get()
        PLANNER_SHOW_INACTIVE_ICON_BAR = bool(self.show_inactive_icon_bar_var.get())
        PLANNER_SHOW_INACTIVE_DAY_BOXES = bool(self.show_inactive_day_boxes_var.get())

        self._pending_save_path = None
        self._generation_temp_path = None

        self.overlay = ctk.CTkFrame(self, fg_color="#2F5F86")
        self.overlay.place(relx=0, rely=0, relwidth=1, relheight=1)

        self.modal3 = ctk.CTkFrame(self.overlay, fg_color="white", corner_radius=4, width=480, height=280)
        self.modal3.place(relx=0.5, rely=0.5, anchor="center")
        self.modal3.pack_propagate(False)

        ctk.CTkLabel(self.modal3, text="Generating your notebook…", font=(UI_FONT_FAMILY, 14, "bold"),
                     text_color="#1A2B3C").pack(pady=(25, 10))

        self.status_lbl = ctk.CTkLabel(self.modal3, text="Preparing your planner…",
                                       font=(UI_FONT_FAMILY, 12), text_color="gray")
        self.status_lbl.pack(pady=5)

        # Determinate track to prevent event loop flooding and UI freezes
        self.pbar = ctk.CTkProgressBar(self.modal3, width=400, mode="determinate",
                                       progress_color="#2F5F86", fg_color="#E5E7EB")
        self.pbar.pack(pady=(5, 6))
        self.pbar.set(0.05)
        self._gen_progress = 0.05
        self.pct_lbl = ctk.CTkLabel(self.modal3, text="5%", font=(UI_FONT_FAMILY, 11, "bold"),
                                    text_color="#2F5F86")
        self.pct_lbl.pack(pady=(0, 10))

        warn_frame = ctk.CTkFrame(self.modal3, fg_color="#FFF3CD", border_color="#FFEEBA", border_width=1,
                                  corner_radius=4)
        warn_frame.pack(fill="x", padx=40)
        ctk.CTkLabel(warn_frame,
                     text="⚠ Please keep this window open until generation finishes.\nClosing the app now will cancel the planner.",
                     font=(UI_FONT_FAMILY, 10), text_color="#856404", justify="center").pack(pady=10)

        btn_frame = ctk.CTkFrame(self.modal3, fg_color="transparent")
        btn_frame.pack(pady=15)
        ctk.CTkButton(btn_frame, text="GENERATE", fg_color="#E7E9EF", text_color="#A0A0A0", state="disabled",
                      width=100).pack(pady=2)
        ctk.CTkButton(btn_frame, text="CANCEL", fg_color="transparent", text_color="#A0A0A0", state="disabled",
                      width=100).pack(pady=2)

        self.update_idletasks()

        selected_optional = [p for p, var in self.optional_vars.items() if var.get()]
        selected_optional = list(set(selected_optional) | set(MANDATORY_SECTION_PAGES))
        if not any(p in OPTIONAL_SECTION_PAGES for p in selected_optional):
            notes_pg = SECTION_ID_TO_PAGE.get("notes")
            if notes_pg:
                selected_optional.append(notes_pg)
        self.after(100, lambda: threading.Thread(target=self.run_generation_task,
                                                 args=(selected_optional, getattr(self, "file_name_str", self.doc_title_str), self.doc_title_str),
                                                 daemon=True).start())

    def run_generation_task(self, user_selected, file_name, cover_title=None):
        try:
            self._save_active_daily_cfg_from_ui()
        except Exception:
            pass
        global _COVER_TRANSLATE, PLANNER_ADHD_AS_DAILY, PLANNER_ACADEMIC_YEAR
        PLANNER_ADHD_AS_DAILY = False
        if PLANNER_ADHD_AS_DAILY:
            user_selected = [p for p in user_selected if p != 23]
        _COVER_TRANSLATE = (
            bool(self.translate_cover_var.get())
            and getattr(self, "language", "English (US)") not in ("English (US)", "English (UK)")
        )
        try:
            # Safely capture integer override for schedule
            try:
                sched_val = int(self.daily_start_var.get())
            except ValueError:
                sched_val = 6

            # Build to a temp file first; user picks the final location after generation
            import tempfile
            fd, tmp_path = tempfile.mkstemp(prefix="gdverse_planner_", suffix=".pdf")
            os.close(fd)
            self._generation_temp_path = tmp_path

            # Ensure generation uses the same settings currently shown in the UI
            PLANNER_ACADEMIC_YEAR = bool(getattr(self, "academic_year_var", None) and self.academic_year_var.get())
            cover_path = _resolve_cover_path(self.custom_cover_path) if self.custom_cover_path else None
            if cover_path:
                self.custom_cover_path = cover_path
            generate_planner_gui(
                self.selected_year,
                user_selected,
                doc_title=file_name,
                cover_title=cover_title if cover_title is not None else file_name,
                status_callback=self.update_status_label,
                custom_cover_path=cover_path or self.custom_cover_path,
                show_cover_title=bool(self.show_cover_title_var.get()),
                show_cover_date=bool(self.show_cover_date_var.get()),
                cover_layout=self.cover_layout_var.get(),
                cover_year_side=self.cover_year_side_var.get(),
                cover_bg_color=self.cover_bg_color_var.get(),
                cover_text_color=self.cover_text_color_var.get(),
                remove_cover=bool(self.remove_cover_var.get()) if hasattr(self, "remove_cover_var") else False,
                week_start=self.week_start,
                language=self.language,
                time_format=self.time_format,
                handedness=self.handedness,

                # --- Passing the daily layout parameters ---
                daily_layout=self.daily_layout_var.get(),
                daily_page_layouts={p: self.daily_page_cfg[p]["layout"].get() for p in (1, 2, 3)},
                daily_page_free_notes_style={p: self.daily_page_cfg[p]["free_notes_style"].get() for p in (1, 2, 3)},
                daily_page_free_notes_indent={p: self.daily_page_cfg[p]["free_notes_indent"].get() for p in (1, 2, 3)},
                daily_page_show_notes_title={p: self.daily_page_cfg[p]["show_notes_title"].get() for p in (1, 2, 3)},
                daily_page_show_energy={p: self.daily_page_cfg[p]["show_energy"].get() for p in (1, 2, 3)},
                daily_page_show_weather={p: self.daily_page_cfg[p]["show_weather"].get() for p in (1, 2, 3)},
                daily_page_first_label={p: self.daily_page_cfg[p]["first_label"].get() for p in (1, 2, 3)},
                daily_page_second_label={p: self.daily_page_cfg[p]["second_label"].get() for p in (1, 2, 3)},
                daily_page_split_box_on_top={p: (self.daily_page_cfg[p]["split_box_pos"].get() == "Top") for p in (1, 2, 3)},
                daily_page_reflection_prompts={p: [v.get() for v in self.daily_page_cfg[p]["prompts"]] for p in (1, 2, 3)},
                daily_page_reflection_ellipsis={p: self.daily_page_cfg[p]["ellipsis"].get() for p in (1, 2, 3)},
                daily_page_reflection_question={p: self.daily_page_cfg[p]["question"].get() for p in (1, 2, 3)},
                daily_page_reflection_icons={p: self.daily_page_cfg[p]["icons"].get() for p in (1, 2, 3)},

                daily_focus=self.daily_focus_var.get(),
                daily_indent=self.daily_indent_var.get(),
                daily_sched_start=sched_val,
                daily_time_fmt=self.daily_time_fmt_var.get(),
                daily_time_diff=self.daily_time_diff_var.get(),
                daily_show_reminders=self.daily_toggles["Reminders"].get(),
                daily_show_diet_plan=self.daily_toggles["Diet Plan"].get(),
                daily_show_time_block_grid=self.daily_toggles["Time Block Grid"].get(),
                daily_show_morning_routine=self.daily_toggles["Morning Routine"].get(),
                daily_show_evening_routine=self.daily_toggles["Evening Routine"].get(),
                daily_swap_routines=self.daily_toggles["Swap Routines"].get(),
                daily_show_priorities=self.daily_toggles["Priorities"].get(),
                daily_show_notes_title=self.show_notes_title_var.get(),
                daily_notes_style=self.notes_style_var.get(),
                daily_free_notes_style=self.free_notes_style_var.get(),
                daily_page2_layout=self.page2_layout_var.get(),
                daily_page2_notes_style=self.page2_notes_style_var.get(),
                daily_page2_indent=self.page2_indent_var.get(),
                daily_page2_first_label=self.page2_first_label_var.get(),
                daily_page2_second_label=self.page2_second_label_var.get(),
                daily_page2_show_notes_title=self.page2_show_notes_title_var.get(),
                daily_page3_layout=self.page3_layout_var.get(),
                daily_page3_notes_style=self.page3_notes_style_var.get(),
                daily_page3_indent=self.page3_indent_var.get(),
                daily_page3_first_label=self.page3_first_label_var.get(),
                daily_page3_second_label=self.page3_second_label_var.get(),
                daily_page3_show_notes_title=self.page3_show_notes_title_var.get(),
                daily_notes_page_style={p: v.get() for p, v in self.notes_page_style.items()},
                daily_notes_page_indent={p: v.get() for p, v in self.notes_page_indent.items()},
                daily_tasks_page_indent={p: v.get() for p, v in self.tasks_page_indent.items()},
                daily_review_prompts=[v.get() for v in self.review_prompts],
                daily_review_ellipsis=self.review_ellipsis_var.get(),
                daily_review_question=self.review_question_var.get(),
                daily_review_habits_label=self.review_habits_label_var.get(),
                daily_review_habits_cols=[v.get() for v in self.review_habits_cols],
                daily_reflection_prompts=[v.get() for v in self.daily_reflection_prompts],
                daily_reflection_ellipsis=self.daily_reflection_ellipsis_var.get(),
                daily_reflection_question=self.daily_reflection_question_var.get(),
                daily_reflection_icons=self.daily_reflection_icons_var.get(),
                daily_free_notes_indent=self.free_notes_indent_var.get(),
                daily_split_box_on_top=(self.split_box_pos_var.get() == "Top") if hasattr(self, "split_box_pos_var") else True,
                daily_monthly_review_prompts=[v.get() for v in self.monthly_review_prompts],
                daily_monthly_review_ellipsis=self.monthly_review_ellipsis_var.get(),
                daily_monthly_review_question=self.monthly_review_question_var.get(),
                daily_monthly_habits_label=self.monthly_habits_label_var.get(),
                daily_monthly_habits_cols=[v.get() for v in self.monthly_habits_cols],
                daily_quarterly_review_prompts=[v.get() for v in self.quarterly_review_prompts],
                daily_quarterly_review_ellipsis=self.quarterly_review_ellipsis_var.get(),
                daily_quarterly_review_question=self.quarterly_review_question_var.get(),
                section_page_configs={
                    int(sec): {
                        int(sub): {
                            key: (
                                [item.get() for item in value] if isinstance(value, list)
                                else (value.get() if hasattr(value, "get") else value)
                            )
                            for key, value in cfg.items()
                        }
                        for sub, cfg in pages.items()
                    }
                    for sec, pages in self.section_page_cfg.items()
                },
                daily_schedule_start=self.schedule_start_var.get(),
                daily_schedule_time_fmt=(self.time_format if self.time_format in ("12 Hour", "24 Hour") else self.schedule_time_fmt_var.get()),
                daily_schedule_time_diff=self.schedule_time_diff_var.get(),
                daily_plan_targets_indent={p: v.get() for p, v in self.plan_targets_indent.items()},
                daily_plan_tasks_indent={p: v.get() for p, v in self.plan_tasks_indent.items()},
                daily_annual_notes_lines=self.annual_notes_lines_var.get(),
                daily_annual_indent=self.annual_indent_var.get(),
                daily_adhd_start=self.adhd_start_var.get(),
                daily_adhd_time_fmt=(self.time_format if self.time_format in ("12 Hour", "24 Hour") else self.adhd_time_fmt_var.get()),
                daily_adhd_time_diff=self.adhd_time_diff_var.get(),
                daily_adhd_show_small_wins=self.adhd_show_small_wins_var.get(),
                daily_adhd_show_rewards=self.adhd_show_rewards_var.get(),
                daily_adhd_small_wins_indent=self.adhd_small_wins_indent_var.get(),
                daily_adhd_rewards_indent=self.adhd_rewards_indent_var.get(),
                daily_adhd_extend_brain_dump=self.adhd_extend_brain_dump_var.get(),
                daily_list_weekend_colors={
                    pn: self.page_list_weekend_date_color[pn].get()
                    for pn in (14, 15, 19, 20, 21, 22, 25)
                },
                monthly_index_weekend_day_color=self.monthly_index_weekend_day_color_var.get(),
                monthly_index_weekend_white_bg=bool(self.monthly_index_weekend_white_bg_var.get()) if hasattr(self, "monthly_index_weekend_white_bg_var") else False,
                daily_weekend_box_color=self.daily_weekend_box_color_var.get(),
                daily_weekend_date_color=self.daily_weekend_date_color_var.get(),
                daily_cal_shade={pn: self.page_shade_weekends[pn].get() for pn in (4, 5, 6)},
                daily_cal_shade_color={pn: self.page_weekend_shade_color[pn].get() for pn in (4, 5, 6)},
                daily_cal_date_color={pn: self.page_weekend_date_color[pn].get() for pn in (4, 5, 6)},
                output_path=getattr(self, "_generation_temp_path", None),
                )
            self.after(0, self.generation_success)
        except Exception as e:
            import traceback
            err_text = f"{type(e).__name__}: {e}"
            tb = traceback.format_exc()
            print(f"Generation Error: {err_text}\n{tb}")
            def _show_error(msg=err_text):
                try:
                    if hasattr(self, "pbar") and self.pbar.winfo_exists():
                        try:
                            self.pbar.stop()
                        except Exception:
                            pass
                    if hasattr(self, "modal3") and self.modal3.winfo_exists():
                        for w in list(self.modal3.winfo_children()):
                            try:
                                w.destroy()
                            except Exception:
                                pass
                        ctk.CTkLabel(
                            self.modal3,
                            text="Generation failed",
                            font=(UI_FONT_FAMILY, 14, "bold"),
                            text_color="#B91C1C",
                        ).pack(pady=(20, 8))
                        ctk.CTkLabel(
                            self.modal3,
                            text=msg[:280],
                            font=(UI_FONT_FAMILY, 11),
                            text_color="#4B5563",
                            wraplength=400,
                            justify="left",
                        ).pack(padx=20, pady=(0, 12))
                        def _close():
                            try:
                                if hasattr(self, "overlay") and self.overlay.winfo_exists():
                                    self.overlay.destroy()
                            except Exception:
                                pass
                        ctk.CTkButton(
                            self.modal3,
                            text="Close",
                            width=100,
                            fg_color="#2F5F86",
                            hover_color="#254D6E",
                            command=_close,
                        ).pack(pady=(0, 16))
                    else:
                        if hasattr(self, "overlay") and self.overlay.winfo_exists():
                            self.overlay.destroy()
                except Exception:
                    try:
                        if hasattr(self, "overlay") and self.overlay.winfo_exists():
                            self.overlay.destroy()
                    except Exception:
                        pass
            self.after(0, _show_error)

    def update_status_label(self, txt):
        import time

        # FORCE the heavy background task to pause for 1 tiny millisecond.
        # This yields processing power back to the app window so Windows
        # doesn't think it crashed.
        time.sleep(0.001)

        now = time.time()

        if not hasattr(self, "_last_status_time"):
            self._last_status_time = 0

        msg_lower = (txt or "").lower()
        is_critical = "saving" in msg_lower or "done" in msg_lower

        # Throttle updates
        if not is_critical and (now - self._last_status_time) < 0.1:
            return

        self._last_status_time = now

        def _apply():
            msg = txt or ""
            if hasattr(self, "status_lbl") and self.status_lbl.winfo_exists():
                self.status_lbl.configure(text=msg)

            stage = 0.08
            low = msg.lower()
            if "setting up" in low or "preparing" in low:
                stage = 0.10
            elif "building pages" in low:
                stage = 0.15
            elif "building daily" in low:
                import re
                m = re.search(r"day\s+(\d+)", msg)
                if m:
                    stage = 0.18 + 0.55 * min(int(m.group(1)) / 365.0, 1.0)
                else:
                    stage = min(0.70, getattr(self, "_gen_progress", 0.2) + 0.03)
            elif "building monthly" in low:
                stage = 0.76
            elif "building weekly" in low:
                stage = 0.82
            elif "building quarterly" in low:
                stage = 0.88
            elif "building annual" in low:
                stage = 0.91
            elif "building day" in low:
                import re
                m = re.search(r"(\d+)\s+of\s+(\d+)", msg)
                if m:
                    stage = 0.20 + 0.55 * (int(m.group(1)) / max(int(m.group(2)), 1))
                else:
                    stage = min(0.75, getattr(self, "_gen_progress", 0.2) + 0.04)
            elif "background" in low:
                stage = 0.80
            elif "finishing page" in low:
                import re
                m = re.search(r"(\d+)\s+of\s+(\d+)", msg)
                if m:
                    stage = 0.80 + 0.12 * (int(m.group(1)) / max(int(m.group(2)), 1))
                else:
                    stage = 0.88
            elif "writing pdf" in low or "writing your pdf" in low:
                stage = 0.93
            elif "finalizing" in low:
                stage = 0.98
            elif "compressing" in low:
                stage = 0.97
            elif "saving" in low:
                stage = 0.95
            elif "done" in low:
                stage = 1.0
            else:
                stage = min(0.90, getattr(self, "_gen_progress", 0.08) + 0.05)

            stage = max(stage, getattr(self, "_gen_progress", 0.0))
            stage = min(stage, 1.0)
            self._gen_progress = stage

            if hasattr(self, "pct_lbl") and self.pct_lbl.winfo_exists():
                self.pct_lbl.configure(text=f"{int(round(stage * 100))}%")
            if hasattr(self, "pbar") and self.pbar.winfo_exists():
                self.pbar.set(stage)
            # Do not call self.update() here: it re-enters the Tk event loop and,
            # under GIL pressure from ReportLab/PyMuPDF, can still leave Windows
            # marking the window as Not Responding. after(0) + idle paint is enough.

        self.after(0, _apply)

    def generation_success(self):
        if hasattr(self, "pbar") and self.pbar.winfo_exists():
            try:
                self.pbar.stop()
            except Exception:
                pass
        if hasattr(self, "pct_lbl") and self.pct_lbl.winfo_exists():
            self.pct_lbl.configure(text="100%")
        if hasattr(self, 'modal3') and self.modal3.winfo_exists():
            self.modal3.destroy()

        self.modal4 = ctk.CTkFrame(self.overlay, fg_color="white", corner_radius=4, width=520, height=340)
        self.modal4.place(relx=0.5, rely=0.5, anchor="center")
        self.modal4.pack_propagate(False)

        def _close_and_refresh():
            if getattr(self, "_save_in_progress", False):
                if hasattr(self, "_save_status_lbl") and self._save_status_lbl.winfo_exists():
                    self._save_status_lbl.configure(
                        text="Please wait for the PDF save to finish before leaving this screen.",
                        text_color="#2F5F86")
                return
            tmp = getattr(self, "_generation_temp_path", None)
            try:
                if tmp and os.path.exists(tmp) and not getattr(self, "_pending_save_path", None):
                    os.remove(tmp)
            except Exception:
                pass

            # 1. Determine if we are actually switching to a new view
            target_view = getattr(self, "current_view", None) or "daily"
            if target_view not in ("daily", "sections", "style", "prefs") and not str(target_view).startswith("page_"):
                target_view = "daily"

            is_changing_view = (target_view != getattr(self, "current_view", None))

            # 2. Only run the anti-glitch hide IF we are navigating to a new view
            if is_changing_view:
                # Hide first so the underlying UI is not shown mid-destroy (avoids glitch)
                try:
                    if hasattr(self, "header_row") and self.header_row.winfo_exists():
                        self.header_row.grid_remove()
                    if hasattr(self, "view_container") and self.view_container.winfo_exists():
                        self.view_container.grid_remove()
                except Exception:
                    pass

            if hasattr(self, "overlay") and self.overlay.winfo_exists():
                try:
                    self.overlay.place_forget()
                except Exception:
                    pass
                self.update_idletasks()
                try:
                    self.overlay.destroy()
                except Exception:
                    pass

            def _reveal():
                # Always rebuild daily (or last view) fully so the preview is not blank
                view = target_view

                # 3. Only run the anti-glitch reveal IF we hid the UI above
                if is_changing_view:
                    try:
                        if hasattr(self, "header_row") and self.header_row.winfo_exists():
                            self.header_row.grid(row=0, column=0, sticky="ew", pady=(0, 18))
                        if hasattr(self, "view_container") and self.view_container.winfo_exists():
                            self.view_container.grid(row=1, column=0, sticky="nsew")
                    except Exception:
                        pass

                self.switch_view(view)
                self.update_idletasks()
                if view == "daily":
                    self.after(50, self.render_live_pdf_preview)
                else:
                    self.after(50, self.refresh_all_previews)

            self.after(30, _reveal)

        def _save_pdf_auto():
            suggested = (self.file_name_str or self.doc_title_str or "Smart Notebook").strip() or "Smart Notebook"
            if not suggested.lower().endswith(".pdf"):
                suggested = suggested + ".pdf"
            save_path = filedialog.asksaveasfilename(
                title="Save planner PDF",
                defaultextension=".pdf",
                filetypes=[("PDF files", "*.pdf"), ("All files", "*.*")],
                initialfile=suggested,
            )
            if not save_path:
                if hasattr(self, "_save_status_lbl") and self._save_status_lbl.winfo_exists():
                    self._save_status_lbl.configure(
                        text="Save cancelled. Use Save again below, or return to the app.",
                        text_color="#6B7280")
                if hasattr(self, "_save_again_btn") and self._save_again_btn.winfo_exists():
                    self._save_again_btn.pack(pady=(12, 0))
                return
            if not save_path.lower().endswith(".pdf"):
                save_path = save_path + ".pdf"
            tmp = getattr(self, "_generation_temp_path", None)
            if not tmp or not os.path.isfile(tmp):
                if hasattr(self, "_save_status_lbl") and self._save_status_lbl.winfo_exists():
                    self._save_status_lbl.configure(
                        text="The generated PDF is no longer available. Please generate it again.",
                        text_color="#B42318")
                return
            if getattr(self, "_save_in_progress", False):
                return

            self._save_in_progress = True
            if hasattr(self, "_save_status_lbl") and self._save_status_lbl.winfo_exists():
                self._save_status_lbl.configure(
                    text="Saving PDF… the app remains responsive.",
                    text_color="#2F5F86")
            if hasattr(self, "_save_again_btn") and self._save_again_btn.winfo_exists():
                self._save_again_btn.configure(state="disabled")
            if hasattr(self, "_save_close_btn") and self._save_close_btn.winfo_exists():
                self._save_close_btn.configure(state="disabled")

            def _copy_pdf_in_background(source_path, destination_path):
                import shutil
                import errno
                part_path = destination_path + f".{os.getpid()}.saving"
                try:
                    # Fast path: if the temporary PDF and chosen destination are
                    # on the same volume, rename it directly. This is effectively
                    # instantaneous and avoids copying several megabytes.
                    try:
                        os.replace(source_path, destination_path)
                        result = (True, None)
                    except OSError as move_exc:
                        # A rename across volumes cannot work. Only in that case
                        # fall back to a background copy; the Tk thread stays free.
                        cross_volume = (
                            getattr(move_exc, "errno", None) == errno.EXDEV
                            or getattr(move_exc, "winerror", None) == 17
                        )
                        if not cross_volume:
                            raise
                        with open(source_path, "rb") as src, open(part_path, "wb") as dst:
                            shutil.copyfileobj(src, dst, length=1024 * 1024)
                            dst.flush()
                            try:
                                os.fsync(dst.fileno())
                            except OSError:
                                pass
                        try:
                            shutil.copystat(source_path, part_path)
                        except OSError:
                            pass
                        os.replace(part_path, destination_path)
                        try:
                            os.remove(source_path)
                        except OSError:
                            pass
                        result = (True, None)
                except Exception as exc:
                    try:
                        if os.path.exists(part_path):
                            os.remove(part_path)
                    except OSError:
                        pass
                    result = (False, str(exc))

                def _finish_save():
                    self._save_in_progress = False
                    if result[0]:
                        self._generation_temp_path = None
                        self._pending_save_path = destination_path
                        base = os.path.basename(destination_path)
                        if base.lower().endswith(".pdf"):
                            base = base[:-4]
                        self.file_name_str = base or self.file_name_str
                        if hasattr(self, "_save_status_lbl") and self._save_status_lbl.winfo_exists():
                            self._save_status_lbl.configure(
                                text="Saved to:\n" + str(destination_path), text_color="#155724")
                        if hasattr(self, "_save_again_btn") and self._save_again_btn.winfo_exists():
                            self._save_again_btn.pack_forget()
                    else:
                        if hasattr(self, "_save_status_lbl") and self._save_status_lbl.winfo_exists():
                            self._save_status_lbl.configure(
                                text=f"Could not save: {result[1]}", text_color="#B42318")
                        if hasattr(self, "_save_again_btn") and self._save_again_btn.winfo_exists():
                            self._save_again_btn.configure(state="normal")
                    if hasattr(self, "_save_close_btn") and self._save_close_btn.winfo_exists():
                        self._save_close_btn.configure(state="normal")

                try:
                    self.after(0, _finish_save)
                except Exception:
                    pass

            threading.Thread(
                target=_copy_pdf_in_background,
                args=(tmp, save_path),
                name="SmartNotebook-PDF-Save",
                daemon=True,
            ).start()

        close_btn = ctk.CTkButton(self.modal4, text="✕", width=28, height=28, fg_color="transparent",
                                  text_color="#4B5563", hover_color="#E7E9EF", font=(UI_FONT_FAMILY, 14, "bold"),
                                  command=_close_and_refresh)
        close_btn.place(relx=0.96, rely=0.04, anchor="ne")
        self._save_close_btn = close_btn

        # Even vertical rhythm that fills the card (title, banner, status, back)
        ctk.CTkLabel(self.modal4, text="Your planner is ready!", font=(UI_FONT_FAMILY, 16, "bold"),
                     text_color="#1A2B3C").pack(pady=(36, 0))

        succ_frame = ctk.CTkFrame(self.modal4, fg_color="#D4EDDA", border_color="#C3E6CB", border_width=1,
                                  corner_radius=4)
        succ_frame.pack(fill="x", padx=48, pady=(28, 0))
        ctk.CTkLabel(succ_frame,
                     text="✔ Generation finished successfully.",
                     font=(UI_FONT_FAMILY, 12), text_color="#155724", justify="center").pack(pady=18)

        self._save_status_lbl = ctk.CTkLabel(
            self.modal4, text="Choose a location in the save dialog…",
            font=(UI_FONT_FAMILY, 11), text_color="#6B7280", justify="center")
        self._save_status_lbl.pack(pady=(24, 0), padx=40)

        self._save_again_btn = ctk.CTkButton(
            self.modal4, text="SAVE AGAIN", fg_color="transparent", text_color="#2F5F86",
            hover_color="#EEF2F6", border_width=1, border_color="#C5CDD8",
            font=ui_font(weight="bold"), width=180, height=36,
            command=_save_pdf_auto)
        # Shown only if the user cancels the first save dialog
        # (kept packed-forget until needed so spacing stays even)

        ctk.CTkButton(self.modal4, text="BACK TO APP", fg_color="#2F5F86", hover_color="#254D6E",
                      font=ui_font(weight="bold"), width=180, height=40,
                      command=_close_and_refresh).pack(pady=(24, 32))

        # Open the native save dialog automatically after the success UI is drawn
        self.after(120, _save_pdf_auto)


# ==========================================
# BACKEND GENERATION ENGINE & ALL HELPER FUNCTIONS
# ==========================================

def cover_title_lines_from_str(title):
    """1-2 lines; split only on newline. Extra newlines collapse into line 2."""
    t = (title or "Smart Notebook").replace("\r\n", "\n").replace("\r", "\n")
    parts = t.split("\n")
    line1 = (parts[0] if parts else "").rstrip()
    line2 = ""
    if len(parts) > 1:
        line2 = " ".join(p.strip() for p in parts[1:] if p is not None).strip()
    if line2:
        return [line1 if line1 else " ", line2]
    return [line1.strip() or "Smart Notebook"]


def _pil_lanczos():
    # Pillow >= 9.1 uses Image.Resampling.LANCZOS; older uses Image.LANCZOS.
    try:
        return Image.Resampling.LANCZOS
    except Exception:
        return getattr(Image, "LANCZOS", getattr(Image, "ANTIALIAS", 1))


def load_cover_rgb_image(img_path):
    """Open a cover image file and return a clean, opaque RGB PIL Image.

    Used everywhere a cover is rendered (live preview, PDF export, and the
    slot-picker thumbnails) so they all decode the file identically. This
    fixes the two real-world causes of a cover rendering as solid black
    instead of the actual photo:

    - CMYK JPEGs (common from Photoshop/Lightroom/stock-photo exports),
      which some image backends render as a near-black negative if the
      CMYK->RGB conversion isn't handled explicitly. We always convert
      through Pillow's own CMYK->RGB path rather than letting a raw
      byte-level draw call guess at the color space.
    - PNG/GIF/palette images with transparency. Naively dropping the alpha
      channel (`.convert("RGB")`) keeps whatever RGB data sits underneath
      the transparent pixels, which is very often pure black, so a
      transparent cover appears to have a black background. We composite
      the image onto a white background instead of just discarding alpha.

    Also respects EXIF rotation so photos from phones/cameras aren't sideways.
    """
    img = Image.open(img_path)

    try:
        img = ImageOps.exif_transpose(img)
    except Exception:
        pass

    mode = img.mode
    if mode == "CMYK":
        img = img.convert("RGB")
    elif mode in ("RGBA", "LA") or (mode == "P" and "transparency" in img.info):
        rgba = img.convert("RGBA")
        white_bg = Image.new("RGB", rgba.size, (255, 255, 255))
        white_bg.paste(rgba, mask=rgba.split()[-1])
        img = white_bg
    elif mode != "RGB":
        img = img.convert("RGB")

    return img


def _draw_cover_image(pdf_canvas, img_path):
    """Draw a cover photo full-bleed using a single, colour-correct decode
    path (see load_cover_rgb_image). Returns False (never draws anything
    wrong) if the file truly can't be read, so the caller can fall back to
    a plain page instead of a broken/black one."""
    try:
        img = load_cover_rgb_image(img_path)
        img = img.resize((int(WIDTH), int(HEIGHT)), _pil_lanczos())
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=92)
        buf.seek(0)
        pdf_canvas.drawImage(
            ImageReader(buf), 0, 0, width=WIDTH, height=HEIGHT,
            preserveAspectRatio=False,
        )
        return True
    except Exception as e:
        print(f"Cover image load failed for {img_path!r}: {e}")
        return False


def draw_cover_page(pdf, year, custom_cover_path=None, cover_title=None,
                    show_title=True, show_date=True, cover_bg_color=None,
                    cover_text_color=None, cover_layout="Full Banners",
                    cover_year_side="Left", remove_cover=False):
    """Cover page drawn to match the in-app preview 1:1 (scaled from 180x240).

    Preview must not change — this mirrors refresh_cover_preview geometry.
    Title: no space by default = one line. Exactly one space = two lines.
    """
    global _BYPASS_TRANSLATION, _COVER_TRANSLATE
    _BYPASS_TRANSLATION = not _COVER_TRANSLATE
    if _COVER_TRANSLATE:
        cover_title = "Smart Notebook"

    pdf.bookmarkPage("COVER_PAGE")
    PRE_W, PRE_H = 180.0, 240.0
    S = HEIGHT / PRE_H

    bg = (cover_bg_color or PLANNER_COVER_BG_COLOR or "#FFFFFF").upper()
    if not bg.startswith("#"):
        bg = "#" + bg
    user_text = (cover_text_color or "#000000").strip() or "#000000"
    if not user_text.startswith("#"):
        user_text = "#" + user_text
    text_col = user_text
    layout = cover_layout if cover_layout in ("Full Banners", "Boxed Labels") else "Full Banners"
    year_side = cover_year_side if cover_year_side in ("Left", "Right") else "Left"

    # Newline (Enter) only → second line; spaces stay on same line. Uppercase for cover.
    title_lines = [ln.upper() for ln in cover_title_lines_from_str(cover_title or "Smart Notebook")]

    try:
        rr = int(bg.lstrip("#")[0:2], 16)
        gg = int(bg.lstrip("#")[2:4], 16)
        bb = int(bg.lstrip("#")[4:6], 16)
        lum = (rr + gg + bb) / 3.0
    except Exception:
        lum = 255
    stripe = "#000000" if lum > 140 else "#2A2A2A"

    resolved_cover = _resolve_cover_path(custom_cover_path) if custom_cover_path else None
    if custom_cover_path and not (resolved_cover and os.path.exists(resolved_cover)):
        print(f"Cover file not found (requested={custom_cover_path!r}, resolved={resolved_cover!r}) "
              f"- checked default_cover_paths(): {default_cover_paths()}")
    has_image = bool(resolved_cover and os.path.exists(resolved_cover)) and not remove_cover
    if remove_cover:
        pdf.setFillColor(HexColor("#000000"))
        pdf.rect(0, 0, WIDTH, HEIGHT, fill=True, stroke=False)
        has_image = False

    if has_image:
        if not _draw_cover_image(pdf, resolved_cover):
            has_image = False

    # If image failed to load, never leave a blank/black page unless remove_cover.
    if not has_image and not remove_cover:
        pdf.setFillColor(HexColor("#FFFFFF"))
        pdf.rect(0, 0, WIDTH, HEIGHT, fill=True, stroke=False)

    def _pdf_y_from_top(top_px_preview):
        """Preview y measured from top → ReportLab y from bottom."""
        return HEIGHT - top_px_preview * S

    if layout == "Full Banners":
        # Preview ratios (refresh_cover_preview)
        title_h, year_h = 0.12, 0.22
        top_h, mid_h = 0.12, 0.34
        # Preview font_px on 240-tall mock → PDF size
        title_font = 13.0 * S
        year_font = 28.0 * S

        if not has_image and not remove_cover:
            pdf.setFillColor(HexColor("#FFFFFF"))
            pdf.rect(0, 0, WIDTH, HEIGHT, fill=True, stroke=False)
            # top stripe
            pdf.setFillColor(HexColor(stripe))
            pdf.rect(0, HEIGHT - top_h * HEIGHT, WIDTH, top_h * HEIGHT, fill=True, stroke=False)
            # mid stripe
            mid_top = top_h + title_h
            pdf.rect(0, HEIGHT - (mid_top + mid_h) * HEIGHT, WIDTH, mid_h * HEIGHT, fill=True, stroke=False)
            # bottom stripe
            bot_top = top_h + title_h + mid_h + year_h
            pdf.rect(0, 0, WIDTH, max(1.0, HEIGHT - bot_top * HEIGHT), fill=True, stroke=False)

        if show_title:
            n_lines = max(1, len(title_lines))
            line_step = title_font * 1.28
            base_band = title_h * HEIGHT
            extra = max(0, (n_lines - 1) * line_step)
            band_h = base_band + extra
            band_top = top_h * HEIGHT
            band_y = HEIGHT - band_top - band_h
            pdf.setFillColor(HexColor(bg))
            pdf.rect(0, band_y, WIDTH, band_h, fill=True, stroke=False)
            pdf.setFillColor(HexColor(text_col))
            pdf.setFont("Montserrat-SemiBold", title_font)
            cy = band_y + band_h / 2.0
            first_baseline = cy + (n_lines - 1) * line_step / 2.0 - title_font * 0.35
            for li, line in enumerate(title_lines):
                pdf.drawCentredString(WIDTH / 2.0, first_baseline - li * line_step, line)

        if show_date:
            band_top = (top_h + title_h + mid_h) * HEIGHT
            band_h = year_h * HEIGHT
            band_y = HEIGHT - band_top - band_h
            pdf.setFillColor(HexColor(bg))
            pdf.rect(0, band_y, WIDTH, band_h, fill=True, stroke=False)
            pdf.setFillColor(HexColor(text_col))
            pdf.setFont("Montserrat-SemiBold", year_font)
            pdf.drawCentredString(WIDTH / 2.0, band_y + band_h / 2.0 - year_font * 0.35, cover_year_display(year, layout=layout))

    else:
        # Boxed Labels — preview: title font 13, year 22 on 180x240
        title_font = 13.0 * S
        year_font = 22.0 * S
        border_w = 1.4 * S / 7.8 * 1.0  # keep thin relative stroke
        border_w = max(1.0, 1.4 * (S / 7.8))
        # Preview pad is effectively +20 px on title box width
        pad_x_title = 10.0 * S  # 20/2
        pad_y_title = None  # height fixed by ratio

        if not has_image and not remove_cover:
            pdf.setFillColor(HexColor(bg))
            pdf.rect(0, 0, WIDTH, HEIGHT, fill=True, stroke=False)

        if show_title:
            pdf.setFont("Montserrat-SemiBold", title_font)
            n_lines = max(1, len(title_lines))
            line_step = title_font * 1.28
            tw = max(pdf.stringWidth(line, "Montserrat-SemiBold", title_font) for line in title_lines)
            box_h = 0.125 * HEIGHT + max(0, (n_lines - 1) * line_step)
            box_w = min(WIDTH - 10 * S, tw + 20 * S)
            box_x = (WIDTH - box_w) / 2.0
            box_top = 0.16 * HEIGHT
            box_y = HEIGHT - box_top - box_h
            radius = box_h / 4.0
            _pdf_rounded_label_box(pdf, box_x, box_y, box_w, box_h, radius, bg, text_col, max(1.0, 1.4 * S / 7.8))
            pdf.setFillColor(HexColor(text_col))
            pdf.setFont("Montserrat-SemiBold", title_font)
            cy = box_y + box_h / 2.0
            first_bl = cy + (n_lines - 1) * line_step / 2.0 - title_font * 0.35
            for li, line in enumerate(title_lines):
                pdf.drawCentredString(box_x + box_w / 2.0, first_bl - li * line_step, line)

        if show_date:
            year_str = cover_year_display(year, layout=layout)
            pdf.setFont("Montserrat-SemiBold", year_font)
            yw = pdf.stringWidth(year_str, "Montserrat-SemiBold", year_font)
            box_h = 0.155 * HEIGHT
            box_w = min(WIDTH - 10 * S, yw + 22 * S)
            box_top = 0.86 * HEIGHT - box_h
            box_y = HEIGHT - box_top - box_h
            if year_side == "Right":
                box_x = WIDTH - box_w
                x_nudge = (box_h / 4.0) / 4.0
            else:
                box_x = 0.0
                x_nudge = -(box_h / 4.0) / 4.0
            radius = box_h / 4.0
            sw = max(1.0, 1.4 * S / 7.8)
            if year_side == "Right":
                # Draw the exact same "flat-left" pill geometry used for the
                # Left option, then mirror it around its OWN horizontal
                # center with a coordinate transform, instead of a second,
                # independently hand-written "flat-right" path. Two
                # separately-typed mirror-image bezier paths are easy to get
                # subtly out of sync (uneven curve, stray stroke sliver on
                # one side); reflecting the same, already-correct path
                # guarantees the Right pill is a pixel-perfect mirror of the
                # Left one.
                pdf.saveState()
                center_x = box_x + box_w / 2.0
                pdf.translate(2.0 * center_x, 0)
                pdf.scale(-1, 1)
                _pdf_rounded_label_box(pdf, box_x, box_y, box_w, box_h, radius, bg, text_col, sw, flat_edge="left")
                pdf.restoreState()
            else:
                _pdf_rounded_label_box(pdf, box_x, box_y, box_w, box_h, radius, bg, text_col, sw, flat_edge="left")
            pdf.setFillColor(HexColor(text_col))
            pdf.setFont("Montserrat-SemiBold", year_font)
            pdf.drawCentredString(
                box_x + box_w / 2.0 + x_nudge,
                box_y + box_h / 2.0 - year_font * 0.35,
                year_str,
            )

    # Cover no longer links to yearly calendar (removed)

    _BYPASS_TRANSLATION = False


def build_dynamic_configs(user_selected_pages):
    """Build top icon bar + sub-page buttons for the Smart Notebook.

    Reflection sections (weekly / monthly / quarterly) are gone.
    Icons = selected notebook sections (Notes, Tasks, … Other), right→left.
    Each section has 5 independent sub-pages (BUTTONS_CONFIG 1–5).
    """
    global TOP_RIGHT_ICONS, BUTTONS_CONFIG, included_pages

    # Mandatory Entries Index + user-selected optional sections
    all_section_pages = list(SECTION_PAGE_IDS.keys())
    pages = [p for p in user_selected_pages if p in all_section_pages]
    pages = list(set(pages) | set(MANDATORY_SECTION_PAGES))
    # Hard requirement: at least one optional section — default to Notes
    if not any(p in OPTIONAL_SECTION_PAGES for p in pages):
        notes_pg = SECTION_ID_TO_PAGE.get("notes")
        if notes_pg:
            pages.append(notes_pg)
    # Cap optional sections at DEFAULT_OPTIONAL_LIMIT
    opts = sorted(p for p in pages if p in OPTIONAL_SECTION_PAGES)
    if len(opts) > DEFAULT_OPTIONAL_LIMIT:
        keep = set(opts[:DEFAULT_OPTIONAL_LIMIT])
        pages = [p for p in pages if p not in OPTIONAL_SECTION_PAGES or p in keep]
    included_pages = sorted(set(pages))

    TOP_RIGHT_ICONS.clear()
    # Top bar: Entries Index icon only (side tabs handle optional sections)
    idx_pg = next(iter(MANDATORY_SECTION_PAGES), 1)
    idx_sec = SECTION_PAGE_IDS.get(idx_pg, {})
    idx_icon = idx_sec.get("icon", "daily_notes_index_icon")
    template = ICON_TEMPLATES.get(idx_icon) or ICON_TEMPLATES.get("daily_notes_index_icon")
    if template:
        def _abs_icon(p):
            if not p:
                return p
            if os.path.isabs(p) and os.path.exists(p):
                return p
            # Resolve relative to script dir and cwd
            candidates = [
                p,
                os.path.join(os.path.dirname(os.path.abspath(__file__)), p),
                os.path.join(os.getcwd(), p),
            ]
            for c in candidates:
                if c and os.path.exists(c):
                    return c
            return p
        TOP_RIGHT_ICONS["entries_index_icon"] = {
            "x": 1309.0, "y": 17.0,
            "w": float(template.get("w", 63.0)),
            "h": float(template.get("h", 57.51)),
            "path": _abs_icon(template.get("path")),
            "path_active": _abs_icon(template.get("path_active", template.get("path"))),
            "active_pages": [idx_pg],
            "icon_h": float(template.get("icon_h", 36.21)),
            "section_id": idx_sec.get("id", "entries_index"),
            "section_name": idx_sec.get("name", "Entries Index"),
        }

    # Five independent sub-pages per section (same right edge as former daily 1–3)
    BUTTONS_CONFIG = {
        1: {"x": 874.4, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
        2: {"x": 976.6, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
        3: {"x": 1078.8, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
        4: {"x": 1181.0, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
        5: {"x": 1283.2, "y": 113.6, "w": 95.8, "h": 37.3, "r": 10},
    }


_FORM_CACHE = set()


def _draw_top_right_icons_content(pdf, page_num):
    for icon_name, cfg in TOP_RIGHT_ICONS.items():
        is_active = (page_num in cfg.get("active_pages", []))
        box_x, box_y, box_w, box_h = cfg["x"], to_pdf_y(cfg["y"], cfg["h"]), cfg["w"], cfg["h"]

        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(0.9)
        if is_active:
            pdf.setFillColor(active_tab_color())
            pdf.roundRect(box_x, box_y, box_w, box_h, 10, fill=True, stroke=True)
        else:
            if PLANNER_SHOW_INACTIVE_ICON_BAR:
                pdf.setFillColor(inactive_tab_color())
                pdf.roundRect(box_x, box_y, box_w, box_h, 10, fill=True, stroke=True)
            else:
                pdf.roundRect(box_x, box_y, box_w, box_h, 10, fill=False, stroke=True)

        if cfg.get("path") is None: continue
        current_path = cfg.get("path_active", cfg["path"]) if is_active else cfg["path"]
        if not os.path.exists(current_path): continue

        needs_cache = (
            current_path not in ICON_CACHE
            or not os.path.exists(ICON_CACHE[current_path].get("reader", ""))
        )
        if needs_cache:
            try:
                img_pil = Image.open(current_path).convert("RGBA")
                alpha_channel = img_pil.split()[-1]
                bbox = alpha_channel.getbbox()
                if bbox: img_pil = img_pil.crop(bbox)
                # 128px is enough for ~24–38 pt on-page icons; keeps form XObjects small
                opt_h = 128
                opt_w = max(1, int(opt_h * (img_pil.width / float(img_pil.height))))
                img_pil = img_pil.resize((opt_w, opt_h), Image.Resampling.LANCZOS)
                r, g, b, a = img_pil.split()
                a = a.point(lambda p: min(255, int(p * 1.12)))
                img_pil = Image.merge("RGBA", (r, g, b, a))
                safe_name = current_path.replace("/", "_").replace("\\", "_")
                temp_file = f"temp_{safe_name}"
                img_pil.save(temp_file, format='PNG')
                ICON_CACHE[current_path] = {"reader": temp_file, "ratio": img_pil.width / float(img_pil.height)}
            except Exception:
                continue

        cached_icon = ICON_CACHE.get(current_path)
        if not cached_icon:
            continue
        target_h = cfg.get("icon_h", 36.21)
        target_w = target_h * cached_icon["ratio"]
        pdf.drawImage(cached_icon["reader"], box_x + ((box_w - target_w) / 2.0), box_y + ((box_h - target_h) / 2.0),
                      width=target_w, height=target_h, mask='auto')


def draw_top_right_icons(pdf, current_date, page_num):
    """Draw top-right icons. page_num = section page id for active highlight."""
    if not TOP_RIGHT_ICONS:
        return
    # Always draw live (no form cache) so active state tracks the current section
    _draw_top_right_icons_content(pdf, page_num)


def draw_header_dates(pdf, current_date, page_num, target_year=None,
                      section_name=None, entry_no=None, active_section_page=None):
    """Notebook headers: ENTRY (NO) + SECTION NAME.

    page_num here is the sub-page (1–5) for layout geometry. Section identity
    is passed via section_name / entry_no / active_section_page.
    """
    NUDGE_Y, SCALE = 2.5, 1.25
    # Resolve section display name
    sec_pg = active_section_page
    if sec_pg is None and page_num in SECTION_PAGE_IDS:
        sec_pg = page_num
    if section_name:
        sec_label = str(section_name).upper()
    elif sec_pg in SECTION_PAGE_IDS:
        sec_label = SECTION_PAGE_IDS[sec_pg]["name"].upper()
    else:
        sec_label = "NOTES"
    # Entry number = sub-page within section (1–5)
    en = int(entry_no) if entry_no is not None else int(page_num if page_num in (1, 2, 3, 4, 5) else 1)
    if en < 1:
        en = 1
    is_index = (
        (active_section_page is not None and active_section_page in MANDATORY_SECTION_PAGES)
        or (SECTION_PAGE_IDS.get(sec_pg, {}).get("id") == "entries_index")
        or (sec_label in ("ENTRIES INDEX", "INDEX"))
    )
    pdf.setFillColor(COLOR_TEXT)
    m_size = 23.2 * SCALE
    d_size = 27.0 * SCALE
    cs = title_cs(0.0)

    def _hdr_line(y_expr, size, font_name, label):
        if cs:
            to = pdf.beginText(130.0, y_expr)
            to.setFont(font_name, size)
            to.setCharSpace(cs)
            to.textOut(label)
            pdf.drawText(to)
        else:
            pdf.setFont(font_name, size)
            pdf.drawString(130.0, y_expr, label)

    y_top = HEIGHT - 17.0 - (36.3 / 2.0) - (m_size * 0.35) + NUDGE_Y
    y_mid = HEIGHT - 53.8 - (43.0 / 2.0) - (d_size * 0.35) + NUDGE_Y
    if is_index:
        # Index: section name centred; size matches second heading on other pages
        idx_size = d_size  # 27.0 * 1.25
        pdf.setFont("Montserrat-Bold", idx_size)
        y_idx = HEIGHT - 17.0 - (36.3 / 2.0) - (idx_size * 0.35) + NUDGE_Y
        pdf.drawCentredString(WIDTH / 2.0, y_idx, sec_label)
    else:
        # Normal: ENTRY N + SECTION NAME
        _hdr_line(y_top, m_size, "Montserrat", f"ENTRY {en}")
        _hdr_line(y_mid, d_size, "Montserrat-Bold", sec_label)



def draw_daily_split_notes(pdf, page_num, box_on_top=True, notes_style="Lines"):
    """Half-page closed notes box + half-page ruled lines (interchangeable)."""
    if page_num not in (1, 2, 3, 4, 5):
        return
    left, right = 132.9, 1379.0
    top, bottom = float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y)
    mid = (top + bottom) / 2.0
    gap = 52.0  # clearer separation between box and lines
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    pdf.setLineWidth(1)
    pdf.setDash()

    if box_on_top:
        box_top, box_bot = top, mid - gap / 2.0
        lines_top, lines_bot = mid + gap / 2.0, bottom
    else:
        lines_top, lines_bot = top, mid - gap / 2.0
        box_top, box_bot = mid + gap / 2.0, bottom

    # Closed rectangle (reminders-style empty box)
    box_h = box_bot - box_top
    pdf.rect(left, HEIGHT - box_bot, right - left, box_h, stroke=1, fill=0)

    # Other half uses the shared region filler so Dots/Lines/Grid share the same x-span
    style = notes_style or "Lines"
    if style != "Blank":
        _fill_notes_region(pdf, left, right, lines_top, lines_bot, style, "None")


def draw_daily_journal_layout(pdf, page_num, prompts=None, use_ellipsis=True, use_question=False, use_icons=False):
    """Daily pages 1–3: monthly-review style (4 prompts + writing lines).

    First prompt sits at the same y as TOP 3 PRIORITIES (194.4). Line gap matches
    monthly review. Inter-block gaps are equal and shrink if needed so the last
    writing line lands on 1826.5.
    """
    if page_num not in (1, 2, 3):
        return
    SCALE = 1.25
    font_size = 20.0 * SCALE
    pdf.setFillColor(COLOR_TEXT)
    defaults = [
        "How did today feel",
        "What went well today",
        "What did I learn today",
        "How can tomorrow be better",
    ]
    prompts = list(prompts) if prompts else defaults
    while len(prompts) < 4:
        prompts.append(defaults[len(prompts)])
    finished = []
    for p in prompts[:4]:
        base = (p or "").rstrip()
        while base.endswith("...") or base.endswith("?"):
            if base.endswith("..."):
                base = base[:-3].rstrip()
            elif base.endswith("?"):
                base = base[:-1].rstrip()
        if use_question:
            base = base + "?"
        elif use_ellipsis:
            base = base + "..."
        finished.append(base)

    # Monthly review line gap: (498.7 - 180.2) / 6
    line_gap = (498.7 - 180.2) / 6.0
    # Prompt region y matches TOP 3 PRIORITIES header y (194.4);
    # writing first line is 45 below that (same offset as monthly review).
    # Start slightly below the old TOP-3 header band for clearer separation from week strip
    prompt_y = 210.0
    first_line_y = prompt_y + 45.0
    page_bottom = 1826.5
    # First two blocks get one extra writing line; equal inter-block gaps fill to 1826.5
    n_lines_list = [7, 6, 6, 7]
    spans = [(n - 1) * line_gap for n in n_lines_list]
    total_writing = sum(spans)
    remaining = page_bottom - first_line_y - total_writing
    # Equal gap between the 4 blocks (prompt+writing). May shrink vs monthly.
    inter_gap = remaining / 3.0 if remaining > 0 else 0.0

    block_starts = []
    y = first_line_y
    for i, span in enumerate(spans):
        block_starts.append(y)
        y = y + span + inter_gap

    icon_readers = []
    icon_widths = []
    if use_icons:
        from reportlab.lib.utils import ImageReader
        from PIL import Image
        icon_names = ["sunrise.png", "sunrise.png", "night icon.png", "night icon.png"]
        icon_h = 29.0
        icon_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "png_icons")
        for name in icon_names:
            path = os.path.join(icon_dir, name)
            try:
                image = Image.open(path).convert("RGBA")
                bbox = image.getchannel("A").getbbox()
                if bbox:
                    image = image.crop(bbox)
                icon_readers.append(ImageReader(image))
                icon_widths.append(icon_h * image.width / float(image.height))
            except Exception:
                icon_readers.append(None)
                icon_widths.append(0.0)
        # Extra gap between icon and prompt text; night icons share sunrise centre-x
        icon_text_gap = 18.0
        prompt_x = 130.0 + max(icon_widths or [0.0]) + icon_text_gap
        sunrise_w = icon_widths[0] if icon_widths else 0.0
        sunrise_cx = 130.0 + sunrise_w / 2.0
    else:
        prompt_x = 130.0
        sunrise_cx = 130.0

    for i in range(4):
        # Icon sits before each prompt; all prompt text starts at a shared x.
        # Night icons (2,3) are centred on the sunrise icon centre.
        if use_icons and icon_readers[i]:
            icon_h = 29.0
            prompt_top = block_starts[i] - 45.0
            icon_y = HEIGHT - prompt_top - font_size + (font_size - icon_h) / 2.0
            if i >= 2:
                icon_x = sunrise_cx - icon_widths[i] / 2.0
            else:
                icon_x = 130.0
            pdf.drawImage(icon_readers[i], icon_x, icon_y,
                          width=icon_widths[i], height=icon_h,
                          preserveAspectRatio=True, mask="auto")
        text_obj = pdf.beginText(prompt_x, HEIGHT - (block_starts[i] - 45.0) - font_size)
        text_obj.setFont("Montserrat", font_size)
        text_obj.setCharSpace(title_cs(0.0))
        _text_out_user(text_obj, finished[i])
        pdf.drawText(text_obj)

    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    for i, (start_y, n_lines) in enumerate(zip(block_starts, n_lines_list)):
        end_y = start_y + (n_lines - 1) * line_gap
        # Force last block end exactly on page_bottom
        if i == 3:
            end_y = page_bottom
            if n_lines > 1:
                gap = (end_y - start_y) / (n_lines - 1)
            else:
                gap = line_gap
        else:
            gap = line_gap
        for j in range(n_lines):
            ly = start_y + j * gap
            pdf.line(130.0, HEIGHT - ly, 1379.0, HEIGHT - ly)


def draw_daily_headers(pdf, page_num, focus="Top 3", sched_start=6, time_fmt="24 Hour", time_diff="60 mins",
                       show_reminders=True, show_priorities=True, layout="Tasks & Schedule",
                       show_notes_title=True, show_diet_plan=False):
    # Journal product: no classic daily headers — content is drawn by draw_daily_journal_layout.
    if page_num in (1, 2, 3):
        return
    if page_num != 1:
        return
    SCALE = 1.25
    header_size = 17.4 * SCALE
    headers = []

    if layout in ("Timeline Grid", "Dot Grid"):
        return

    if layout == "Free Notes":
        if show_notes_title:
            headers.append({"text": "NOTES", "x": 130.0, "y": 194.4, "h": 27.2})
    elif layout == "Full Schedule":
        headers.append({"text": "SCHEDULE", "x": 130.0, "y": 194.4, "h": 27.2})
    elif layout == "Schedule & Notes":
        headers.append({"text": "SCHEDULE", "x": 130.0, "y": 194.4, "h": 27.2})
        if show_notes_title:
            headers.append({"text": "NOTES", "x": 784.3, "y": 194.4, "h": 27.2})
    elif layout == "Tasks & Notes":
        if show_priorities:
            title_text = "TOP 3 PRIORITIES"
            if focus == "Top 6":
                title_text = "TOP 6 PRIORITIES"
            elif focus == "Priorities":
                title_text = "TOP PRIORITIES"
            headers.append({"text": title_text, "x": 130.0, "y": 194.4, "h": 27.2})
            headers.append({"text": "TASKS", "x": 130.0, "y": 614.7, "h": 27.2})
        else:
            headers.append({"text": "TASKS", "x": 130.0, "y": 194.4, "h": 27.2})
        if show_reminders:
            headers.append({"text": "REMINDERS", "x": 130.0, "y": 1310.4, "h": 27.2})
        if show_notes_title:
            headers.append({"text": "NOTES", "x": 784.3, "y": 194.4, "h": 27.2})
    elif layout == "Full Tasks":
        if show_priorities:
            title_text = "TOP 3 PRIORITIES"
            if focus == "Top 6":
                title_text = "TOP 6 PRIORITIES"
            elif focus == "Priorities":
                title_text = "TOP PRIORITIES"
            headers.append({"text": title_text, "x": 130.0, "y": 194.4, "h": 27.2})
            headers.append({"text": "TASKS", "x": 130.0, "y": 614.7, "h": 27.2})
        else:
            headers.append({"text": "TASKS", "x": 130.0, "y": 194.4, "h": 27.2})
        if show_diet_plan and show_reminders:
            headers.append({"text": "DIET PLAN", "x": 130.0, "y": 1310.4, "h": 27.2})
            headers.append({"text": "REMINDERS", "x": 784.3, "y": 1310.4, "h": 27.2})
        elif show_diet_plan and not show_reminders:
            headers.append({"text": "DIET PLAN", "x": 130.0, "y": 1310.4, "h": 27.2})
        elif show_reminders:
            headers.append({"text": "REMINDERS", "x": 130.0, "y": 1310.4, "h": 27.2})
    else:
        # Tasks & Schedule
        if show_priorities:
            title_text = "TOP 3 PRIORITIES"
            if focus == "Top 6":
                title_text = "TOP 6 PRIORITIES"
            elif focus == "Priorities":
                title_text = "TOP PRIORITIES"
            headers.append({"text": title_text, "x": 130.0, "y": 194.4, "h": 27.2})
            headers.append({"text": "TASKS", "x": 130.0, "y": 614.7, "h": 27.2})
        else:
            headers.append({"text": "TASKS", "x": 130.0, "y": 194.4, "h": 27.2})
        if show_reminders:
            headers.append({"text": "REMINDERS", "x": 130.0, "y": 1310.4, "h": 27.2})
        headers.append({"text": "SCHEDULE", "x": 784.3, "y": 194.4, "h": 27.2})

    pdf.setFillColor(COLOR_TEXT)
    for h in headers:
        baseline_y = (HEIGHT - (h["y"] + h["h"])) + 4.0
        text_obj = pdf.beginText(h["x"], baseline_y)
        text_obj.setFont("Montserrat-SemiBold", header_size)
        text_obj.setCharSpace(title_cs(0.8))
        text_obj.textOut(h["text"])
        pdf.drawText(text_obj)

    if layout in ("Tasks & Schedule", "Full Schedule", "Schedule & Notes"):
        time_font_size = 15.5 * SCALE
        start_cy = 259.85
        step_y = 106.15
        shift_cx = 18.0 if time_diff == "30 mins" else 0.0
        if layout in ("Full Schedule", "Schedule & Notes"):
            sched_left = 130.0
        else:
            sched_left = 784.3
        time_cx = sched_left + (33.8 / 2.0) + shift_cx
        for i in range(15):
            hour = sched_start + i
            time_str = format_planner_time(hour, time_fmt)
            if time_diff == "30 mins":
                time_str = f"{time_str}:00"
            canva_cy = start_cy + (i * step_y)
            box_cy = HEIGHT - canva_cy
            baseline_y = box_cy - (time_font_size * 0.35)
            pdf.setFont("Montserrat-Bold", time_font_size)
            pdf.drawCentredString(time_cx, baseline_y, time_str)
            if time_diff == "30 mins":
                half_cy = canva_cy + (step_y / 2.0)
                if half_cy < 1826.5:
                    half_baseline_y = (HEIGHT - half_cy) - (time_font_size * 0.35)
                    pdf.setFont("Montserrat-Bold", time_font_size)
                    pdf.setFillColor(COLOR_TEXT)
                    half_time_str = f"{format_planner_time(hour, time_fmt)}:30"
                    pdf.drawCentredString(time_cx, half_baseline_y, half_time_str)


def draw_diet_plan_reminders(pdf, rem_x, rem_y_top, rem_w, rem_h, align_droplets_to_lines=False):
    """Draw Diet Plan content. align_droplets_to_lines: last droplet ends with meal lines."""
    left = rem_x + 15.0
    right = rem_x + rem_w - 27.0
    label_size = 21.0
    STANDARD_DROPLET_GAP = 26.0

    icon_path = "water.png"
    if not os.path.exists(icon_path):
        alt_path = os.path.join("png_icons", "water.png")
        if os.path.exists(alt_path):
            icon_path = alt_path

    icon_reader = None
    icon_ratio = 0.72
    if os.path.exists(icon_path):
        try:
            img = Image.open(icon_path).convert("RGBA")
            alpha = img.getchannel("A")
            bbox = alpha.getbbox()
            if bbox:
                img = img.crop(bbox)
            icon_ratio = img.width / float(img.height)
            icon_reader = ImageReader(img)
        except Exception:
            icon_reader = None

    def draw_label(text, x, y_top):
        baseline_y = HEIGHT - y_top - (label_size * 0.78)
        text_obj = pdf.beginText(x, baseline_y)
        text_obj.setFont("Montserrat-SemiBold", label_size)
        text_obj.setCharSpace(title_cs(1.4))
        text_obj.textOut(text)
        pdf.drawText(text_obj)

    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    water_label_top = rem_y_top + 34.0
    line_right = right + 9.0 + 0.5

    if icon_reader:
        droplet_h = 35.1
        droplet_w = droplet_h * icon_ratio
        n_drops = 8
        droplet_gap = STANDARD_DROPLET_GAP
        draw_label("WATER", left, water_label_top)
        if align_droplets_to_lines:
            first_x = line_right - (n_drops * droplet_w + (n_drops - 1) * droplet_gap) + 0.5
        else:
            first_x = right - (n_drops * droplet_w + (n_drops - 1) * droplet_gap) + 5.0 + 0.5
        water_text_center_top = water_label_top + (label_size * 0.50)
        droplet_top = water_text_center_top - (droplet_h / 2.0)
        icon_y = HEIGHT - droplet_top - droplet_h
        for i in range(n_drops):
            pdf.drawImage(
                icon_reader,
                first_x + (i * (droplet_w + droplet_gap)),
                icon_y,
                width=droplet_w,
                height=droplet_h,
                preserveAspectRatio=True,
                mask='auto'
            )
    else:
        draw_label("WATER", left, water_label_top)

    meal_rows = [
        ("BREAKFAST", rem_y_top + 121.0, rem_y_top + 156.0),
        ("LUNCH", rem_y_top + 186.0, rem_y_top + 221.0),
        ("DINNER", rem_y_top + 251.0, rem_y_top + 286.0),
        ("SNACKS", rem_y_top + 316.0, rem_y_top + 351.0),
    ]
    for label, label_y, line_y in meal_rows:
        draw_label(label, left, label_y)
        pdf.setLineWidth(1)
        pdf.line(left, HEIGHT - line_y, line_right, HEIGHT - line_y)




def _free_notes_line_geometry(grid_top, grid_bottom, reduce_one_line=False):
    """Shared y geometry for Free Notes Lines / Dots / Grid.

    When grid_top is the classic 233 band: first writing line at 286.2 (28 lines).
    When grid_top is CONTENT_TOP_Y (raised): keep the same pitch and place the
    first writing line one pitch above 286.2 so the extra top line is filled —
    no missing second line / large empty gap.
    """
    classic_top_rule = 233.0
    classic_first = 286.2
    classic_n = 28
    classic_pitch = (grid_bottom - classic_first) / (classic_n - 1)
    # "Default band" if top rule is near classic or the raised CONTENT_TOP
    is_default_band = abs(grid_top - classic_top_rule) < 1.0 or abs(grid_top - float(CONTENT_TOP_Y)) < 2.0 or grid_top <= classic_top_rule + 0.01
    if is_default_band:
        # Offset from top rule to first writing line stays classic
        offset = classic_first - classic_top_rule
        first = grid_top + offset
        # How many pitches fit from first → bottom
        n_lines = max(2, int(round((grid_bottom - first) / classic_pitch)) + 1)
        pitch = (grid_bottom - first) / (n_lines - 1)
        y_start = first
        if reduce_one_line:
            y_start = first + pitch * 0.55
            n_lines = max(2, int(round((grid_bottom - y_start) / pitch)) + 1)
            pitch = (grid_bottom - y_start) / (n_lines - 1)
        ys = [y_start + i * pitch for i in range(n_lines)]
        return ys, y_start, pitch, True
    # Non-default band: even distribution from grid_top
    n_lines = 31
    pitch = (grid_bottom - grid_top) / (n_lines - 1) if n_lines > 1 else classic_pitch
    y_start = grid_top
    if reduce_one_line:
        y_start = grid_top + pitch * 0.55
        n_lines = max(2, int(round((grid_bottom - y_start) / pitch)) + 1)
        pitch = (grid_bottom - y_start) / (n_lines - 1)
    ys = [y_start + i * pitch for i in range(n_lines)]
    return ys, y_start, pitch, False


def draw_free_notes_body(pdf, grid_left, grid_right, grid_top, grid_bottom, style="Lines", indent="None", reduce_one_line=False):
    """Shared Free Notes body for page 1 and pages 2/3."""
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    style = style or "Lines"
    if style == "Blank":
        return

    ys, y_start, pitch, is_default_band = _free_notes_line_geometry(
        grid_top, grid_bottom, reduce_one_line=reduce_one_line
    )
    # Dots/Grid share the same first/last y as Lines when energy/weather is on
    content_top = y_start if reduce_one_line else grid_top
    content_bottom = grid_bottom

    if style == "Grid":
        usable_h = content_bottom - content_top
        usable_w = grid_right - grid_left
        target_cell = 35.4
        n_rows = max(1, int(round(usable_h / target_cell)))
        cell_y = usable_h / n_rows
        n_cols = max(1, int(round(usable_w / cell_y)))
        cell_x = usable_w / n_cols
        pdf.setLineWidth(0.7)
        pdf.setDash(2, 3)
        for i in range(n_rows + 1):
            y = content_top + i * cell_y
            pdf.line(grid_left, HEIGHT - y, grid_right, HEIGHT - y)
        for j in range(n_cols + 1):
            x = grid_left + j * cell_x
            pdf.line(x, HEIGHT - content_top, x, HEIGHT - content_bottom)
        pdf.setDash()
        return
    if style == "Dots":
        step = 42.0
        radius = 1.35
        usable_h = content_bottom - content_top
        n_rows = max(1, int(round(usable_h / step)))
        step_y = usable_h / float(n_rows) if n_rows else step
        # Outer edge of dots on grid_left / grid_right (same as Lines endpoints)
        x0 = grid_left + radius
        x1 = grid_right - radius
        usable_w = max(1.0, x1 - x0)
        n_cols = max(1, int(round(usable_w / step)))
        step_x = usable_w / float(n_cols) if n_cols else step
        for i in range(n_rows + 1):
            y = content_top + i * step_y
            for j in range(n_cols + 1):
                x = x0 + j * step_x
                _draw_dot(pdf, x, HEIGHT - y, radius)
        return

    # Lines — top rule at grid_top, then writing lines (ys)
    pdf.setDash()
    if not reduce_one_line:
        pdf.setLineWidth(1)
        pdf.line(grid_left, HEIGHT - grid_top, grid_right, HEIGHT - grid_top)
        # If first writing line is below the top rule, ensure continuous spacing:
        # already handled by geometry; draw all ys
    for i, y in enumerate(ys):
        pdf.setLineWidth(2 if reduce_one_line and i == 0 else 1)
        # Skip if virtually same as top rule (avoid double line)
        if not reduce_one_line and abs(y - grid_top) < 0.5:
            continue
        pdf.line(grid_left, HEIGHT - y, grid_right, HEIGHT - y)

    # Indents: when energy/weather is on, start on the *second* writing line
    # (skip the gap above the first line under the header).
    indent_start = 1 if reduce_one_line else 0
    if indent == "Checkboxes":
        box_size, box_x = 29.0, 142.6
        if reduce_one_line:
            for i in range(indent_start, len(ys)):
                mid_y = (ys[i - 1] + ys[i]) / 2.0
                pdf.rect(box_x, HEIGHT - mid_y - box_size / 2.0, box_size, box_size, stroke=1, fill=0)
        else:
            gap_bounds = [grid_top] + ys
            for i in range(len(ys)):
                mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
                pdf.rect(box_x, HEIGHT - mid_y - box_size / 2.0, box_size, box_size, stroke=1, fill=0)
    elif indent == "Numbered":
        circle_d = 33.8
        cx = 140.1 + circle_d / 2.0
        pdf.setFont("Montserrat", 18)
        num = 1
        if reduce_one_line:
            for i in range(indent_start, len(ys)):
                mid_y = (ys[i - 1] + ys[i]) / 2.0
                cy = HEIGHT - mid_y
                pdf.setLineWidth(1)
                pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
                pdf.drawCentredString(cx, cy - 18 * 0.35, str(num))
                num += 1
        else:
            gap_bounds = [grid_top] + ys
            for i in range(len(ys)):
                mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
                cy = HEIGHT - mid_y
                pdf.setLineWidth(1)
                pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
                pdf.drawCentredString(cx, cy - 18 * 0.35, str(i + 1))
    elif indent == "Margin":
        pdf.setLineWidth(1)
        pdf.setDash(2, 2)
        # Energy/weather on: margin aligns with the first writing line (checkboxes
        # / numbers still start on the second line). Off: original top rule.
        margin_top = ys[0] if reduce_one_line else grid_top
        pdf.line(FREE_NOTES_MARGIN_X, HEIGHT - margin_top, FREE_NOTES_MARGIN_X, HEIGHT - ys[-1])
        pdf.setDash()


def draw_daily_energy_weather_header(pdf, show_energy=False, show_weather=False):
    """Draw compact energy circles and/or weather PNGs in the Free Notes header band."""
    from reportlab.lib.utils import ImageReader
    import glob

    left, right = 130.0, 1379.0
    # Shift energy/weather block slightly down; sizes bumped so the band sits
    # closer to the first writing line without overlapping it.
    _dy = DAILY_LINES_SHIFT_DOWN
    baseline = (HEIGHT - (194.4 + 27.2 + _dy)) - 4.0 - 22.05 + 49.05 - 14.0
    font_name, font_size = "Montserrat-SemiBold", 23.5
    char_space = title_cs(0.8)
    pdf.setFillColor(COLOR_TEXT)
    x = left

    def _label_width(label):
        return pdf.stringWidth(label, font_name, font_size) + char_space * max(len(label) - 1, 0)

    def _draw_label(label, x_pos):
        obj = pdf.beginText(x_pos, baseline)
        obj.setFont(font_name, font_size)
        obj.setCharSpace(char_space)
        obj.textOut(label)
        pdf.drawText(obj)
        return x_pos + _label_width(label)

    if show_energy:
        x = _draw_label("ENERGY:", x) + 20.0
        diameter = 30.0
        cy = HEIGHT - (202.5 + _dy)
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1.2)
        for n in range(1, 6):
            cx = x + diameter / 2.0
            pdf.circle(cx, cy, diameter / 2.0, stroke=1, fill=0)
            pdf.setFont("Montserrat", 15.0)
            pdf.setFillColor(COLOR_TEXT)
            pdf.drawCentredString(cx, cy - 15.0 * 0.35, str(n))
            x += diameter + 17.0
        x += 25.0

    if show_weather:
        # Right-align the complete weather group so its final icon sits just
        # inside the ruled page's right edge. Icon gaps are constant in points.
        # Use the actual icon filenames for the first two assets. Matching by
        # dimensions alone is ambiguous (other PNGs, such as calendar icons,
        # can have the same dimensions).
        paths = _resolve_weather_icon_paths()
        wanted_sizes = [(1000, 1000), (1368, 1000), (1168, 1000), (1229, 1000), (1036, 1000)]
        icon_h = 32.0
        # Trim transparent padding before sizing so even the sun has the same
        # visible height as the other four weather icons.
        from PIL import Image, ImageFilter
        prepared = []
        for icon_idx, path in enumerate(paths):
            if not path or not os.path.exists(path):
                prepared.append(None)
                continue
            cache_key = (path, icon_idx >= 1)
            if cache_key in _WEATHER_ICON_CACHE:
                prepared.append(_WEATHER_ICON_CACHE[cache_key])
                continue
            try:
                image = Image.open(path).convert("RGBA")
                bbox = image.getchannel("A").getbbox()
                if bbox:
                    image = image.crop(bbox)
                # Last 4 icons: thicken stroke (native-res dilate — same look, far cheaper
                # than the old 3× upscale + multi-pass MaxFilter path).
                if icon_idx >= 1:
                    r, g, b, a = image.split()
                    a_bold = a.filter(ImageFilter.MaxFilter(5)).filter(ImageFilter.MaxFilter(3))
                    black = Image.new("L", image.size, 0)
                    r = Image.composite(black, r, a_bold)
                    g = Image.composite(black, g, a_bold)
                    b = Image.composite(black, b, a_bold)
                    image = Image.merge("RGBA", (r, g, b, a_bold))
                entry = (ImageReader(image), image.width / float(image.height))
                _WEATHER_ICON_CACHE[cache_key] = entry
                prepared.append(entry)
            except Exception:
                prepared.append((ImageReader(path), None))
        icon_ws = [icon_h * (item[1] if item and item[1] else wanted_sizes[i][0] / wanted_sizes[i][1])
                   for i, item in enumerate(prepared)]
        gap = 30.0
        label = "WEATHER:"
        label_w = _label_width(label)
        group_w = label_w + 20.0 + sum(icon_ws) + gap * (len(icon_ws) - 1)
        start_x = right - group_w - 8.0
        if show_energy:
            # Keep a clear visual gap between the energy controls and weather group.
            start_x = max(start_x, x + 12.0)
        _draw_label(label, start_x)
        ix = start_x + label_w + 20.0
        for item, iw in zip(prepared, icon_ws):
            if item:
                reader, _ratio = item
                pdf.drawImage(reader, ix, HEIGHT - (202.5 + _dy) - icon_h / 2.0,
                              width=iw, height=icon_h, preserveAspectRatio=True, mask="auto")
            ix += iw + gap


def draw_daily_extra_page(pdf, page_num, extra_layout="Free Notes", extra_style="Lines",
                          extra_indent="None", time_label="TIME", notes_label="NOTES",
                          show_notes_title=True, show_energy=False, show_weather=False):
    """Body for daily extra / Structured Log layouts (Structured Log also on pages 4–5)."""
    if page_num not in (1, 2, 3) and not (extra_layout == "Structured Log" and page_num in (4, 5)):
        return
    grid_left, grid_right = 130.0, 1379.0
    grid_top, grid_bottom = 233.0, 1826.5
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)

    if extra_layout == "Structured Log":
        # Move the Structured Log divider a further 30 px forward (to the right).
        # Header centres below are calculated from this divider, so TIME and
        # NOTES automatically re-centre in their new columns.
        margin_x = grid_left + (836.5 - 784.3) + 36.0 + 10.0 + 20.0 + 20.0 + 30.0 + 40.0  # 338.2 — wider TIME column
        top_line_y = 233.0  # stroke-weight-2 top rule
        # Headers at same y as normal section titles (e.g. TASKS / SCHEDULE)
        header_y = 194.4
        header_h = 27.2
        baseline = (HEIGHT - (header_y + header_h)) + 4.0
        mid_left = (grid_left + margin_x) / 2.0
        mid_right = (margin_x + grid_right) / 2.0
        # Match page-1 daily section headers: Montserrat-SemiBold 21.75 + global title tracking.
        # stringWidth ignores charSpace, so add tracking when centering.
        _cs = title_cs(0.8)
        for cx, label in ((mid_left, (time_label or "TIME").upper()), (mid_right, (notes_label or "NOTES").upper())):
            label_w = pdf.stringWidth(label, "Montserrat-SemiBold", 21.75) + _cs * max(len(label) - 1, 0)
            text_obj = pdf.beginText(cx - label_w / 2.0, baseline)
            text_obj.setFont("Montserrat-SemiBold", 21.75)
            text_obj.setCharSpace(_cs)
            text_obj.textOut(label)
            pdf.drawText(text_obj)
        # Top line (stroke weight 2)
        pdf.setLineWidth(2)
        pdf.setDash()
        pdf.line(grid_left, HEIGHT - top_line_y, grid_right, HEIGHT - top_line_y)
        # Horizontal lines: fully regular (solid), both columns
        y_start, y_end = 286.2, grid_bottom
        n_lines = 28
        gap = (y_end - y_start) / (n_lines - 1)
        pdf.setLineWidth(1)
        for i in range(n_lines):
            y = y_start + i * gap
            pdf.line(grid_left, HEIGHT - y, grid_right, HEIGHT - y)
        # Dotted margin line from top rule through to last line
        pdf.setDash(2, 2)
        pdf.line(margin_x, HEIGHT - top_line_y, margin_x, HEIGHT - y_end)
        pdf.setDash()
        return

    if show_energy or show_weather:
        draw_daily_energy_weather_header(pdf, show_energy=show_energy, show_weather=show_weather)

    # NOTES title. identical to page-1 Free Notes: SemiBold 21.75, charSpace 0.8, left at x=130
    if show_notes_title and not show_energy and not show_weather and (extra_layout or "Free Notes") == "Free Notes":
        pdf.setFillColor(COLOR_TEXT)
        baseline_y = (HEIGHT - (194.4 + 27.2)) + 4.0
        text_obj = pdf.beginText(130.0, baseline_y)
        text_obj.setFont("Montserrat-SemiBold", 21.75)
        text_obj.setCharSpace(title_cs(0.8))
        text_obj.textOut("NOTES")
        pdf.drawText(text_obj)

    # Same Free Notes body as page 1 (shifted start; end stays 1826.5)
    body_style = extra_style or "Lines"
    use_indent = extra_indent if body_style == "Lines" else "None"
    draw_free_notes_body(pdf, grid_left, grid_right, float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y),
                         style=body_style, indent=use_indent,
                         reduce_one_line=bool(show_energy or show_weather))



def _fill_notes_region(pdf, left, right, top, bottom, style="Lines", indent="None",
                       open_box=False, dots_inset_lines=False, indent_nudge=0.0,
                       clip_outer_dots=False):
    """Draw Lines / Dots / Grid / Blank / Box into a rectangular region.

    open_box: only top+bottom rules (no left/right) — used by Learning bottom band.
    dots_inset_lines: dots run from 2nd line to 2nd-last line of a matching Lines grid.
    """
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    pdf.setDash()
    style = (style or "Lines")
    gap = float(NOTEBOOK_LINE_GAP)

    def _line_ys():
        # Evenly distribute lines with standard gap; snap so first/last sit on edges
        usable = max(gap, bottom - top)
        n = max(2, int(round(usable / gap)) + 1)
        step = usable / float(n - 1)
        return [top + i * step for i in range(n)], step

    if style == "Box":
        pdf.setLineWidth(1)
        if open_box:
            pdf.line(left, HEIGHT - top, right, HEIGHT - top)
            pdf.line(left, HEIGHT - bottom, right, HEIGHT - bottom)
        else:
            pdf.rect(left, HEIGHT - bottom, right - left, bottom - top, stroke=1, fill=0)
        return
    if style == "Blank":
        return
    if style == "Dots":
        # Outer EDGE of the first/last dots must sit on `left`/`right` so the
        # field matches Lines / Grid / Box when stacked (e.g. dual/triple split).
        # Centres are therefore inset by the dot radius.
        radius = 1.35
        ys, step = _line_ys()
        if dots_inset_lines and len(ys) >= 4:
            y0, y1 = ys[1], ys[-2]
        else:
            y0, y1 = top, bottom
        usable_h = max(step, y1 - y0)
        n_rows = max(1, int(round(usable_h / step)))
        step_y = usable_h / float(n_rows) if n_rows else step
        x0 = left + radius
        x1 = right - radius
        usable_w = max(1.0, x1 - x0)
        n_cols = max(1, int(round(usable_w / step)))
        step_x = usable_w / float(n_cols) if n_cols else step
        for i in range(n_rows + 1):
            y = y0 + i * step_y
            for j in range(n_cols + 1):
                x = x0 + j * step_x
                _draw_dot(pdf, x, HEIGHT - y, radius)
        return
    if style == "Grid":
        ys, step = _line_ys()
        usable_w = max(1.0, right - left)
        n_cols = max(1, int(round(usable_w / step)))
        cell_x = usable_w / n_cols
        pdf.setLineWidth(0.7)
        pdf.setDash(2, 3)
        for y in ys:
            pdf.line(left, HEIGHT - y, right, HEIGHT - y)
        for j in range(n_cols + 1):
            x = left + j * cell_x
            pdf.line(x, HEIGHT - top, x, HEIGHT - bottom)
        pdf.setDash()
        return
    # Lines
    ys, step = _line_ys()
    pdf.setLineWidth(1)
    for yy in ys:
        pdf.line(left, HEIGHT - yy, right, HEIGHT - yy)
    if indent in ("Checkboxes", "Numbered", "Margin") and len(ys) > 1:
        nudge = float(indent_nudge or 0.0)
        if indent == "Checkboxes":
            box = 29.0
            bx = left + 12.6 + nudge
            for i in range(1, len(ys)):
                mid = (ys[i - 1] + ys[i]) / 2.0
                pdf.rect(bx, HEIGHT - mid - box / 2.0, box, box, stroke=1, fill=0)
        elif indent == "Margin":
            pdf.setDash(2, 2)
            pdf.line(left + 100.0 + nudge, HEIGHT - top, left + 100.0 + nudge, HEIGHT - bottom)
            pdf.setDash()
        elif indent == "Numbered":
            circle_d = 33.8
            cx = left + 10.1 + circle_d / 2.0 + nudge
            pdf.setFont("Montserrat", 18)
            for i in range(1, len(ys)):
                mid = (ys[i - 1] + ys[i]) / 2.0
                cy = HEIGHT - mid
                pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
                pdf.drawCentredString(cx, cy - 18 * 0.35, str(i))


def draw_dual_split_notes(pdf, page_num, top_style="Lines", top_indent="None",
                          bot_style="Dots", bot_indent="None"):
    """Two equal halves with independent body style + indent (todo / diagrams / ideas)."""
    if page_num not in (1, 2, 3, 4, 5):
        return
    left, right = 132.9, 1379.0
    top, bottom = float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y)
    mid = (top + bottom) / 2.0
    gap = 52.0
    top_bot = mid - gap / 2.0
    bot_top = mid + gap / 2.0
    _fill_notes_region(pdf, left, right, top, top_bot, top_style, top_indent)
    _fill_notes_region(pdf, left, right, bot_top, bottom, bot_style, bot_indent)


def draw_triple_split_notes(pdf, page_num, styles=None, indents=None):
    """Three equal parts for Brainstorm."""
    if page_num not in (1, 2, 3, 4, 5):
        return
    styles = styles or ["Box", "Box", "Box"]
    indents = indents or ["None", "None", "None"]
    left, right = 132.9, 1379.0
    top, bottom = float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y)
    gap = 40.0
    usable = (bottom - top) - 2 * gap
    part_h = usable / 3.0
    y = top
    for i in range(3):
        _fill_notes_region(pdf, left, right, y, y + part_h, styles[i], indents[i])
        y = y + part_h + gap


def draw_learning_split_notes(pdf, page_num, left_style="Dots", lines_indent="None"):
    """Learning: left dots/grid + right lines, open bottom band (no L/R borders)."""
    if page_num not in (1, 2, 3, 4, 5):
        return
    left, right = 132.9, 1379.0
    top, bottom = float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y)
    gap = float(NOTEBOOK_LINE_GAP)
    box_h = (bottom - top) / 3.0
    usable_top = bottom - box_h - top
    n = max(2, int(round(usable_top / gap)) + 1)
    step = usable_top / float(n - 1)
    box_top = top + (n - 1) * step
    if box_top < bottom - gap * 8:
        box_top = bottom - gap * 8
    left_col_w = 338.2 * 1.15
    div_x = left + left_col_w
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    pdf.setDash()
    pdf.line(left, HEIGHT - top, right, HEIGHT - top)
    # Dots/grid centred in the left column — equal margin from left edge & divider
    side_margin = 22.0
    _fill_notes_region(
        pdf, left + side_margin, div_x - side_margin, top, box_top, left_style, "None",
        dots_inset_lines=True,
    )
    # Lines use the exact same column bounds as the right writing area
    _fill_notes_region(
        pdf, div_x, right, top, box_top, "Lines", lines_indent,
        indent_nudge=18.0,
    )
    pdf.line(left, HEIGHT - box_top, right, HEIGHT - box_top)
    pdf.line(left, HEIGHT - bottom, right, HEIGHT - bottom)
    pdf.line(div_x, HEIGHT - top, div_x, HEIGHT - box_top)


def draw_project_overview_body(pdf, page_num=1, major_tasks_col_color="#BBBBBB"):
    """Project section layout — matches Project Planner overview reference.

    Meta bar + DESCRIPTION + PROGRESS BAR + RESOURCES/COSTS + MAJOR TASKS table.
    """
    if page_num not in (1, 2, 3, 4, 5):
        return
    se_size = 21.7
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    pdf.setLineWidth(1)
    pdf.setDash()

    meta_x, meta_w = 130.0, 1249.0
    meta_y = 180.2
    meta_top_half = 60.0
    meta_h = 135.0
    pdf.rect(meta_x, HEIGHT - meta_y - meta_h, meta_w, meta_h, stroke=1, fill=0)
    meta_mid_y = meta_y + meta_top_half
    meta_line_x0, meta_line_x1 = meta_x + 20.35, meta_x + meta_w - 20.35
    pdf.line(meta_line_x0, HEIGHT - meta_mid_y, meta_line_x1, HEIGHT - meta_mid_y)

    try:
        meta_ascent = float(pdfmetrics.getFont("Montserrat-SemiBold").face.ascent) * se_size / 1000.0
        meta_descent = abs(float(pdfmetrics.getFont("Montserrat-SemiBold").face.descent) * se_size / 1000.0)
    except Exception:
        meta_ascent, meta_descent = se_size * 0.80, se_size * 0.20
    _top_half_mid = meta_y + (meta_mid_y - meta_y) / 2.0
    _bot_half_mid = meta_mid_y + (meta_y + meta_h - meta_mid_y) / 2.0
    _top_bl = HEIGHT - _top_half_mid - (meta_ascent - meta_descent) / 2.0
    _bot_bl = HEIGHT - _bot_half_mid - (meta_ascent - meta_descent) / 2.0
    pdf.setFont("Montserrat-SemiBold", se_size)
    pdf.drawString(meta_line_x0, _top_bl, "DURATION:")
    pdf.drawString(900.4, _top_bl, "BUDGET:")
    pdf.drawString(meta_line_x0, _bot_bl, "PROJECT NAME:")

    lay_meta_h = meta_h
    lay_desc_h = 256.0 + 3 * ((541.7 - 324.2) / 4.0)
    lay_pb_h = 38.5 + 50.0
    lay_res_h = 38.5 + (271.8 - 40.0)
    lay_mt_gap_to_table = 16.0 + meta_ascent
    lay_mt_h = lay_mt_gap_to_table + 572.8
    lay_end = 1826.5
    lay_gap = (lay_end - meta_y - (lay_meta_h + lay_desc_h + lay_pb_h + lay_res_h + lay_mt_h)) / 4.0
    if lay_gap < 16:
        lay_gap = 20.0
    desc_top_y = meta_y + lay_meta_h + lay_gap
    pb_top_y = desc_top_y + lay_desc_h + lay_gap
    res_top_y = pb_top_y + lay_pb_h + lay_gap
    mt_top_y = res_top_y + lay_res_h + lay_gap

    desc_size = 21.75
    desc_cs = title_cs(0.0)
    try:
        desc_ascent = float(pdfmetrics.getFont("Montserrat-SemiBold").face.ascent) * desc_size / 1000.0
    except Exception:
        desc_ascent = desc_size * 0.80

    # DESCRIPTION
    to = pdf.beginText(130.0, HEIGHT - desc_top_y - desc_ascent)
    to.setFont("Montserrat-SemiBold", desc_size)
    to.setCharSpace(desc_cs)
    to.textOut("DESCRIPTION")
    pdf.drawText(to)
    step = (541.7 - 324.2) / 4.0
    first_line = desc_top_y + 38.5
    for i in range(8):
        y = first_line + i * step
        pdf.line(130.0, HEIGHT - y, 1379.0, HEIGHT - y)

    # PROGRESS BAR
    to = pdf.beginText(130.0, HEIGHT - pb_top_y - desc_ascent)
    to.setFont("Montserrat-SemiBold", desc_size)
    to.setCharSpace(desc_cs)
    to.textOut("PROGRESS BAR")
    pdf.drawText(to)
    pb_x, pb_y, pb_w, pb_h = 130.0, pb_top_y + 38.5, 1249.0, 50.0
    pdf.rect(pb_x, HEIGHT - pb_y - pb_h, pb_w, pb_h, stroke=1, fill=0)
    pct_w = 80.0
    cell_w = (pb_w - pct_w) / 10.0
    pdf.line(pb_x + pct_w, HEIGHT - pb_y - pb_h, pb_x + pct_w, HEIGHT - pb_y)
    for i in range(1, 10):
        xd = pb_x + pct_w + i * cell_w
        pdf.line(xd, HEIGHT - pb_y - pb_h, xd, HEIGHT - pb_y)
    cell_labels = ["%"] + [str(v) for v in range(10, 101, 10)]
    cell_widths = [pct_w] + [cell_w] * 10
    cell_baseline = HEIGHT - (pb_y + pb_h / 2.0) - (meta_ascent - meta_descent) / 2.0
    pdf.setFont("Montserrat-SemiBold", se_size)
    cx = pb_x
    for lab, cw in zip(cell_labels, cell_widths):
        pdf.drawCentredString(cx + cw / 2.0, cell_baseline, lab)
        cx += cw

    # RESOURCES + dual COSTS labels (same baseline as RESOURCES)
    res_baseline = HEIGHT - res_top_y - desc_ascent
    to = pdf.beginText(130.0, res_baseline)
    to.setFont("Montserrat-SemiBold", desc_size)
    to.setCharSpace(desc_cs)
    to.textOut("RESOURCES")
    pdf.drawText(to)
    rx, ry, rw, rh = 130.0, res_top_y + 38.5, 1249.0, 271.8 - 40.0
    pdf.rect(rx, HEIGHT - ry - rh, rw, rh, stroke=1, fill=0)
    mid_x = rx + rw / 2.0
    pdf.line(mid_x, HEIGHT - ry - rh, mid_x, HEIGHT - ry)
    cost_w = 140.0
    left_cost_x = mid_x - cost_w
    right_cost_x = rx + rw - cost_w
    pdf.line(left_cost_x, HEIGHT - ry - rh, left_cost_x, HEIGHT - ry)
    pdf.line(right_cost_x, HEIGHT - ry - rh, right_cost_x, HEIGHT - ry)
    n_rows = 5
    row_h = rh / n_rows
    for i in range(1, n_rows):
        ly = ry + i * row_h
        pdf.line(rx, HEIGHT - ly, rx + rw, HEIGHT - ly)
    # COSTS centred over each cost column — same y as RESOURCES
    pdf.setFont("Montserrat-SemiBold", se_size)
    pdf.setFillColor(COLOR_TEXT)
    pdf.drawCentredString((left_cost_x + mid_x) / 2.0, res_baseline, "COSTS")
    pdf.drawCentredString((right_cost_x + rx + rw) / 2.0, res_baseline, "COSTS")
    for i in range(n_rows):
        row_mid = ry + i * row_h + row_h / 2.0
        num_bl = HEIGHT - row_mid - (meta_ascent - meta_descent) / 2.0
        pdf.drawString(rx + 12.0, num_bl, f"{i + 1}.")
        pdf.drawString(mid_x + 12.0, num_bl, f"{i + 6}.")

    # MAJOR TASKS table: number col (filled) | tasks | START | END | STATUS
    tx, ty, tw, th = 130.0, mt_top_y + lay_mt_gap_to_table, 1249.0, 572.8
    # Clamp if overflow
    if ty + th > 1826.5:
        th = 1826.5 - ty
    num_col_w = 70.0
    col = major_tasks_col_color or "#BBBBBB"
    try:
        pdf.setFillColor(HexColor(col))
        pdf.rect(tx, HEIGHT - ty - th, num_col_w, th, stroke=0, fill=1)
    except Exception:
        pass
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    pdf.setLineWidth(1)
    pdf.rect(tx, HEIGHT - ty - th, tw, th, stroke=1, fill=0)
    t_rows = 10
    t_row_h = th / t_rows
    for i in range(1, t_rows):
        ly = ty + i * t_row_h
        pdf.line(tx, HEIGHT - ly, tx + tw, HEIGHT - ly)
    side_w = 150.0
    v_xs = [tx + num_col_w, tx + tw - 3 * side_w, tx + tw - 2 * side_w, tx + tw - side_w]
    for vx in v_xs:
        pdf.line(vx, HEIGHT - ty - th, vx, HEIGHT - ty)
    pdf.setFont("Montserrat-SemiBold", se_size)
    for i in range(t_rows):
        row_mid = ty + i * t_row_h + t_row_h / 2.0
        nb = HEIGHT - row_mid - (meta_ascent - meta_descent) / 2.0
        pdf.drawCentredString(tx + num_col_w / 2.0, nb, str(i + 1))
    # Column headings above the table
    head_baseline = HEIGHT - ty + 16.0
    edges = [tx + num_col_w, v_xs[1], v_xs[2], v_xs[3], tx + tw]
    for lab, a, b in zip(["MAJOR TASKS", "START", "END", "STATUS"], edges[0:4], edges[1:5]):
        pdf.drawCentredString((a + b) / 2.0, head_baseline, lab)


def draw_tracking_timeline(pdf, page_num, entry_no=1, activity_label="ACTIVITY",
                           weekend_day_color="#333333", week_start_monday=True,
                           show_month_field=True):
    """Two Gantt-style timeline blocks for the Tracking section (5 pages per entry)."""
    if page_num not in (1, 2, 3, 4, 5):
        return
    x_left, x_div, x_right = 130.0, 640.0, 1379.0
    header_h = 50.0
    gap_blocks = 84.0
    # Nudge first block slightly down from CONTENT_TOP
    y0 = float(CONTENT_TOP_Y) + 28.0
    y_end = float(CONTENT_BOTTOM_Y)
    # Total height for two blocks + gap
    total_h = y_end - y0
    block_h = (total_h - gap_blocks) / 2.0
    blocks = [(y0, y0 + block_h), (y0 + block_h + gap_blocks, y_end)]

    # 14 day columns
    timeline_w = x_right - x_div
    col_w = timeline_w / 14.0
    n_task_rows = 14

    # Week numbers sequential by page: page 1 → weeks 1-2 and 3-4, etc.
    base_week = (max(1, int(page_num or 1)) - 1) * 4 + 1  # page 1 = weeks 1-4, page 5 = weeks 17-20; resets per entry

    # Day initials are language-aware and remain single letters, just like the
    # other calendar labels. Reorder only for Sunday-first weeks.
    monday = datetime.date(2024, 1, 1)  # known Monday
    day_inits = [
        planner_weekday_initial(monday + datetime.timedelta(days=i))
        for i in range(7)
    ]
    if week_start_monday:
        weekend_idx = {5, 6}
    else:
        day_inits = [day_inits[-1]] + day_inits[:-1]
        weekend_idx = {0, 6}

    we_hex = weekend_day_color or "#333333"
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)

    # MONTH: optional field — smaller type, same band as ENTRY, group centred
    if show_month_field:
        NUDGE_Y, SCALE = 2.5, 1.25
        m_size = 18.0 * SCALE  # smaller than ENTRY
        month_y = HEIGHT - 17.0 - (36.3 / 2.0) - (m_size * 0.35) + NUDGE_Y
        pdf.setFont("Montserrat-SemiBold", m_size)
        pdf.setFillColor(COLOR_TEXT)
        label_w = pdf.stringWidth("MONTH:", "Montserrat-SemiBold", m_size)
        underline_w = max(label_w + 40.0, 220.0) * 1.5
        ux0 = WIDTH / 2.0 - underline_w / 2.0
        pdf.drawString(ux0, month_y, "MONTH:")
        pdf.setLineWidth(1)
        pdf.line(ux0, month_y - 8.0, ux0 + underline_w, month_y - 8.0)

    for bi, (btop, bbot) in enumerate(blocks):
        # Outer rect covers header + body
        pdf.setLineWidth(1)
        pdf.setDash()
        pdf.rect(x_left, HEIGHT - bbot, x_right - x_left, bbot - btop, stroke=1, fill=0)
        body_top = btop + header_h
        # Header bottom rule
        pdf.line(x_left, HEIGHT - body_top, x_right, HEIGHT - body_top)
        # ACTIVITY + WEEK labels in header band
        pdf.setFont("Montserrat-SemiBold", 25.0)
        pdf.setFillColor(COLOR_TEXT)
        act = (activity_label or "ACTIVITY").upper()
        pdf.drawCentredString((x_left + x_div) / 2.0, HEIGHT - (btop + header_h / 2.0) - 25 * 0.35, act)
        w1 = base_week + bi * 2
        w2 = w1 + 1
        week_y = HEIGHT - (btop + header_h / 2.0) - 25 * 0.35
        pdf.drawCentredString(x_div + (7 * col_w) / 2.0, week_y, f"WEEK {w1}")
        pdf.drawCentredString(x_div + 7 * col_w + (7 * col_w) / 2.0, week_y, f"WEEK {w2}")

        body_h = bbot - body_top
        row_h = body_h / float(n_task_rows)
        # Horizontal row lines (body only)
        for r in range(1, n_task_rows):
            y = body_top + r * row_h
            pdf.line(x_left, HEIGHT - y, x_right, HEIGHT - y)
        # Vertical solid lines through HEADER + body: activity | week1 | week2
        mid_week_x = x_div + 7 * col_w
        pdf.line(x_div, HEIGHT - btop, x_div, HEIGHT - bbot)
        pdf.line(mid_week_x, HEIGHT - btop, mid_week_x, HEIGHT - bbot)
        # Dotted day dividers (body only; skip week mid which is solid)
        pdf.setDash(1, 2)
        for d in range(1, 14):
            if d == 7:
                continue
            x = x_div + d * col_w
            pdf.line(x, HEIGHT - body_top, x, HEIGHT - bbot)
        pdf.setDash()
        # Day initials centred in the FIRST body cell of each column
        pdf.setFont("Montserrat-SemiBold", 21.0)
        first_row_mid = body_top + row_h / 2.0
        for d in range(14):
            x0 = x_div + d * col_w
            init = day_inits[d % 7]
            is_we = (d % 7) in weekend_idx
            pdf.setFillColor(HexColor(we_hex) if is_we else COLOR_TEXT)
            pdf.drawCentredString(
                x0 + col_w / 2.0,
                HEIGHT - first_row_mid - 21 * 0.35,
                init,
            )
        pdf.setFillColor(COLOR_TEXT)


def draw_daily_page_geometry(pdf, page_num, focus="Top 3", indent="Checkboxes", time_diff="60 mins",
                             show_reminders=True, show_diet_plan=False, show_time_block_grid=True, show_morning_routine=False,
                             show_evening_routine=False, swap_routines=False, show_priorities=True,
                             layout="Tasks & Schedule", sched_start=6, time_fmt="24 Hour",
                             show_notes_title=True, notes_style="Lines",
                             free_notes_style="Lines",
                             page2_layout="Free Notes", page2_notes_style="Lines", page2_indent="None",
                             page2_first_label="TIME", page2_second_label="NOTES", page2_show_notes_title=True,
                             page2_show_energy=False, page2_show_weather=False,
                             page3_layout="Free Notes", page3_notes_style="Lines", page3_indent="None",
                             page3_first_label="TIME", page3_second_label="NOTES", page3_show_notes_title=True,
                             page3_show_energy=False, page3_show_weather=False,
                             daily_review_prompts=None, daily_review_ellipsis=True, daily_review_question=False,
                             daily_monthly_review_prompts=None, daily_monthly_review_ellipsis=True,
                             daily_monthly_review_question=False,
                             free_notes_indent="None", split_box_on_top=True,
                             show_energy=False, show_weather=False, daily_review_icons=False,
                             split_top_style="Lines", split_top_indent="None",
                             split_bot_style="Dots", split_bot_indent="None",
                             split_p1_style="Box", split_p1_indent="None",
                             split_p2_style="Box", split_p2_indent="None",
                             split_p3_style="Box", split_p3_indent="None",
                             learning_left_style="Dots",
                             tracking_activity_label="ACTIVITY",
                             tracking_weekend_day_color="#333333",
                             tracking_show_month=True,
                             section_id=None, entry_no=1,
                             dual_split=False, triple_split=False, learning_split=False,
                             project_mt_col="#BBBBBB"):
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)

    # Shared notebook layouts for sub-pages 1–5
    if page_num in (1, 2, 3, 4, 5):
        if layout == "Tracking":
            draw_tracking_timeline(
                pdf, page_num, entry_no=entry_no,
                activity_label=tracking_activity_label,
                weekend_day_color=tracking_weekend_day_color,
                week_start_monday=not _uses_sunday("weekly"),
                show_month_field=bool(tracking_show_month),
            )
            return
        if layout == "Project":
            draw_project_overview_body(pdf, page_num, major_tasks_col_color=project_mt_col or "#BBBBBB")
            return
        if layout == "Daily Reflection":
            # Removed from UI; keep path only for old projects
            prompts = daily_review_prompts
            draw_daily_journal_layout(
                pdf, page_num,
                prompts=prompts,
                use_ellipsis=daily_review_ellipsis,
                use_question=daily_review_question,
                use_icons=daily_review_icons,
            )
            return
        if layout == "Free Notes":
            grid_left, grid_right = 130.0, 1379.0
            grid_top, grid_bottom = float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y)
            if show_notes_title and not show_energy and not show_weather:
                pdf.setFillColor(COLOR_TEXT)
                baseline_y = (HEIGHT - (194.4 + 27.2)) + 4.0
                text_obj = pdf.beginText(130.0, baseline_y)
                text_obj.setFont("Montserrat-SemiBold", 21.75)
                text_obj.setCharSpace(title_cs(0.8))
                text_obj.textOut("NOTES")
                pdf.drawText(text_obj)
            # Margin indent only applies when body style is Lines
            body_style = free_notes_style or notes_style or "Lines"
            use_indent = free_notes_indent if body_style == "Lines" else "None"
            if show_energy or show_weather:
                draw_daily_energy_weather_header(pdf, show_energy=show_energy, show_weather=show_weather)
            draw_free_notes_body(pdf, grid_left, grid_right, float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y),
                                 style=body_style, indent=use_indent,
                                 reduce_one_line=bool(show_energy or show_weather))
            return
        if layout == "Structured Log":
            draw_daily_extra_page(
                pdf, page_num if page_num in (2, 3, 4, 5) else 2,
                extra_layout="Structured Log",
                extra_style="Lines",
                extra_indent="None",
                time_label=page2_first_label or "TIME",
                notes_label=page2_second_label or "NOTES",
                show_notes_title=False,
            )
            return
        if layout == "Split Notes":
            if triple_split:
                draw_triple_split_notes(
                    pdf, page_num,
                    styles=[split_p1_style, split_p2_style, split_p3_style],
                    indents=[split_p1_indent, split_p2_indent, split_p3_indent],
                )
            elif learning_split:
                draw_learning_split_notes(
                    pdf, page_num,
                    left_style=learning_left_style or "Dots",
                    lines_indent=free_notes_indent or "None",
                )
            elif dual_split:
                draw_dual_split_notes(
                    pdf, page_num,
                    top_style=split_top_style or "Lines",
                    top_indent=split_top_indent or "None",
                    bot_style=split_bot_style or "Dots",
                    bot_indent=split_bot_indent or "None",
                )
            else:
                draw_daily_split_notes(
                    pdf, page_num, box_on_top=bool(split_box_on_top),
                    notes_style=free_notes_style or notes_style or "Lines",
                )
            return
        # Fallback → Free Notes
        grid_left, grid_right = 130.0, 1379.0
        grid_top, grid_bottom = 233.0, 1826.5
        body_style = free_notes_style or notes_style or "Lines"
        use_indent = free_notes_indent if body_style == "Lines" else "None"
        draw_free_notes_body(pdf, grid_left, grid_right, float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y),
                             style=body_style, indent=use_indent, reduce_one_line=False)
        return

    # Pages 2–5: only used for the old dual-control path. Shared layouts
    # (Free Notes / Reflection / Structured / Split) already returned above.
    # Task/schedule layouts fall through and share page-1 geometry for all
    # five independent notebook sub-pages.
    if page_num not in (1, 2, 3, 4, 5):
        return

    # ---- Timeline Grid ----
    if layout == "Timeline Grid":
        grid_left, grid_right = 130.0, 1379.0
        grid_top, grid_bottom = 233.0, 1826.5
        usable_h = grid_bottom - grid_top
        usable_w = grid_right - grid_left
        target_cell = 35.4
        n_rows = max(1, int(round(usable_h / target_cell)))
        cell = usable_h / n_rows
        n_cols = max(1, int(round(usable_w / cell)))
        cell = usable_w / n_cols
        n_rows = max(1, int(round(usable_h / cell)))
        cell = usable_h / n_rows

        # Time margin = first 2 columns; mid vertical is column index 1
        # Third vertical line overall is column index 2 (margin divider) → solid
        margin_line_x = grid_left + 2 * cell
        mid_vert_x = grid_left + cell

        # Label occupies one full row-pair centered vertically on cell boundaries
        mid_row = n_rows // 2
        # Snap label box to whole cells so neighboring boxes stay complete
        label_row0 = max(0, mid_row - 1)
        label_row1 = min(n_rows, mid_row + 1)
        label_y0 = grid_top + label_row0 * cell
        label_y1 = grid_top + label_row1 * cell
        mid_y = (label_y0 + label_y1) / 2.0

        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(0.7)

        # Horizontals. all dotted (including 2nd); none through the label cell in the margin
        for i in range(n_rows + 1):
            y = grid_top + i * cell
            pdf.setDash(2, 3)
            # Full horizontal to the right of margin always
            pdf.line(margin_line_x, HEIGHT - y, grid_right, HEIGHT - y)
            # In margin: skip horizontals that form the interior of the label box
            if label_y0 < y < label_y1 - 0.01:
                pass  # no horizontal inside label box
            else:
                pdf.line(grid_left, HEIGHT - y, margin_line_x, HEIGHT - y)

        # Verticals
        for j in range(n_cols + 1):
            x = grid_left + j * cell
            # Third vertical (j==2) = solid margin divider; others dotted
            if j == 2:
                pdf.setDash()
            else:
                pdf.setDash(2, 3)

            if abs(x - mid_vert_x) < 0.01:
                # Complete segments above and below label box; do not enter label box
                if label_y0 > grid_top:
                    pdf.line(x, HEIGHT - grid_top, x, HEIGHT - label_y0)
                if label_y1 < grid_bottom:
                    pdf.line(x, HEIGHT - label_y1, x, HEIGHT - grid_bottom)
            else:
                pdf.line(x, HEIGHT - grid_top, x, HEIGHT - grid_bottom)

        pdf.setDash()

        SCALE = 1.25
        time_font_size = 15.5 * SCALE
        pdf.setFillColor(COLOR_TEXT)
        pdf.setFont("Montserrat-Bold", time_font_size)
        try:
            start_hour = int(sched_start)
        except Exception:
            start_hour = 12
        label = format_planner_time(start_hour, time_fmt)
        label_x = (grid_left + margin_line_x) / 2.0
        pdf.drawCentredString(label_x, HEIGHT - mid_y - time_font_size * 0.35, label)
        return

    # ---- Dot Grid ----
    if layout == "Dot Grid":
        grid_left, grid_right = 130.0, 1379.0
        grid_top, grid_bottom = float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y)
        step = 42.0
        radius = 1.35
        usable_h = grid_bottom - grid_top
        n_rows = max(1, int(round(usable_h / step)))
        step_y = usable_h / n_rows
        usable_w = grid_right - grid_left
        n_cols = max(1, int(round(usable_w / step)))
        step_x = usable_w / n_cols
        pdf.setFillColor(COLOR_BLACK)
        for i in range(n_rows + 1):
            y = grid_top + i * step_y
            for j in range(n_cols + 1):
                x = grid_left + j * step_x
                _draw_dot(pdf, x, HEIGHT - y, radius)
        return


    # Free Notes page 1
    if layout == "Free Notes":
        draw_free_notes_body(pdf, 130.0, 1379.0, float(CONTENT_TOP_Y), float(CONTENT_BOTTOM_Y),
                             style=free_notes_style or notes_style or "Lines",
                             indent=free_notes_indent if (free_notes_style or notes_style or "Lines") == "Lines" else "None")
        return

    margin_x = FREE_NOTES_MARGIN_X
    left_right = 1379.0 if layout in ("Full Tasks", "Free Notes") else 746.3
    draw_left = layout in ("Tasks & Schedule", "Full Tasks", "Free Notes", "Tasks & Notes")
    draw_sched = layout in ("Tasks & Schedule", "Full Schedule", "Schedule & Notes")
    draw_notes_right = layout in ("Tasks & Notes", "Schedule & Notes")

    if draw_left:
        if show_priorities:
            pdf.setLineWidth(2)
            pdf.setDash()
            pdf.line(132.9, HEIGHT - 233.0, left_right, HEIGHT - 233.0)

            set1_first, set1_last, set1_count = 286.2, 551.8, 6
            set1_gap = (set1_last - set1_first) / (set1_count - 1)
            set1_ys = [set1_first + i * set1_gap for i in range(set1_count)]
            pdf.setLineWidth(1)
            for y in set1_ys:
                pdf.line(132.9, HEIGHT - y, left_right, HEIGHT - y)

            circle_size, circle_x, circle_font = 33.8, 140.1, 18

            if focus == "Top 3":
                circle_gaps = [
                    (233.0 + set1_ys[0]) / 2.0,
                    (set1_ys[1] + set1_ys[2]) / 2.0,
                    (set1_ys[3] + set1_ys[4]) / 2.0,
                ]
                for idx, mid_y in enumerate(circle_gaps):
                    cy_pdf = HEIGHT - mid_y
                    pdf.circle(circle_x + circle_size / 2.0, cy_pdf, circle_size / 2.0, stroke=1, fill=0)
                    pdf.setFont("Montserrat", circle_font)
                    pdf.drawCentredString(circle_x + circle_size / 2.0, cy_pdf - circle_font * 0.35, str(idx + 1))

            elif focus == "Top 6":
                circle_gaps = [(233.0 + set1_ys[0]) / 2.0] + [
                    (set1_ys[i] + set1_ys[i + 1]) / 2.0 for i in range(5)
                ]
                for idx, mid_y in enumerate(circle_gaps):
                    cy_pdf = HEIGHT - mid_y
                    pdf.circle(circle_x + circle_size / 2.0, cy_pdf, circle_size / 2.0, stroke=1, fill=0)
                    pdf.setFont("Montserrat", circle_font)
                    pdf.drawCentredString(circle_x + circle_size / 2.0, cy_pdf - circle_font * 0.35, str(idx + 1))

            elif focus == "Priorities":
                if indent == "Numbered":
                    # Numbered priorities even when not Top 3 / Top 6
                    circle_gaps = [(233.0 + set1_ys[0]) / 2.0] + [
                        (set1_ys[i] + set1_ys[i + 1]) / 2.0 for i in range(5)
                    ]
                    for idx, mid_y in enumerate(circle_gaps):
                        cy_pdf = HEIGHT - mid_y
                        pdf.circle(circle_x + circle_size / 2.0, cy_pdf, circle_size / 2.0, stroke=1, fill=0)
                        pdf.setFont("Montserrat", circle_font)
                        pdf.drawCentredString(circle_x + circle_size / 2.0, cy_pdf - circle_font * 0.35, str(idx + 1))
                elif indent == "Margin":
                    pdf.setLineWidth(1)
                    pdf.setDash(2, 2)
                    pdf.line(margin_x, HEIGHT - 233.0, margin_x, HEIGHT - set1_ys[-1])
                    pdf.setDash()

            tasks_dash_y = 653.1
            set2_first = 711.3
            set2_count_rem_on = 11
            set2_count_rem_off = 22
        else:
            tasks_dash_y = 233.0
            set2_first = 286.2
            set2_count_rem_on = 19
            set2_count_rem_off = 30

        pdf.setLineWidth(2)
        pdf.setDash()
        pdf.line(132.9, HEIGHT - tasks_dash_y, left_right, HEIGHT - tasks_dash_y)

        need_bottom = show_reminders or (layout == "Full Tasks" and show_diet_plan)
        if need_bottom:
            set2_last = 1242.1
            set2_count = set2_count_rem_on
        else:
            set2_last = 1826.5
            set2_count = set2_count_rem_off

        set2_gap = (set2_last - set2_first) / (set2_count - 1)
        set2_ys = [set2_first + i * set2_gap for i in range(set2_count)]

        pdf.setLineWidth(1)
        for y in set2_ys:
            pdf.line(132.9, HEIGHT - y, left_right, HEIGHT - y)

        box_size, box_x = 29.0, 142.6

        if indent == "Checkboxes":
            gap_bounds = [tasks_dash_y] + set2_ys
            for i in range(set2_count):
                mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
                box_bottom = HEIGHT - mid_y - (box_size / 2.0)
                pdf.rect(box_x, box_bottom, box_size, box_size, stroke=1, fill=0)
        elif indent == "Numbered":
            circle_d = 33.8
            cx = 140.1 + circle_d / 2.0
            pdf.setFont("Montserrat", 18)
            gap_bounds = [tasks_dash_y] + set2_ys
            for i in range(set2_count):
                mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
                cy = HEIGHT - mid_y
                pdf.setLineWidth(1)
                pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
                pdf.drawCentredString(cx, cy - 18 * 0.35, str(i + 1))
        elif indent == "Margin":
            pdf.setLineWidth(1)
            pdf.setDash(2, 2)
            pdf.line(margin_x, HEIGHT - tasks_dash_y, margin_x, HEIGHT - set2_ys[-1])
            pdf.setDash()

        if layout == "Full Tasks" and show_diet_plan and show_reminders:
            # Diet Plan LEFT, Reminders RIGHT
            rem_h, rem_y_top = 477.7, 1348.8
            pdf.setLineWidth(1)
            pdf.setDash()
            pdf.rect(132.9, HEIGHT - rem_y_top - rem_h, 613.4, rem_h, stroke=1, fill=0)
            draw_diet_plan_reminders(pdf, 132.9, rem_y_top, 613.4, rem_h)
            pdf.rect(784.3, HEIGHT - rem_y_top - rem_h, 1379.0 - 784.3, rem_h, stroke=1, fill=0)
        elif layout == "Full Tasks" and show_diet_plan and not show_reminders:
            rem_x, rem_y_top = 132.9, 1348.8
            rem_w = left_right - 132.9
            rem_h = 477.7
            pdf.setLineWidth(1)
            pdf.setDash()
            pdf.rect(rem_x, HEIGHT - rem_y_top - rem_h, rem_w, rem_h, stroke=1, fill=0)
            draw_diet_plan_reminders(pdf, rem_x, rem_y_top, rem_w, rem_h, align_droplets_to_lines=True)
        elif show_reminders:
            rem_w = (left_right - 132.9) if layout == "Full Tasks" else 613.4
            rem_h = 477.7
            rem_x, rem_y_top = 132.9, 1348.8
            pdf.setLineWidth(1)
            pdf.setDash()
            pdf.rect(rem_x, HEIGHT - rem_y_top - rem_h, rem_w, rem_h, stroke=1, fill=0)
            if show_diet_plan and layout in ("Tasks & Schedule", "Tasks & Notes"):
                draw_diet_plan_reminders(pdf, rem_x, rem_y_top, rem_w, rem_h)

    # Notes column can still draw when there is no schedule (e.g. Tasks & Notes)
    if not draw_sched and not draw_notes_right:
        return

    sched_left = 130.0 if layout in ("Full Schedule", "Schedule & Notes") else 784.3
    sched_right = 746.3 if layout == "Schedule & Notes" else 1379.0

    if draw_sched:
        shift_v = 36.0 if time_diff == "30 mins" else 0.0
        v1 = sched_left + (836.5 - 784.3) + shift_v
        v2 = sched_left + (860.6 - 784.3) + shift_v
        gap = 2.0

        set3_first, set3_last, set3_count = 286.2, 1826.5, 30
        set3_gap = (set3_last - set3_first) / (set3_count - 1)

        top_routine_name = None
        bottom_routine_name = None

        if show_morning_routine and not swap_routines:
            top_routine_name = "MORNING ROUTINE"
        elif show_evening_routine and swap_routines:
            top_routine_name = "EVENING ROUTINE"

        if show_evening_routine and not swap_routines:
            bottom_routine_name = "EVENING ROUTINE"
        elif show_morning_routine and swap_routines:
            bottom_routine_name = "MORNING ROUTINE"

        pdf.setLineWidth(2)
        pdf.setDash()
        pdf.line(sched_left, HEIGHT - 233.0, sched_right, HEIGHT - 233.0)

        pdf.setLineWidth(1)
        for i in range(set3_count):
            y = set3_first + i * set3_gap
            y_pdf = HEIGHT - y

            if (i + 1) % 2 == 1:
                if show_time_block_grid:
                    pdf.setDash(3, 3)
                    pdf.line(sched_left, y_pdf, v1 - gap, y_pdf)
                    pdf.line(v1 + gap, y_pdf, v2 - gap, y_pdf)
                    pdf.line(v2 + gap, y_pdf, sched_right, y_pdf)
                else:
                    pdf.setDash(3, 3)
                    pdf.line(sched_left, y_pdf, sched_right, y_pdf)
            else:
                pdf.setDash()
                pdf.line(sched_left, y_pdf, sched_right, y_pdf)

        if show_time_block_grid:
            pdf.setLineWidth(1)
            pdf.setDash(3, 3)
            pdf.line(v1, HEIGHT - 233.0, v1, HEIGHT - 1826.5)
            pdf.line(v2, HEIGHT - 233.0, v2, HEIGHT - 1826.5)
            pdf.setDash()
        else:
            if indent == "Margin":
                pdf.setLineWidth(1)
                pdf.setDash(2, 2)
                pdf.line(v1, HEIGHT - 233.0, v1, HEIGHT - 1826.5)
                pdf.setDash()

        if top_routine_name or bottom_routine_name:
            pdf.setFillColor(COLOR_TEXT)
            SCALE = 1.25
            routine_font = 17.4 * SCALE
            pdf.setFont("Montserrat-SemiBold", routine_font)
            ref_x = v2 if show_time_block_grid else v1
            text_x = ref_x + 18.0
            if top_routine_name:
                mid_y_top = (233.0 + set3_first) / 2.0
                pdf.drawString(text_x, HEIGHT - mid_y_top - (routine_font * 0.35), top_routine_name)
            if bottom_routine_name:
                y_third_to_last = set3_last - (2 * set3_gap)
                y_second_to_last = set3_last - set3_gap
                mid_y_bot = (y_third_to_last + y_second_to_last) / 2.0
                pdf.drawString(text_x, HEIGHT - mid_y_bot - (routine_font * 0.35), bottom_routine_name)

    # ---- NOTES column (right) for Tasks & Notes / Schedule & Notes ----
    if draw_notes_right:
        notes_left, notes_right = 784.3, 1379.0
        notes_top, notes_bottom = 233.0, 1826.5
        style = notes_style or "Lines"
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setFillColor(COLOR_BLACK)

        if style == "Grid":
            usable_h = notes_bottom - notes_top
            usable_w = notes_right - notes_left
            target_cell = 35.4
            n_rows = max(1, int(round(usable_h / target_cell)))
            cell = usable_h / n_rows
            n_cols = max(1, int(round(usable_w / cell)))
            cell = usable_w / n_cols
            n_rows = max(1, int(round(usable_h / cell)))
            cell = usable_h / n_rows
            pdf.setLineWidth(0.7)
            pdf.setDash(2, 3)
            for i in range(n_rows + 1):
                y = notes_top + i * cell
                pdf.line(notes_left, HEIGHT - y, notes_right, HEIGHT - y)
            for j in range(n_cols + 1):
                x = notes_left + j * cell
                pdf.line(x, HEIGHT - notes_top, x, HEIGHT - notes_bottom)
            pdf.setDash()

        elif style == "Dots":
            step = 42.0
            radius = 1.35
            usable_h = notes_bottom - notes_top
            n_rows = max(1, int(round(usable_h / step)))
            step_y = usable_h / n_rows
            usable_w = notes_right - notes_left
            n_cols = max(1, int(round(usable_w / step)))
            step_x = usable_w / n_cols
            for i in range(n_rows + 1):
                y = notes_top + i * step_y
                for j in range(n_cols + 1):
                    x = notes_left + j * step_x
                    _draw_dot(pdf, x, HEIGHT - y, radius)

        else:  # Lines
            pdf.setLineWidth(2)
            pdf.setDash()
            pdf.line(notes_left, HEIGHT - notes_top, notes_right, HEIGHT - notes_top)
            y_start, y_end = 286.2, notes_bottom
            n_lines = 28
            gap = (y_end - y_start) / (n_lines - 1)
            pdf.setLineWidth(1)
            for i in range(n_lines):
                y = y_start + i * gap
                pdf.line(notes_left, HEIGHT - y, notes_right, HEIGHT - y)


def draw_tasks_title(pdf, page_num, focus="Top 3", indent="Checkboxes"):
    """Monthly / Weekly / Quarterly tasks. original layout, checkboxes at daily-plan x."""
    if page_num not in [10, 11, 12]:
        return

    SCALE = 1.25
    font_size = 20.0 * SCALE
    pdf.setFillColor(COLOR_TEXT)
    text_obj = pdf.beginText(130.0, HEIGHT - 139.0 - font_size)
    text_obj.setFont("Montserrat", font_size)
    text_obj.setCharSpace(title_cs(0.8))
    text_obj.textOut("TASKS")
    pdf.drawText(text_obj)

    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    y_start, y_end, num_intervals = 180.2, 1826.5, 31
    gap = (y_end - y_start) / num_intervals
    ys = [y_start + i * gap for i in range(num_intervals + 1)]
    for y in ys:
        pdf.line(130.0, HEIGHT - y, 1379.0, HEIGHT - y)

    # Indent overlays — same x as daily free notes (142.6 / 140.1).
    # Markers sit in the gap above each writing row (between consecutive lines), never on a line.
    box_size, box_x = 29.0, 142.6
    if indent == "Checkboxes":
        for i in range(num_intervals):
            mid_y = (ys[i] + ys[i + 1]) / 2.0
            pdf.rect(box_x, HEIGHT - mid_y - box_size / 2.0, box_size, box_size, stroke=1, fill=0)
    elif indent == "Numbered":
        circle_d = 33.8
        cx = 140.1 + circle_d / 2.0
        pdf.setFont("Montserrat", 18)
        for i in range(num_intervals):
            mid_y = (ys[i] + ys[i + 1]) / 2.0
            cy = HEIGHT - mid_y
            pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
            pdf.drawCentredString(cx, cy - 18 * 0.35, str(i + 1))
    elif indent == "Margin":
        margin_x = 183.0 + 40.0 + 80.0 - 30.0
        pdf.setLineWidth(1)
        pdf.setDash(2, 2)
        pdf.line(margin_x, HEIGHT - ys[0], margin_x, HEIGHT - ys[-1])
        pdf.setDash()



def draw_notes_lines(pdf, page_num, style="Lines", indent="None", show_notes_title=False):
    """Monthly / Weekly / Quarterly notes.

    Original line region preserved (180.2 → 1826.5). Body style and indent
    are optional overlays only. no Notes title is drawn.
    """
    if page_num not in [7, 8]:
        return

    grid_left, grid_right = 130.0, 1379.0
    y_start, y_end = 180.2, 1826.5
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)

    style = style or "Lines"
    if style == "Blank":
        return

    if style == "Grid":
        usable_h = y_end - y_start
        usable_w = grid_right - grid_left
        target_cell = 35.4
        n_rows = max(1, int(round(usable_h / target_cell)))
        cell_y = usable_h / n_rows
        n_cols = max(1, int(round(usable_w / cell_y)))
        cell_x = usable_w / n_cols
        pdf.setLineWidth(0.7)
        pdf.setDash(2, 3)
        for i in range(n_rows + 1):
            y = y_start + i * cell_y
            pdf.line(grid_left, HEIGHT - y, grid_right, HEIGHT - y)
        for j in range(n_cols + 1):
            x = grid_left + j * cell_x
            pdf.line(x, HEIGHT - y_start, x, HEIGHT - y_end)
        pdf.setDash()
        return

    if style == "Dots":
        step = 42.0
        radius = 1.35
        usable_h = y_end - y_start
        n_rows = max(1, int(round(usable_h / step)))
        step_y = usable_h / n_rows
        usable_w = grid_right - grid_left
        n_cols = max(1, int(round(usable_w / step)))
        step_x = usable_w / n_cols
        for i in range(n_rows + 1):
            y = y_start + i * step_y
            for j in range(n_cols + 1):
                x = grid_left + j * step_x
                _draw_dot(pdf, x, HEIGHT - y, radius)
        return

    # Lines. original spacing
    pdf.setLineWidth(1)
    pdf.setDash()
    num_intervals = 31
    gap = (y_end - y_start) / num_intervals
    ys = [y_start + i * gap for i in range(num_intervals + 1)]
    for y in ys:
        pdf.line(grid_left, HEIGHT - y, grid_right, HEIGHT - y)

    # Indent overlays — same x as daily free notes (142.6 / 140.1).
    # Markers sit in the gap ABOVE each writing line (between consecutive lines),
    # never centered on a line stroke. First marker is between ys[0] and ys[1].
    box_size, box_x = 29.0, 142.6
    margin_x = 183.0 + 40.0 + 80.0 - 30.0  # 30 px backwards from the previous indent position
    if indent == "Checkboxes":
        for i in range(num_intervals):
            mid_y = (ys[i] + ys[i + 1]) / 2.0
            pdf.rect(box_x, HEIGHT - mid_y - box_size / 2.0, box_size, box_size, stroke=1, fill=0)
    elif indent == "Numbered":
        circle_d = 33.8
        cx = 140.1 + circle_d / 2.0
        pdf.setFont("Montserrat", 18)
        for i in range(num_intervals):
            mid_y = (ys[i] + ys[i + 1]) / 2.0
            cy = HEIGHT - mid_y
            pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
            pdf.drawCentredString(cx, cy - 18 * 0.35, str(i + 1))
    elif indent == "Margin":
        pdf.setLineWidth(1)
        pdf.setDash(2, 2)
        pdf.line(margin_x, HEIGHT - ys[0], margin_x, HEIGHT - ys[-1])
        pdf.setDash()



def draw_this_month_title(pdf, page_num):
    # Page 4 is a Smart Notebook sub-page, not the retired monthly calendar.
    # Do not draw the legacy "THIS MONTH" label on every section's fourth page.
    if page_num == 18:
        # Finance: one of the two main headings. apply tracking bump
        font_size = 20.0 * 1.25
        pdf.setFillColor(COLOR_SUBTEXT)
        text_obj = pdf.beginText(130.0, HEIGHT - 147.0 - font_size)
        text_obj.setFont("Montserrat", font_size)
        text_obj.setCharSpace(title_cs(0.0))
        text_obj.textOut("THIS MONTH")
        pdf.drawText(text_obj)


def draw_meal_plan_elements(pdf, current_date, page_num, weekend_date_color=None):
    if page_num == 14:
        SCALE = 1.25
        pdf.setFillColor(COLOR_TEXT)
        font_size_header = 20.0 * SCALE
        def _meal_title(x, y_top, label):
            to = pdf.beginText(x, HEIGHT - y_top - font_size_header)
            to.setFont("Montserrat-SemiBold", font_size_header)
            to.setCharSpace(title_cs(0.0))
            to.textOut(label)
            pdf.drawText(to)
        _meal_title(130.0, 139.0, "MEALS")
        _meal_title(784.3, 139.0, "GROCERIES")
        _meal_title(784.3, 1313.4, "NOTES")

        # ---- MEALS column geometry ----
        # Horizontal rules (left column only): 180.2, 450.3, 650.5, 885.7, … → 1826.5
        meals_ys = [180.2, 450.3, 650.5, 885.7, 1120.9, 1356.1, 1591.3, 1826.5]
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        pdf.setDash()
        for y in meals_ys:
            pdf.line(130.0, HEIGHT - y, 746.3, HEIGHT - y)
        # Vertical dividers
        pdf.line(171.2, HEIGHT - 180.2, 171.2, HEIGHT - 1826.5)
        pdf.line(746.3, HEIGHT - 180.2, 746.3, HEIGHT - 1826.5)

        # Day labels (rotated) between meal rows
        font_size_days = 18.0 * SCALE
        pdf.setFont("Montserrat", font_size_days)
        mid_x = (130.0 + 171.2) / 2.0
        days = planner_weekday_abbrs()
        week_start = get_week_start(current_date)
        we_hex = weekend_date_color or PLANNER_LIST_WEEKEND_DATE_COLOR or "#333333"
        for i in range(7):
            d = week_start + datetime.timedelta(days=i)
            day_str = f"{days[i]}  {d.strftime('%d')}"
            mid_y_pdf = HEIGHT - ((meals_ys[i] + meals_ys[i + 1]) / 2.0)
            pdf.setFillColor(HexColor(we_hex) if d.weekday() >= 5 else COLOR_TEXT)
            pdf.saveState()
            pdf.translate(mid_x, mid_y_pdf)
            pdf.rotate(90)
            pdf.drawCentredString(0, -font_size_days * 0.35, day_str)
            pdf.restoreState()

        # ---- GROCERIES column: all solid lines 784.3–1379, evenly spaced 180.2 → 1273.4 ----
        groc_first, groc_last = 180.2, 1273.4
        groc_intervals = 21  # → 22 lines
        groc_gap = (groc_last - groc_first) / groc_intervals
        groc_ys = [groc_first + i * groc_gap for i in range(groc_intervals + 1)]
        pdf.setLineWidth(1)
        pdf.setDash()
        for y in groc_ys:
            pdf.line(784.3, HEIGHT - y, 1379.0, HEIGHT - y)

        # Checkboxes 29×29 at x=791.3, centered between consecutive grocery lines
        box_size = 29.0
        box_x = 791.3
        for i in range(len(groc_ys) - 1):
            mid_y = (groc_ys[i] + groc_ys[i + 1]) / 2.0
            box_bottom = HEIGHT - mid_y - (box_size / 2.0)
            pdf.rect(box_x, box_bottom, box_size, box_size, stroke=1, fill=0)

        # ---- NOTES box ----
        # 594.7 × 470.4 at x=784.3, y=1356.1 (top-down y)
        notes_w, notes_h = 594.7, 470.4
        notes_x, notes_y_top = 784.3, 1356.1
        pdf.setLineWidth(1)
        pdf.setDash()
        pdf.rect(notes_x, HEIGHT - notes_y_top - notes_h, notes_w, notes_h, stroke=1, fill=0)


def draw_wellness_tracker_elements(pdf, current_date, page_num, weekend_date_color=None):
    if page_num == 15:
        SCALE = 1.25
        pdf.setFillColor(COLOR_TEXT)
        font_size = 20.0 * SCALE
        text_obj = pdf.beginText(130.0, HEIGHT - 139.0 - font_size)
        text_obj.setFont("Montserrat", font_size)
        text_obj.setCharSpace(title_cs(0.0))
        text_obj.textOut("THIS WEEK")
        pdf.drawText(text_obj)
        def _well_center(cx, label):
            cs = title_cs(0.0)
            w = pdf.stringWidth(label, "Montserrat-SemiBold", font_size) + cs * max(len(label) - 1, 0)
            to = pdf.beginText(cx - w / 2.0, HEIGHT - 186.7 - font_size)
            to.setFont("Montserrat-SemiBold", font_size)
            to.setCharSpace(cs)
            to.textOut(label)
            pdf.drawText(to)
        _well_center((171.2 + 771.2) / 2.0, "EXERCISE")
        _well_center((771.2 + 1141.2) / 2.0, "HABITS")
        _well_center((1141.2 + 1379.0) / 2.0, "WATER")

        # ---- Grid geometry ----
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        pdf.setDash()
        # Border / horizontal rules
        h_borders = [180.2, 224.9, 1826.5]
        h_rows = [224.9, 453.8, 682.5, 911.3, 1140.1, 1368.9, 1597.7]
        for y in sorted(set(h_borders + h_rows)):
            pdf.line(130.0, HEIGHT - y, 1379.0, HEIGHT - y)
        # Vertical rules (do not draw x=1379)
        for vx in (171.2, 771.2, 1141.2):
            pdf.line(vx, HEIGHT - 180.2, vx, HEIGHT - 1826.5)

        # Day labels (rotated)
        font_size_days = 18.0 * SCALE
        pdf.setFont("Montserrat", font_size_days)
        mid_x = (130.0 + 171.2) / 2.0
        y_lines = [180.2, 224.9, 453.8, 682.5, 911.3, 1140.1, 1368.9, 1597.7, 1826.5]
        days = planner_weekday_abbrs()
        week_start = get_week_start(current_date)
        we_hex = weekend_date_color or PLANNER_LIST_WEEKEND_DATE_COLOR or "#333333"
        for i in range(7):
            d = week_start + datetime.timedelta(days=i)
            day_str = f"{days[i]}  {d.strftime('%d')}"
            mid_y_pdf = HEIGHT - ((y_lines[i + 1] + y_lines[i + 2]) / 2.0)
            pdf.setFillColor(HexColor(we_hex) if d.weekday() >= 5 else COLOR_TEXT)
            pdf.saveState()
            pdf.translate(mid_x, mid_y_pdf)
            pdf.rotate(90)
            pdf.drawCentredString(0, -font_size_days * 0.35, day_str)
            pdf.restoreState()

        # ---- Water icons (8 per day-row, 2×4 grid) ----
        # Source height 415 → 10% = 41.5 (same resize approach as top-bar icons)
        water_path = os.path.join("png_icons", "water.png")
        if os.path.exists(water_path):
            cache_key = water_path + "|h41.5"
            if cache_key not in ICON_CACHE or not os.path.exists(ICON_CACHE[cache_key].get("reader", "")):
                try:
                    img_pil = Image.open(water_path).convert("RGBA")
                    alpha_channel = img_pil.split()[-1]
                    bbox = alpha_channel.getbbox()
                    if bbox:
                        img_pil = img_pil.crop(bbox)
                    opt_h = 128
                    opt_w = int(opt_h * (img_pil.width / float(img_pil.height)))
                    img_pil = img_pil.resize((opt_w, opt_h), Image.Resampling.LANCZOS)
                    temp_file = "temp_png_icons_water.png"
                    img_pil.save(temp_file, format="PNG")
                    ICON_CACHE[cache_key] = {
                        "reader": temp_file,
                        "ratio": img_pil.width / float(img_pil.height),
                    }
                except Exception:
                    cache_key = None

            if cache_key and cache_key in ICON_CACHE:
                cached = ICON_CACHE[cache_key]
                icon_h = 415.0 * 0.10  # 41.5
                icon_w = icon_h * cached["ratio"]
                # Seven WATER boxes. Center each complete 4×2 icon group
                # mathematically inside its own box.
                band_tops = [224.9, 453.8, 682.5, 911.3, 1140.1, 1368.9, 1597.7]
                band_bottoms = [453.8, 682.5, 911.3, 1140.1, 1368.9, 1597.7, 1826.5]

                right_left = 1141.2
                right_right = 1379.0
                box_center_x = (right_left + right_right) / 2.0

                # Preserve the original icon spacing/layout:
                # original X-center offsets around the group center = ±70.55, ±23.55
                # original Y-center offsets around the group center = ±30.8
                x_offsets = [-70.55, -23.55, 23.55, 70.55]
                y_offsets = [-30.8, 30.8]

                for top, bottom in zip(band_tops, band_bottoms):
                    box_center_y = (top + bottom) / 2.0

                    for y_offset in y_offsets:
                        cy = box_center_y + y_offset
                        for x_offset in x_offsets:
                            cx = box_center_x + x_offset

                            # (cx, cy) is the icon center in top-down coordinates.
                            pdf.drawImage(
                                cached["reader"],
                                cx - icon_w / 2.0,
                                HEIGHT - cy - icon_h / 2.0,
                                width=icon_w,
                                height=icon_h,
                                mask="auto",
                            )


# English defaults for user-editable PDF fields (prompts / habits). Only these
# are allowed through the translator; any edited value is drawn as typed.
_DEFAULT_USER_PDF_TEXT = frozenset({
    # Daily reflection
    "How did today feel",
    "What went well today",
    "What did I learn today",
    "How can tomorrow be better",
    "How am I feeling right now",
    "What did I move forward today",
    "What insight am I taking with me",
    "What will I do differently tomorrow",
    # Weekly reflection
    "What went well this week",
    "What was tough about this week",
    "What am I most grateful for from this week",
    "How did this week feel overall",
    "What progress stood out this week",
    "What drained or distracted me",
    "What will I focus on next week",
    # Monthly reflection
    "What did I get done this month",
    "What did I learn from this month",
    "What am I most grateful for from this month",
    "How did this month shape me",
    "What meaningful progress did I make",
    "What patterns held me back",
    "What intention will guide next month",
    # Quarterly reflection
    "What did I accomplish this quarter",
    "What lessons did I learn from this quarter",
    "What good habits did I start/maintain this quarter",
    "What bad habits did I stop this quarter",
    # Habits block
    "Habits I want to",
    "Keep",
    "Adjust",
    "Drop",
    "Start",
    "Stop",
})


def _strip_user_pdf_ending(raw):
    base = (raw or "").rstrip()
    while base.endswith("...") or base.endswith("?"):
        if base.endswith("..."):
            base = base[:-3].rstrip()
        elif base.endswith("?"):
            base = base[:-1].rstrip()
    return base


def _is_default_user_pdf_text(raw):
    base = _strip_user_pdf_ending(raw)
    if not base:
        return False
    if base in _DEFAULT_USER_PDF_TEXT:
        return True
    # Habits column labels are drawn uppercased
    if base.upper() in {s.upper() for s in _DEFAULT_USER_PDF_TEXT}:
        # Only treat as default if it matches a known default ignoring case
        return any(base.lower() == s.lower() for s in _DEFAULT_USER_PDF_TEXT)
    return False


def _text_out_user(text_obj, text):
    """Draw user-editable PDF text: translate only unchanged defaults."""
    global _BYPASS_TRANSLATION
    if _is_default_user_pdf_text(text):
        text_obj.textOut(text)
        return
    prev = _BYPASS_TRANSLATION
    _BYPASS_TRANSLATION = True
    try:
        text_obj.textOut(text)
    finally:
        _BYPASS_TRANSLATION = prev


def _draw_centred_user(pdf, x, y, text):
    """Centred user-editable label (e.g. habits columns)."""
    global _BYPASS_TRANSLATION
    if _is_default_user_pdf_text(text):
        pdf.drawCentredString(x, y, text)
        return
    prev = _BYPASS_TRANSLATION
    _BYPASS_TRANSLATION = True
    try:
        pdf.drawCentredString(x, y, text)
    finally:
        _BYPASS_TRANSLATION = prev


def _finish_prompt_text(raw, use_ellipsis=True, use_question=False):
    base = (raw or "").rstrip()
    while base.endswith("...") or base.endswith("?"):
        if base.endswith("..."):
            base = base[:-3].rstrip()
        elif base.endswith("?"):
            base = base[:-1].rstrip()
    if use_question:
        return base + "?"
    if use_ellipsis:
        return base + "..."
    return base


def _draw_habits_box(pdf, box_top, box_bottom, left, right, col_labels):
    """Three-column habits box from box_top to box_bottom (canvas y)."""
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)
    pdf.setLineWidth(1)
    pdf.setDash()
    h = box_bottom - box_top
    if h <= 1:
        return
    pdf.rect(left, HEIGHT - box_bottom, right - left, h, stroke=1, fill=0)
    col_w = (right - left) / 3.0
    for i in range(1, 3):
        x = left + i * col_w
        pdf.line(x, HEIGHT - box_top, x, HEIGHT - box_bottom)
    # Header labels centred in each column
    font_size = 20.0 * 1.25
    pdf.setFont("Montserrat-SemiBold", font_size)
    label_y = HEIGHT - (box_top + 28.0) - font_size * 0.15
    for i, lab in enumerate(col_labels[:3]):
        cx = left + (i + 0.5) * col_w
        _draw_centred_user(pdf, cx, label_y, (lab or "").upper())
    # Light rule under labels
    rule_y = box_top + 42.0
    if rule_y < box_bottom - 8:
        pdf.line(left, HEIGHT - rule_y, right, HEIGHT - rule_y)


def draw_weekly_review_elements(pdf, page_num, prompts=None, use_ellipsis=True, use_question=False,
                                weekend_date_color=None, habits_label=None, habits_cols=None):
    if page_num != 16:
        return
    SCALE = 1.25
    font_size = 20.0 * SCALE
    pdf.setFillColor(COLOR_TEXT)
    defaults = [
        "What went well this week",
        "What was tough about this week",
        "What am I most grateful for from this week",
    ]
    prompts = list(prompts) if prompts else defaults
    while len(prompts) < 3:
        prompts.append(defaults[len(prompts)])
    finished = [_finish_prompt_text(p, use_ellipsis, use_question) for p in prompts[:3]]
    habits_label = habits_label if habits_label is not None else "Habits I want to"
    col_labels = list(habits_cols) if habits_cols else ["Keep", "Adjust", "Drop"]
    while len(col_labels) < 3:
        col_labels.append(["Keep", "Adjust", "Drop"][len(col_labels)])

    # Equal gaps between 4 blocks (3 prompts + habits). Habits box fills
    # remaining space and MUST end exactly at page_bottom (1826.5).
    page_bottom = 1826.5
    left, right = 130.0, 1379.0
    line_gap = (498.7 - 180.2) / 6.0
    n_lines = 6  # one fewer writing line per prompt block
    writing_span = (n_lines - 1) * line_gap
    prompt_offset = 45.0
    content_top = 180.2
    prompt_block_h = prompt_offset + writing_span
    habits_label_h = prompt_offset
    min_box_h = 200.0
    available = page_bottom - content_top - 3 * prompt_block_h - habits_label_h
    # Equal inter-block gaps; leftover height becomes the habits box (never past bottom).
    inter = min(48.0, max(14.0, (available - min_box_h) / 3.0))
    box_h = available - 3 * inter
    if box_h < min_box_h:
        inter = max(10.0, (available - min_box_h) / 3.0)
        box_h = available - 3 * inter
    block_starts = []
    y = content_top
    for i in range(3):
        block_starts.append(y)
        y = y + prompt_block_h + inter
    habits_y = y
    box_top = habits_y + habits_label_h
    # Clamp so the box never extends past page_bottom
    if box_top + box_h > page_bottom:
        box_h = max(40.0, page_bottom - box_top)
    box_bottom = box_top + box_h  # == page_bottom when math is clean
    if box_bottom > page_bottom:
        box_bottom = page_bottom

    for i in range(3):
        prompt_y = block_starts[i]
        text_obj = pdf.beginText(left, HEIGHT - prompt_y - font_size)
        text_obj.setFont("Montserrat", font_size)
        text_obj.setCharSpace(title_cs(0.0))
        _text_out_user(text_obj, finished[i])
        pdf.drawText(text_obj)
        start_y = prompt_y + prompt_offset
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        for j in range(n_lines):
            ly = start_y + j * line_gap
            pdf.line(left, HEIGHT - ly, right, HEIGHT - ly)

    pdf.setFillColor(COLOR_TEXT)
    text_obj = pdf.beginText(left, HEIGHT - habits_y - font_size)
    text_obj.setFont("Montserrat", font_size)
    text_obj.setCharSpace(title_cs(0.0))
    hl = (habits_label or "Habits I want to").rstrip()
    if not hl.endswith("...") and not hl.endswith(":"):
        hl = hl + "..."
    _text_out_user(text_obj, hl)
    pdf.drawText(text_obj)
    _draw_habits_box(pdf, box_top, box_bottom, left, right, col_labels)



def draw_monthly_review_elements(pdf, page_num, prompts=None, use_ellipsis=True, use_question=False,
                                 habits_label=None, habits_cols=None):
    if page_num != 17:
        return
    SCALE = 1.25
    font_size = 20.0 * SCALE
    pdf.setFillColor(COLOR_TEXT)
    defaults = [
        "What did I get done this month",
        "What did I learn from this month",
        "What am I most grateful for from this month",
    ]
    prompts = list(prompts) if prompts else defaults
    while len(prompts) < 3:
        prompts.append(defaults[len(prompts)])
    finished = [_finish_prompt_text(p, use_ellipsis, use_question) for p in prompts[:3]]
    habits_label = habits_label if habits_label is not None else "Habits I want to"
    col_labels = list(habits_cols) if habits_cols else ["Keep", "Start", "Stop"]
    while len(col_labels) < 3:
        col_labels.append(["Keep", "Start", "Stop"][len(col_labels)])

    # Equal gaps between 4 blocks (3 prompts + habits). Habits box fills
    # remaining space and MUST end exactly at page_bottom (1826.5).
    page_bottom = 1826.5
    left, right = 130.0, 1379.0
    line_gap = (498.7 - 180.2) / 6.0
    n_lines = 6  # one fewer writing line per prompt block
    writing_span = (n_lines - 1) * line_gap
    prompt_offset = 45.0
    content_top = 180.2
    prompt_block_h = prompt_offset + writing_span
    habits_label_h = prompt_offset
    min_box_h = 200.0
    available = page_bottom - content_top - 3 * prompt_block_h - habits_label_h
    # Equal inter-block gaps; leftover height becomes the habits box (never past bottom).
    inter = min(48.0, max(14.0, (available - min_box_h) / 3.0))
    box_h = available - 3 * inter
    if box_h < min_box_h:
        inter = max(10.0, (available - min_box_h) / 3.0)
        box_h = available - 3 * inter
    block_starts = []
    y = content_top
    for i in range(3):
        block_starts.append(y)
        y = y + prompt_block_h + inter
    habits_y = y
    box_top = habits_y + habits_label_h
    # Clamp so the box never extends past page_bottom
    if box_top + box_h > page_bottom:
        box_h = max(40.0, page_bottom - box_top)
    box_bottom = box_top + box_h  # == page_bottom when math is clean
    if box_bottom > page_bottom:
        box_bottom = page_bottom

    for i in range(3):
        prompt_y = block_starts[i]
        text_obj = pdf.beginText(left, HEIGHT - prompt_y - font_size)
        text_obj.setFont("Montserrat", font_size)
        text_obj.setCharSpace(title_cs(0.0))
        _text_out_user(text_obj, finished[i])
        pdf.drawText(text_obj)
        start_y = prompt_y + prompt_offset
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        for j in range(n_lines):
            ly = start_y + j * line_gap
            pdf.line(left, HEIGHT - ly, right, HEIGHT - ly)

    pdf.setFillColor(COLOR_TEXT)
    text_obj = pdf.beginText(left, HEIGHT - habits_y - font_size)
    text_obj.setFont("Montserrat", font_size)
    text_obj.setCharSpace(title_cs(0.0))
    hl = (habits_label or "Habits I want to").rstrip()
    if not hl.endswith("...") and not hl.endswith(":"):
        hl = hl + "..."
    _text_out_user(text_obj, hl)
    pdf.drawText(text_obj)
    _draw_habits_box(pdf, box_top, box_bottom, left, right, col_labels)



def draw_quarterly_reflection_elements(pdf, page_num, prompts=None, use_ellipsis=True, use_question=False):
    """Quarterly Reflection (page 9): score circles + 4 equal prompt blocks."""
    if page_num != 9:
        return
    SCALE = 1.25
    font_size = 20.0 * SCALE
    left, right = 130.0, 1379.0
    page_bottom = 1826.5
    pdf.setFillColor(COLOR_TEXT)

    # Quarterly Score + 5 energy-style circles (SemiBold label only; centred as a group)
    score_y = 150.0  # very slightly higher
    score_label = "QUARTERLY SCORE:"
    diameter = 27.0
    gap_label_circle = 23.0
    gap_circles = 16.0
    label_w = pdf.stringWidth(score_label, "Montserrat-SemiBold", font_size) + title_cs(0.0) * max(len(score_label) - 1, 0)
    group_w = label_w + gap_label_circle + 5 * diameter + 4 * gap_circles
    group_left = (left + right - group_w) / 2.0
    text_obj = pdf.beginText(group_left, HEIGHT - score_y - font_size)
    text_obj.setFont("Montserrat-SemiBold", font_size)
    text_obj.setCharSpace(title_cs(0.0))
    text_obj.textOut(score_label)
    pdf.drawText(text_obj)
    x = group_left + label_w + gap_label_circle
    cy = HEIGHT - score_y - font_size * 0.55
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1.2)
    for n in range(1, 6):
        cx = x + diameter / 2.0
        pdf.circle(cx, cy, diameter / 2.0, stroke=1, fill=0)
        pdf.setFont("Montserrat", 15.0)
        pdf.setFillColor(COLOR_TEXT)
        pdf.drawCentredString(cx, cy - 15.0 * 0.35, str(n))
        x += diameter + gap_circles

    # Compact score band, then 4 equal prompt blocks ending at 1826.5
    line_gap = (498.7 - 180.2) / 6.0
    after_score = score_y + 26.0 + line_gap
    defaults = [
        "What did I accomplish this quarter",
        "What lessons did I learn from this quarter",
        "What good habits did I start/maintain this quarter",
        "What bad habits did I stop this quarter",
    ]
    prompts = list(prompts) if prompts else defaults
    while len(prompts) < 4:
        prompts.append(defaults[len(prompts)])
    finished = [_finish_prompt_text(p, use_ellipsis, use_question) for p in prompts[:4]]

    n_blocks = 4
    prompt_offset = 45.0
    remaining = page_bottom - after_score
    # Reserve equal, visible inter-block gaps FIRST so lines never collapse them.
    # Freed space from fewer lines on the last two blocks increases those gaps.
    min_inter = max(40.0, line_gap * 0.75)
    avail_for_lines = remaining - n_blocks * prompt_offset - (n_blocks - 1) * min_inter
    # (n-1) * line_gap * n_blocks <= avail_for_lines
    n_lines_base = max(3, int(avail_for_lines / (n_blocks * line_gap)) + 1)
    # Last two blocks: one fewer writing line each
    n_lines_list = [n_lines_base, n_lines_base, max(3, n_lines_base - 1), max(3, n_lines_base - 1)]
    spans = [(n - 1) * line_gap for n in n_lines_list]
    used_fixed = n_blocks * prompt_offset + sum(spans)
    while used_fixed > remaining - (n_blocks - 1) * min_inter and min(n_lines_list) > 3:
        # Trim from the longest blocks first so gaps stay open
        for idx in range(n_blocks):
            if n_lines_list[idx] > 3 and used_fixed > remaining - (n_blocks - 1) * min_inter:
                n_lines_list[idx] -= 1
                spans = [(n - 1) * line_gap for n in n_lines_list]
                used_fixed = n_blocks * prompt_offset + sum(spans)
    inter = max(min_inter, (remaining - used_fixed) / max(n_blocks - 1, 1))

    y = after_score
    for i in range(n_blocks):
        prompt_y = y
        pdf.setFillColor(COLOR_TEXT)
        text_obj = pdf.beginText(left, HEIGHT - prompt_y - font_size)
        text_obj.setFont("Montserrat", font_size)
        text_obj.setCharSpace(title_cs(0.0))
        _text_out_user(text_obj, finished[i])
        pdf.drawText(text_obj)
        start_y = prompt_y + prompt_offset
        n_lines = n_lines_list[i]
        writing_span = spans[i]
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        for j in range(n_lines):
            ly = start_y + j * line_gap
            if i == n_blocks - 1 and j == n_lines - 1:
                ly = page_bottom
            pdf.line(left, HEIGHT - ly, right, HEIGHT - ly)
        y = start_y + writing_span + inter


def draw_finance_table(pdf, x0, start_y, rows, col_widths, headers, last_row_h_start_idx=0, last_row_v_skip=None,
                       total_label_col=None, summary_texts=None):
    if last_row_v_skip is None: last_row_v_skip = []
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    x_cols = [x0]
    for w in col_widths: x_cols.append(x_cols[-1] + w)
    row_h = 59.473
    for i in range(1, rows + 1):
        y_pdf = HEIGHT - (start_y + i * row_h)
        if i == rows:
            pdf.line(x_cols[last_row_h_start_idx], y_pdf, x_cols[-1], y_pdf)
        else:
            pdf.line(x_cols[0], y_pdf, x_cols[-1], y_pdf)
    for j in range(1, len(x_cols) - 1):
        x_pdf = x_cols[j]
        y_top_pdf, y_bottom_pdf = HEIGHT - (start_y + row_h), HEIGHT - (start_y + rows * row_h)
        if j in last_row_v_skip:
            pdf.line(x_pdf, y_top_pdf, x_pdf, y_bottom_pdf + row_h)
        else:
            pdf.line(x_pdf, y_top_pdf, x_pdf, y_bottom_pdf)
    pdf.setFillColor(COLOR_TEXT)

    def _fit_finance_header(text, preferred_size, available_width):
        # Measure the translated text before drawing and reduce only when needed.
        translated = translate_planner_text(text)
        size = float(preferred_size)
        max_width = max(available_width - 14.0, 10.0)
        while size > 8.0 and pdf.stringWidth(translated, "Montserrat-SemiBold", size) > max_width:
            size -= 0.5
        return translated, size

    for j, (text, size) in enumerate(headers):
        if text:
            translated, fitted_size = _fit_finance_header(
                text, size, x_cols[j + 1] - x_cols[j]
            )
            pdf.setFont("Montserrat-SemiBold", fitted_size)
            pdf.drawCentredString(
                (x_cols[j] + x_cols[j + 1]) / 2.0,
                HEIGHT - (start_y + row_h / 2.0) - (fitted_size * 0.35) - 8.0,
                translated
            )
    if total_label_col is not None:
        total_text = translate_planner_text("TOTAL:")
        total_size = 17.0
        total_width = x_cols[total_label_col + 1] - x_cols[total_label_col] - 16.0
        while total_size > 8.0 and pdf.stringWidth(total_text, "Montserrat-SemiBold", total_size) > total_width:
            total_size -= 0.5
        pdf.setFont("Montserrat-SemiBold", total_size)
        pdf.drawRightString(
            x_cols[total_label_col + 1] - 8.0,
            HEIGHT - (start_y + rows * row_h - row_h / 2.0) - (total_size * 0.35),
            total_text
        )

    if summary_texts:
        for i, text in enumerate(summary_texts):
            translated = translate_planner_text(text)
            size = 17.0
            max_width = x_cols[-1] - x_cols[0] - 30.0
            while size > 8.0 and pdf.stringWidth(translated, "Montserrat-SemiBold", size) > max_width:
                size -= 0.5
            pdf.setFont("Montserrat-SemiBold", size)
            pdf.drawString(
                x_cols[0] + 15.0,
                HEIGHT - (start_y + (i + 1) * row_h + row_h / 2.0) - (size * 0.35),
                translated
            )


def draw_finance_elements(pdf, page_num):
    if page_num == 18:
        row_h, gap = 59.473, 50.0
        t1_y = 180.2
        draw_finance_table(pdf, 130.0, t1_y, 7, [350, 125, 125], [("INCOME", 20), ("BUDGET", 17), ("ACTUAL", 17)], 1,
                           [1], 0)
        t2_y = t1_y + (7 * row_h) + gap
        draw_finance_table(pdf, 130.0, t2_y, 12, [280, 120, 100, 100],
                           [("BILLS", 20), ("DUE DATE", 17), ("BUDGET", 17), ("ACTUAL", 17)], 2, [1, 2], 1)
        t3_y = t2_y + (12 * row_h) + gap
        draw_finance_table(pdf, 130.0, t3_y, 7, [350, 125, 125], [("DEBT", 20), ("BUDGET", 17), ("ACTUAL", 17)], 1, [1],
                           0)
        t4_y = 180.2
        draw_finance_table(pdf, 779.0, t4_y, 13, [350, 125, 125], [("EXPENSES", 20), ("BUDGET", 17), ("ACTUAL", 17)], 1,
                           [1], 0)
        t5_y = t4_y + (13 * row_h) + gap
        draw_finance_table(pdf, 779.0, t5_y, 7, [350, 125, 125], [("SAVINGS", 20), ("BUDGET", 17), ("ACTUAL", 17)], 1,
                           [1], 0)
        t6_y = t5_y + (7 * row_h) + gap
        draw_finance_table(pdf, 779.0, t6_y, 6, [300, 150, 150], [("SUMMARY", 20), ("BUDGET", 17), ("ACTUAL", 17)], 0,
                           [], None, ["TOTAL INCOME", "TOTAL BILLS", "TOTAL EXPENSES", "TOTAL DEBT", "TOTAL SAVING"])


def draw_spending_tracker_elements(pdf, current_date, page_num, weekend_date_color=None):
    if page_num == 19:
        year, month = current_date.year, current_date.month
        num_days = calendar.monthrange(year, month)[1]
        table_start_y, end_y = 220.0, 1826.5
        row_h = (end_y - table_start_y) / num_days
        x0, col_widths = 130.0, [100.0, 919.0, 230.0]
        x_cols = [x0]
        for w in col_widths: x_cols.append(x_cols[-1] + w)
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        for i in range(num_days + 1):
            y_pdf = HEIGHT - (table_start_y + i * row_h)
            pdf.line(x_cols[0], y_pdf, x_cols[-1], y_pdf)
        for j in range(1, len(x_cols) - 1):
            pdf.line(x_cols[j], HEIGHT - table_start_y, x_cols[j], HEIGHT - end_y)
        header_size = 20.0 * 1.25
        pdf.setFillColor(COLOR_TEXT)
        pdf.setFont("Montserrat-SemiBold", header_size)
        y_header_text = HEIGHT - 195.0 - (header_size * 0.35)
        for j, hdr in enumerate(["DATE", "DESCRIPTION", "AMOUNT"]):
            cs = title_cs(0.0)
            hw = pdf.stringWidth(hdr, "Montserrat-SemiBold", header_size) + cs * max(len(hdr) - 1, 0)
            to = pdf.beginText((x_cols[j] + x_cols[j + 1]) / 2.0 - hw / 2.0, y_header_text)
            to.setFont("Montserrat-SemiBold", header_size)
            to.setCharSpace(cs)
            to.textOut(hdr)
            pdf.drawText(to)
        pdf.line(130.0, HEIGHT - 170.0, 1379.0, HEIGHT - 170.0)
        date_font_size = 21.0
        pdf.setFont("Montserrat", date_font_size)
        we_hex = weekend_date_color or PLANNER_LIST_WEEKEND_DATE_COLOR or "#333333"
        for i in range(num_days):
            day_num = i + 1
            day_date = datetime.date(year, month, day_num)
            y_text = HEIGHT - (table_start_y + (i * row_h) + (row_h / 2.0)) - (date_font_size * 0.35)
            pdf.setFillColor(HexColor(we_hex) if day_date.weekday() >= 5 else COLOR_BLACK)
            pdf.drawString(x0 + 17.0, y_text, f"{day_num:02d}")
            pdf.drawString(x0 + 59.0, y_text, planner_weekday_initial(day_date))


def draw_monthly_tracker_elements(pdf, current_date, page_num, weekend_date_color=None):
    if page_num == 20:
        year, month = current_date.year, current_date.month
        num_days = calendar.monthrange(year, month)[1]
        table_start_y, end_y = 220.0, 1826.5
        row_h = (end_y - table_start_y) / num_days
        x0, date_col_w, tracker_col_w, num_trackers = 130.0, 100.0, 70.0, 5
        notes_col_w = (1379.0 - x0) - date_col_w - (num_trackers * tracker_col_w)
        col_widths = [date_col_w] + [tracker_col_w] * num_trackers + [notes_col_w]
        x_cols = [x0]
        for w in col_widths: x_cols.append(x_cols[-1] + w)
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        for i in range(num_days + 1):
            y_pdf = HEIGHT - (table_start_y + i * row_h)
            pdf.line(x_cols[0], y_pdf, x_cols[-1], y_pdf)
        for j in range(1, len(x_cols)):
            if j == len(x_cols) - 1: continue
            if 1 <= j <= num_trackers + 1:
                pdf.setDash(4, 4)
            else:
                pdf.setDash()
            pdf.line(x_cols[j], HEIGHT - table_start_y, x_cols[j], HEIGHT - end_y)
        pdf.setDash()
        header_size = 20.0 * 1.25
        pdf.setFillColor(COLOR_TEXT)
        pdf.setFont("Montserrat-SemiBold", header_size)
        y_header_text = HEIGHT - 195.0 - (header_size * 0.35)
        def _trk_hdr(x0, x1, label):
            cs = title_cs(0.0)
            hw = pdf.stringWidth(label, "Montserrat-SemiBold", header_size) + cs * max(len(label) - 1, 0)
            to = pdf.beginText((x0 + x1) / 2.0 - hw / 2.0, y_header_text)
            to.setFont("Montserrat-SemiBold", header_size)
            to.setCharSpace(cs)
            to.textOut(label)
            pdf.drawText(to)
        _trk_hdr(x_cols[0], x_cols[1], "DATE")
        _trk_hdr(x_cols[-2], x_cols[-1], "NOTES")
        pdf.line(130.0, HEIGHT - 170.0, 1379.0, HEIGHT - 170.0)
        date_font_size = 21.0
        pdf.setFont("Montserrat", date_font_size)
        we_hex = weekend_date_color or PLANNER_LIST_WEEKEND_DATE_COLOR or "#333333"
        for i in range(num_days):
            day_num = i + 1
            day_date = datetime.date(year, month, day_num)
            y_text = HEIGHT - (table_start_y + (i * row_h) + (row_h / 2.0)) - (date_font_size * 0.35)
            pdf.setFillColor(HexColor(we_hex) if day_date.weekday() >= 5 else COLOR_BLACK)
            pdf.drawString(x0 + 17.0, y_text, f"{day_num:02d}")
            pdf.drawString(x0 + 59.0, y_text, planner_weekday_initial(day_date))


def draw_daily_notes_index_elements(pdf, current_date, page_num, weekend_date_color=None, weekend_day_color=None,
                                    weekend_white_bg=None, force=False, entry_page=1):
    """Entries Index table: ENTRY | DATE | SUBJECT.

    Fixed 30 rows per page. entry_page 1 → entries 1–30, 2 → 31–60, … 5 → 121–150.
    Same table top/bottom as the old monthly index; no weekend colouring.
    """
    if not (page_num == 21 or force):
        return

    table_start_y, end_y = 180.2, 1826.5
    num_rows = 30
    row_h = (end_y - table_start_y) / float(num_rows)
    # ENTRY + DATE slightly narrower than prior notebook pass
    x_left = 130.0
    x_entry_end = 270.0
    x_date_end = 460.0
    x_right = 1379.0

    ep = max(1, min(5, int(entry_page or 1)))
    start_n = (ep - 1) * num_rows + 1  # 1, 31, 61, 91, 121

    # Optional soft fill on ENTRY column (no weekend logic)
    fill_hex = (PLANNER_MONTHLY_INDEX_DATE_FILL or "#EEEEEE").upper()
    if fill_hex != "#FFFFFF":
        pdf.setFillColor(HexColor(fill_hex))
        for i in range(num_rows):
            y_top = table_start_y + i * row_h
            pdf.rect(x_left, HEIGHT - (y_top + row_h), x_entry_end - x_left, row_h,
                     stroke=0, fill=1)

    # Grid
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    for i in range(num_rows + 1):
        y_pdf = HEIGHT - (table_start_y + i * row_h)
        pdf.line(x_left, y_pdf, x_right, y_pdf)
    for x_div in (x_entry_end, x_date_end):
        pdf.line(x_div, HEIGHT - table_start_y, x_div, HEIGHT - end_y)

    # Headers
    font_size = 20.0 * 1.25
    pdf.setFillColor(COLOR_TEXT)
    pdf.setFont("Montserrat-SemiBold", font_size)
    header_y = HEIGHT - 139.0 - font_size
    for x0, x1, label in (
        (x_left, x_entry_end, "ENTRY"),
        (x_entry_end, x_date_end, "DATE"),
        (x_date_end, x_right, "SUBJECT"),
    ):
        pdf.drawCentredString((x0 + x1) / 2.0, header_y, label)

    # Entry numbers — always black; each row is a hyperlink target to a notebook entry page
    entry_font = 25.0
    pdf.setFont("Montserrat", entry_font)
    pdf.setFillColor(COLOR_BLACK)
    # Prefer Notes if it is in this notebook; else first included optional section
    dest_sec = None
    notes_pg = SECTION_ID_TO_PAGE.get("notes")
    _included = set(globals().get("included_pages") or [])
    if notes_pg is not None and (not _included or notes_pg in _included):
        dest_sec = notes_pg
    if dest_sec is None:
        for p in sorted(OPTIONAL_SECTION_PAGES):
            if not _included or p in _included:
                dest_sec = p
                break
    for i in range(num_rows):
        entry_no = start_n + i
        y_text = HEIGHT - (table_start_y + (i * row_h) + (row_h / 2.0)) - (entry_font * 0.35)
        label = f"{entry_no:02d}" if entry_no < 100 else f"{entry_no}"
        pdf.drawCentredString((x_left + x_entry_end) / 2.0, y_text, label)
        if dest_sec is not None and globals().get("_EMIT_SECTION_LINKS", False):
            # ENTRY column only → first page of dest section for this entry
            target = f"E{int(entry_no):03d}_S{int(dest_sec):02d}_P1"
            y_top = table_start_y + i * row_h
            y_bot = y_top + row_h
            try:
                pdf.linkAbsolute(
                    "", target,
                    # Hit box = ENTRY number column only (not full row); shifted with the drawn text
                    (x_left + content_dx(), HEIGHT - y_bot, x_entry_end + content_dx(), HEIGHT - y_top),
                    thickness=0,
                )
            except Exception:
                pass



def draw_weekly_schedule_elements(pdf, current_date, page_num, sched_start=6,
                                  time_fmt=None, time_diff="60 mins", weekend_date_color=None):
    if page_num != 22:
        return
    SCALE = 1.25
    font_size = 20.0 * SCALE
    pdf.setFillColor(COLOR_TEXT)
    text_obj = pdf.beginText(130.0, HEIGHT - 137.0 - font_size)
    text_obj.setFont("Montserrat", font_size)
    text_obj.setCharSpace(title_cs(0.8))
    text_obj.textOut("SCHEDULE")
    pdf.drawText(text_obj)

    try:
        start_hour = int(str(sched_start).strip())
    except Exception:
        start_hour = 6

    y_start, y_end, x_start, x_end = 180.2, 1826.5, 130.0, 1379.0
    num_hours = 15
    total_rows = 1 + (num_hours * 2)
    row_h = (y_end - y_start) / total_rows
    half_hour = (time_diff == "30 mins")
    global PLANNER_SCHEDULE_HALF_HOUR
    PLANNER_SCHEDULE_HALF_HOUR = bool(half_hour)
    # Extra width when labels include ":00"/":30" so day columns stay equal
    time_col_w = 92.0 if half_hour else 60.0
    x_time_div = x_start + time_col_w
    col_w = (x_end - x_time_div) / 7.0

    header_font_size = 17.0 * SCALE
    pdf.setFont("Montserrat-SemiBold", header_font_size)
    pdf.setFillColor(COLOR_TEXT)
    week_start = get_week_start(current_date)
    days_list = planner_weekday_abbrs(context="weekly")
    y_header_text = HEIGHT - (y_start + (row_h / 2.0)) - (header_font_size * 0.35)

    we_hex = weekend_date_color or PLANNER_LIST_WEEKEND_DATE_COLOR or "#333333"
    for i in range(7):
        d = week_start + datetime.timedelta(days=i)
        day_str = f"{days_list[i]} {d.strftime('%d')}"
        pdf.setFillColor(HexColor(we_hex) if d.weekday() >= 5 else COLOR_TEXT)
        pdf.drawCentredString(x_time_div + (i * col_w) + (col_w / 2.0), y_header_text, day_str)

    # Reset fill so weekend date color never bleeds into time labels.
    pdf.setFillColor(COLOR_TEXT)
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    time_font_size = 15.5 * SCALE
    pdf.setFont("Montserrat-SemiBold", time_font_size)

    effective_fmt = time_fmt if time_fmt in ("12 Hour", "24 Hour") else PLANNER_TIME_FORMAT
    def _time_label(hour_val, minute=0):
        h24 = hour_val % 24
        if effective_fmt == "12 Hour":
            h = h24 % 12 or 12
            return f"{h:02d}:{minute:02d}" if half_hour or minute else f"{h:02d}"
        if half_hour or minute:
            return f"{h24:02d}:{minute:02d}"
        return f"{h24:02d}"

    for i in range(total_rows + 1):
        y_pdf = HEIGHT - (y_start + (i * row_h))
        if i in [0, 1]:
            pdf.setDash()
            pdf.line(x_start, y_pdf, x_end, y_pdf)
        else:
            if i % 2 == 0:
                pdf.setDash(4, 4)
                pdf.line(x_time_div, y_pdf, x_end, y_pdf)
            else:
                pdf.setDash()
                pdf.line(x_start, y_pdf, x_end, y_pdf)

            if i >= 2:
                # Hour blocks: each pair of rows is one hour
                # dotted i=2,4,6,.. mid-hour; solid i=3,5,7,.. end of hour
                block = (i - 2) // 2  # 0-based hour block
                hour_val = start_hour + block
                if hour_val > start_hour + num_hours - 1:
                    continue
                cx = x_start + (time_col_w / 2.0)  # horizontal centre of time column
                # True geometric center of the time column; 30-min labels nudged slightly left
                cx = (x_start + x_time_div) / 2.0
                if half_hour:
                    cx = cx - 5.0
                    if i % 2 == 0:
                        top_y = y_start + (i - 1) * row_h
                        bot_y = y_start + i * row_h
                        mid_y = (top_y + bot_y) / 2.0
                        y_text = HEIGHT - mid_y - (time_font_size * 0.35)
                        lbl = _time_label(hour_val, 0)
                        tw = pdf.stringWidth(lbl, "Montserrat-SemiBold", time_font_size)
                        pdf.drawString(cx - tw / 2.0, y_text, lbl)
                    else:
                        top_y = y_start + (i - 1) * row_h
                        bot_y = y_start + i * row_h
                        mid_y = (top_y + bot_y) / 2.0
                        y_text = HEIGHT - mid_y - (time_font_size * 0.35)
                        lbl = _time_label(hour_val, 30)
                        tw = pdf.stringWidth(lbl, "Montserrat-SemiBold", time_font_size)
                        pdf.drawString(cx - tw / 2.0, y_text, lbl)
                else:
                    if i % 2 == 1 and i >= 3:
                        y_text = HEIGHT - (y_start + (i * row_h) - row_h) - (time_font_size * 0.35)
                        lbl = _time_label(hour_val)
                        tw = pdf.stringWidth(lbl, "Montserrat-SemiBold", time_font_size)
                        pdf.drawString(cx - tw / 2.0, y_text, lbl)

    pdf.setDash()
    pdf.line(x_time_div, HEIGHT - y_start, x_time_div, HEIGHT - y_end)
    for i in range(1, 7):
        pdf.line(x_time_div + (i * col_w), HEIGHT - y_start, x_time_div + (i * col_w), HEIGHT - y_end)


def draw_calendar_headers(pdf, page_num):
    if page_num == 4:
        SCALE, font_size = 1.25, 19.2 * 1.25
        baseline_y = HEIGHT - (179.3 + (29.9 / 2.0)) - (font_size * 0.35)
        header_items = [CALENDAR_HEADER_CONFIG[0]] + [
            dict(item, text=planner_weekday_abbrs(context="monthly")[idx])
            for idx, item in enumerate(CALENDAR_HEADER_CONFIG[1:])
        ]
        for item in header_items:
            box_cx, text = item["x"] + (item["w"] / 2.0), item["text"]
            pdf.setFillColor(COLOR_SUBTEXT if text == "W" else COLOR_TEXT)
            text_obj = pdf.beginText(box_cx - ((pdf.stringWidth(text, "Montserrat", font_size) + (len(text) - 1) * (
                0.0 if text == "W" else 1.5)) / 2.0), baseline_y)
            text_obj.setFont("Montserrat", font_size)
            text_obj.setCharSpace(0.0 if text == "W" else 1.5)
            text_obj.textOut(text)
            pdf.drawText(text_obj)


def _calendar_weekend_cols(context="monthly"):
    """Return day-column indices (0..6, excluding W) that are Saturday and Sunday."""
    if _uses_sunday(context):
        # Sunday-first: col 0 = Sun, col 6 = Sat
        return (0, 6)
    # Monday-first: col 5 = Sat, col 6 = Sun
    return (5, 6)


def _calendar_shade_enabled(page_num):
    return bool(PLANNER_SHADE_WEEKENDS)


def _calendar_shade_hex(page_num=None):
    return PLANNER_WEEKEND_SHADE_COLOR or "#F0F0F0"


def _calendar_text_hex(page_num=None):
    return PLANNER_WEEKEND_DATE_COLOR or "#333333"

def _blend_hex_toward_white(hex_color, amount=0.75):
    """Simulate transparency by blending grayscale hex toward white."""
    try:
        h = (hex_color or "#F0F0F0").lstrip("#")
        v = int(h[0:2], 16)
        v = int(round(v + (255 - v) * float(amount)))
        v = max(0, min(255, v))
        return f"#{v:02X}{v:02X}{v:02X}"
    except Exception:
        return "#F8F8F8"


def draw_monthly_calendar_grid(pdf, current_date, page_num, shade_weekends=None,
                               weekend_shade_color=None, calendar_text_color=None):
    if page_num == 4:
        year, month = current_date.year, current_date.month
        font_size = 20.2 * 1.25
        cal_matrix = planner_monthcalendar(year, month)
        num_weeks = len(cal_matrix)
        GRID_START_Y, DYNAMIC_ROW_GAP = 219.1, (1826.5 - 219.1) / num_weeks

        do_shade = PLANNER_SHADE_WEEKENDS if shade_weekends is None else bool(shade_weekends)
        shade_hex = weekend_shade_color or PLANNER_WEEKEND_SHADE_COLOR or "#F0F0F0"
        weekend_date_hex = calendar_text_color or PLANNER_WEEKEND_DATE_COLOR or "#333333"
        weekend_date_color = HexColor(weekend_date_hex)
        sat_sun = set(_calendar_weekend_cols("monthly"))

        # Weekend column fills (behind grid lines / text). Right edge matches grid at x=1379.
        if do_shade:
            pdf.setFillColor(HexColor(shade_hex))
            for col_idx in sat_sun:
                x0 = 173.0 + col_idx * 172.0
                x1 = 1379.0 if col_idx == 6 else (173.0 + (col_idx + 1) * 172.0)
                y_top_pdf = HEIGHT - GRID_START_Y
                y_bot_pdf = HEIGHT - 1826.5
                pdf.rect(x0, y_bot_pdf, x1 - x0, y_top_pdf - y_bot_pdf, stroke=0, fill=1)

        pdf.setStrokeColor(COLOR_BLACK)
        pdf.setLineWidth(1)
        pdf.line(130.0, HEIGHT - 169.3, 1379.0, HEIGHT - 169.3)
        for i in range(num_weeks):
            pdf.line(130.0, HEIGHT - (GRID_START_Y + (i * DYNAMIC_ROW_GAP)), 1379.0,
                     HEIGHT - (GRID_START_Y + (i * DYNAMIC_ROW_GAP)))
        pdf.line(130.0, HEIGHT - 1826.5, 1379.0, HEIGHT - 1826.5)

        for i in range(7):
            vx = 173.0 + (i * 172.0)
            stop_y_pdf = HEIGHT - 1826.5
            if i > 0 and cal_matrix[num_weeks - 1][i - 1] == 0:
                stop_y_pdf = HEIGHT - (GRID_START_Y + ((num_weeks - 1) * DYNAMIC_ROW_GAP))
            pdf.line(vx, HEIGHT - GRID_START_Y, vx, stop_y_pdf)

        pdf.setFont("Montserrat", font_size)
        week_cx = CALENDAR_HEADER_CONFIG[0]["x"] + (CALENDAR_HEADER_CONFIG[0]["w"] / 2.0) - 2.5
        for row_idx, week in enumerate(cal_matrix):
            row_top_canva_y = GRID_START_Y + (row_idx * DYNAMIC_ROW_GAP)
            valid_day = max(week)
            if valid_day > 0:
                week_num = planner_week_number(datetime.date(year, month, valid_day))
                pdf.setFillColor(COLOR_SUBTEXT)
                pdf.drawCentredString(week_cx,
                                      HEIGHT - (row_top_canva_y + (DYNAMIC_ROW_GAP / 2.0)) - (font_size * 0.35),
                                      f"{week_num:02d}")

            date_baseline_y = HEIGHT - (row_top_canva_y + 10.5 + 31.6) + 5.5
            for col_idx, day_val in enumerate(week):
                if day_val > 0:
                    pdf.setFillColor(weekend_date_color if col_idx in sat_sun else COLOR_BLACK)
                    pdf.drawRightString(289.2 + (col_idx * 172.0) + 43.5 - 4.5, date_baseline_y, f"{day_val:02d}")


def draw_quarterly_overview(pdf, current_date, page_num):
    if page_num == 5:
        year = current_date.year
        if PLANNER_ACADEMIC_YEAR:
            base_year = year if current_date.month >= 8 else year - 1
            q_idx = academic_quarter_index(current_date)
            _q_months = academic_quarter_months(base_year, q_idx)
        else:
            start_month = (((current_date.month - 1) // 3 + 1) - 1) * 3 + 1
            _q_months = [(year, start_month + i) for i in range(3)]
        font_size_month, font_size_grid = 20.0 * 1.25, 16.0 * 1.25
        pdf.setLineWidth(1)
        pdf.setStrokeColor(COLOR_BLACK)
        pdf.line(130.0, HEIGHT - 1826.5, 1379.0, HEIGHT - 1826.5)

        x_cols = [140, 195, 250, 305, 360, 415, 470, 525]
        cx_cols = [x + 13.1 for x in x_cols]
        col_w = 55.0  # approximate column width for shade fills
        # Single-letter headers use language-specific weekday initials.
        # Do NOT derive them from translated abbreviations: e.g. German WED -> MIT
        # and then global translation could confuse the resulting single letter W
        # with the separate WEEK marker.
        # Order must match planner_monthcalendar (monthly context).
        if not _uses_sunday("monthly"):
            weekday_indices = [0, 1, 2, 3, 4, 5, 6]
        else:
            weekday_indices = [6, 0, 1, 2, 3, 4, 5]
        base_monday = datetime.date(2024, 1, 1)  # Monday
        headers = ['W'] + [
            planner_weekday_initial(base_monday + datetime.timedelta(days=i))
            for i in weekday_indices
        ]
        weekend_day_cols = set(_calendar_weekend_cols("monthly"))  # 0..6 among day cols
        weekend_date_color = HexColor(PLANNER_WEEKEND_DATE_COLOR or "#333333")
        shade_hex = PLANNER_WEEKEND_SHADE_COLOR or "#F0F0F0"
        # Gap from shade top (base_y+96.5) to first date top-down y (base_y+112+12)
        Q_SHADE_GAP = 27.5

        for i in range(3):
            civil_y, month = _q_months[i]
            base_y = 140 + (i * 550)
            month_name = format_month_with_academic_year(datetime.date(civil_y, month, 1), abbreviated=False)
            cal_matrix = planner_monthcalendar(civil_y, month)
            n_weeks = len(cal_matrix)

            # Weekend shade: start at header/grid top; end just after last date by same gap
            if PLANNER_SHADE_WEEKENDS:
                pdf.setFillColor(HexColor(shade_hex))
                block_top = base_y + 96.5
                last_date_y = base_y + 112 + ((n_weeks - 1) * 50) + 12
                block_bot = last_date_y + Q_SHADE_GAP
                for dc in weekend_day_cols:
                    x0 = x_cols[dc + 1] - 13.1
                    pdf.rect(x0, HEIGHT - block_bot, col_w, block_bot - block_top, stroke=0, fill=1)

            pdf.setFillColor(COLOR_BLACK)
            _mx = 131.8 if month_name[0] in ['J', 'A', 'O', 'S'] else 130.0
            _to = pdf.beginText(_mx, HEIGHT - base_y - 25.0)
            _to.setFont("Montserrat-SemiBold", font_size_month)
            _to.setCharSpace(1.5)
            _to.textOut(month_name)
            pdf.drawText(_to)

            pdf.setStrokeColor(COLOR_BLACK)
            pdf.line(130.0, HEIGHT - (base_y + 42), 1379, HEIGHT - (base_y + 42))

            pdf.setFont("Montserrat", font_size_grid)
            for col_idx, header_txt in enumerate(headers):
                pdf.setFillColor(COLOR_SUBTEXT if col_idx == 0 else COLOR_BLACK)
                pdf.drawCentredString(cx_cols[col_idx], HEIGHT - (base_y + 74), header_txt)

            for line_idx in range(9):
                pdf.line(585, HEIGHT - (base_y + 96.5 + (line_idx * 50)), 1379,
                         HEIGHT - (base_y + 96.5 + (line_idx * 50)))

            for row_idx, week in enumerate(planner_monthcalendar(civil_y, month)):
                valid_day = max(week)
                if valid_day > 0:
                    row_baseline = HEIGHT - (base_y + 112 + (row_idx * 50) + 12)
                    pdf.setFillColor(COLOR_SUBTEXT)
                    pdf.drawCentredString(cx_cols[0], row_baseline,
                                          f"{planner_week_number(datetime.date(civil_y, month, valid_day)):02d}")
                    for col_idx, day_val in enumerate(week):
                        if day_val > 0:
                            pdf.setFillColor(weekend_date_color if col_idx in weekend_day_cols else COLOR_BLACK)
                            pdf.drawCentredString(cx_cols[col_idx + 1], row_baseline, f"{day_val:02d}")


def draw_yearly_overview(pdf, current_date, page_num, target_year=None):
    if page_num == 6:
        # Always prefer the planner's selected year. Deriving the academic base from
        # current_date.month caused Jan–Jul dates to fall back one year (e.g. 2026/27
        # selection showing Aug 2025–Jul 2026).
        year = int(target_year) if target_year is not None else int(current_date.year)
        if PLANNER_ACADEMIC_YEAR:
            base_year = year
            month_dates = list(iter_planner_month_starts(base_year))  # Aug year → Jul year+1
        else:
            base_year = year
            month_dates = [datetime.date(year, m, 1) for m in range(1, 13)]
        pdf.setLineWidth(2)
        col_starts, row_bases = [130.0, 567.1, 1004.2], [140.0, 563.0, 986.0, 1409.0]
        weekend_day_cols = set(_calendar_weekend_cols("monthly"))
        weekend_date_color = HexColor(PLANNER_WEEKEND_DATE_COLOR or "#333333")
        shade_hex = PLANNER_WEEKEND_SHADE_COLOR or "#F0F0F0"
        # Match quarterly: first date top-down ≈ base_y+117; gap 27.5 → shade starts base_y+89.5
        Y_SHADE_GAP = 27.5
        for idx, month_date in enumerate(month_dates):
            m = month_date.month
            civil_y = month_date.year
            base_x, base_y = col_starts[idx % 3], row_bases[idx // 3]
            month_name = format_month_with_academic_year(datetime.date(civil_y, m, 1), abbreviated=False)
            cal_matrix = planner_monthcalendar(civil_y, m)
            n_weeks = len(cal_matrix)

            if PLANNER_SHADE_WEEKENDS:
                pdf.setFillColor(HexColor(shade_hex))
                first_date_y = base_y + 100.0 + 17.0
                block_top = first_date_y - Y_SHADE_GAP
                last_date_y = base_y + 100.0 + ((n_weeks - 1) * 50.0) + 17.0
                block_bot = last_date_y + Y_SHADE_GAP
                for dc in weekend_day_cols:
                    cx = base_x + 13.6 + ((dc + 1) * 46.8)
                    pdf.rect(cx - 23.4, HEIGHT - block_bot, 46.8, block_bot - block_top, stroke=0, fill=1)

            pdf.setFillColor(COLOR_BLACK)
            _mx = base_x + (1.8 if month_name[0] in ['J', 'A', 'O', 'S'] else 0)
            _to = pdf.beginText(_mx, HEIGHT - base_y - 25.0)
            _to.setFont("Montserrat-SemiBold", 20.8)
            _to.setCharSpace(1.5)
            _to.textOut(month_name)
            pdf.drawText(_to)

            pdf.setStrokeColor(COLOR_BLACK)
            pdf.line(base_x, HEIGHT - (base_y + 38.3), base_x + 355.1, HEIGHT - (base_y + 38.3))

            pdf.setFont("Montserrat", 19.5)

            # Use the same language-specific single-letter weekday system as
            # the quarterly calendar. Never derive initials from abbreviations,
            # because translated abbreviations can produce duplicate/conflicting
            # initials. Order must match planner_monthcalendar (monthly context).
            if not _uses_sunday("monthly"):
                weekday_indices = [0, 1, 2, 3, 4, 5, 6]
            else:
                weekday_indices = [6, 0, 1, 2, 3, 4, 5]
            base_monday = datetime.date(2024, 1, 1)
            yearly_headers = ['W'] + [
                planner_weekday_initial(
                    base_monday + datetime.timedelta(days=i)
                )
                for i in weekday_indices
            ]

            for i, header_txt in enumerate(yearly_headers):
                pdf.setFillColor(COLOR_SUBTEXT if i == 0 else COLOR_BLACK)
                pdf.drawCentredString(base_x + 13.6 + (i * 46.8), HEIGHT - (base_y + 50.0) - 17, header_txt)

            for r_idx, week in enumerate(planner_monthcalendar(civil_y, m)):
                valid_day = max(week)
                if valid_day > 0:
                    row_baseline = HEIGHT - (base_y + 100.0 + (r_idx * 50.0)) - 17
                    pdf.setFillColor(COLOR_SUBTEXT)
                    pdf.drawCentredString(base_x + 13.6, row_baseline,
                                          f"{planner_week_number(datetime.date(civil_y, m, valid_day)):02d}")
                    for c_idx, day_val in enumerate(week):
                        if day_val > 0:
                            pdf.setFillColor(weekend_date_color if c_idx in weekend_day_cols else COLOR_BLACK)
                            pdf.drawCentredString(base_x + 13.6 + ((c_idx + 1) * 46.8), row_baseline, f"{day_val:02d}")


def draw_week_number(pdf, current_date):
    return  # removed: weeks/days row not used in Smart Notebook



def draw_weekly_days(pdf, current_date, target_year=2026):
    return  # removed: weeks/days row not used in Smart Notebook



def _build_section_sidebar_config(active_pages=None):
    """Distribute section side-tabs across the same y-span as the old YEAR→DEC tabs.

    Entries Index is NOT a side-tab — it uses the top Index icon only.
    Height of each tab depends on how many optional sections are included.
    """
    if active_pages:
        pages = list(active_pages)
    else:
        try:
            pages = list(included_pages) if included_pages else list(SECTION_PAGE_IDS.keys())
        except Exception:
            pages = list(SECTION_PAGE_IDS.keys())
    # Side tabs = optional sections only (never Entries Index)
    pages = sorted({p for p in pages if p in SECTION_PAGE_IDS and p not in MANDATORY_SECTION_PAGES})
    if not pages:
        # Fallback so the sidebar is never empty
        notes_pg = SECTION_ID_TO_PAGE.get("notes")
        pages = [notes_pg] if notes_pg else sorted(OPTIONAL_SECTION_PAGES)[:1]
    n = len(pages)
    span = SIDEBAR_TABS_Y1 - SIDEBAR_TABS_Y0
    gap = SIDEBAR_TAB_GAP
    # Equal tab heights filling the span with fixed inter-tab gaps
    if n <= 1:
        # One tab still fills the full YEAR→DEC vertical span
        tab_h = span
    else:
        tab_h = max(36.0, (span - gap * (n - 1)) / float(n))
    # Mild width shrink when many tabs (still ≥ 40)
    tab_w = max(40.0, SIDEBAR_TAB_BASE_W - max(0, n - 8) * 1.2)
    cfg = {}
    y = SIDEBAR_TABS_Y0
    for p in pages:
        sec = SECTION_PAGE_IDS[p]
        # Short label for narrow rotated tab
        name = sec["name"]
        if name.upper() == "ENTRIES INDEX":
            label = "INDEX"
        elif name.upper() == "TIME LOG":
            label = "TIME LOG"
        elif name.upper() in ("TO DO", "TO-DO"):
            label = "TO DO"
        else:
            label = name.upper()[:10]
        cfg[label if label not in cfg else f"{label}{p}"] = {
            "x": 25.0,
            "y": y,
            "w": tab_w,
            "h": tab_h,
            "type": "S",
            "page": p,
            "section_id": sec["id"],
            "section_name": sec["name"],
            "display_label": label,
        }
        y += tab_h + gap
    return cfg


def _draw_sidebar_tabs_content(pdf, current_date, page_num, active_m=None, active_q=None, target_year=None, label_date=None, active_pages=None, active_section_page=None):
    """Draw section side-tabs (replaces YEAR / Q / month tabs)."""
    cfg_map = _build_section_sidebar_config(active_pages)
    active_pg = active_section_page if active_section_page is not None else page_num
    for key, cfg in cfg_map.items():
        is_active = (cfg.get("page") == active_pg)
        if is_left_handed():
            pill_x = 1327.2
        else:
            pill_x = cfg["x"]
        cx = pill_x + (cfg["w"] / 2.0)
        cy = HEIGHT - (cfg["y"] + (cfg["h"] / 2.0))
        pill_y = HEIGHT - cfg["y"] - cfg["h"]

        if is_active:
            pdf.setFillColor(active_tab_color())
            pdf.roundRect(pill_x, pill_y, cfg["w"], cfg["h"], 10, fill=True, stroke=False)
            pdf.setFillColor(COLOR_TEXT)
        else:
            pdf.setFillColor(inactive_tab_color())
            pdf.roundRect(pill_x, pill_y, cfg["w"], cfg["h"], 10, fill=True, stroke=False)
            pdf.setFillColor(COLOR_TEXT)

        font_size = 27.5
        pdf.setFont("Montserrat-SemiBold", font_size)
        y_offset = -(font_size * 0.35)
        q_cs = 0.5
        display_label = cfg.get("display_label") or key
        pdf.saveState()
        pdf.translate(cx, cy)
        pdf.rotate(270 if is_left_handed() else 90)
        drawn = translate_planner_text(display_label)
        w = pdf.stringWidth(drawn, "Montserrat-SemiBold", font_size) + q_cs * max(len(drawn) - 1, 0)
        to = pdf.beginText(-w / 2.0, y_offset)
        to.setFont("Montserrat-SemiBold", font_size)
        to.setCharSpace(q_cs)
        to.textOut(drawn)
        pdf.drawText(to)
        pdf.restoreState()


def draw_sidebar_tabs(pdf, current_date, page_num, target_year=None, active_pages=None, active_section_page=None):
    """Draw section side-tabs directly (no Form XObject — names with tuples broke MuPDF)."""
    active_pg = active_section_page if active_section_page is not None else page_num
    _draw_sidebar_tabs_content(
        pdf, current_date, page_num,
        target_year=target_year,
        active_pages=active_pages,
        active_section_page=active_pg,
    )



def _draw_copyright(pdf):
    pdf.setFillColor(HexColor("#808080"))
    copyright_font_size = 16.0

    text_obj = pdf.beginText(132.9, HEIGHT - 1848.0 - copyright_font_size * 0.35)
    text_obj.setFont("Montserrat-SemiBold", copyright_font_size)
    text_obj.setCharSpace(0.5)
    text_obj.textOut("© GlobalDigiVerse")
    pdf.drawText(text_obj)


def _draw_triangle(pdf, cx, cy, w, h, rotation_deg, stroke_w=2, gray=False):
    """Draw an unfilled triangle centered at (cx, cy) in PDF coords, rotated."""
    # Triangle pointing up in local space, then rotate
    pts = [
        (0, h / 2.0),
        (-w / 2.0, -h / 2.0),
        (w / 2.0, -h / 2.0),
    ]
    import math
    rad = math.radians(rotation_deg)
    cos_a, sin_a = math.cos(rad), math.sin(rad)
    pdf.saveState()
    pdf.setStrokeColor(COLOR_GHOST if gray else COLOR_BLACK)
    pdf.setLineWidth(stroke_w)
    pdf.setLineJoin(1)
    path = pdf.beginPath()
    for i, (lx, ly) in enumerate(pts):
        x = cx + lx * cos_a - ly * sin_a
        y = cy + lx * sin_a + ly * cos_a
        if i == 0:
            path.moveTo(x, y)
        else:
            path.lineTo(x, y)
    path.close()
    pdf.drawPath(path, stroke=1, fill=0)
    pdf.restoreState()


def _load_button_icon(gray=False):
    name = "button_gray.png" if gray else "button.png"
    for candidate in (os.path.join("png_icons", name), name):
        if os.path.exists(candidate):
            try:
                img = Image.open(candidate).convert("RGBA")

                # Calculate the 10% display size for the PDF canvas layout
                draw_w = img.width * 0.10
                draw_h = img.height * 0.10

                # Return the FULL resolution image, but tell the PDF to draw it at the 10% size
                return ImageReader(img), draw_w, draw_h
            except Exception:
                return None, 0, 0
    return None, 0, 0

def _stamp_form(pdf, key, draw_fn, *args):
    """Render draw_fn(pdf, *args) once into a reusable Form XObject keyed by
    `key`, then just reference (stamp) it. Every call with the same key
    after the first is a single lightweight 'Do' instruction instead of
    re-emitting the full set of drawing commands."""
    if key not in _FORM_CACHE:
        pdf.beginForm(key, lowerx=0, lowery=0, upperx=WIDTH, uppery=HEIGHT)
        draw_fn(pdf, *args)
        pdf.endForm()
        _FORM_CACHE.add(key)
    pdf.doForm(key)


def _draw_page_chrome_annual_goals(pdf):
    # Annual Goals: copyright only
    _draw_copyright(pdf)


def _draw_page_chrome_yearly(pdf):
    # Yearly calendar (was ycal): bottom line + copyright
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    pdf.setDash()
    pdf.line(130.0, HEIGHT - 1826.5, 1379.0, HEIGHT - 1826.5)
    _draw_copyright(pdf)


def _draw_page_chrome_daily(pdf, page_num, is_first, is_last):
    # Daily pages 1-3 (was home)
    # Outer rounded box
    bx, by, bw, bh, br = 130.0, 105.1, 226.4, 71.4, 10
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1.0)
    pdf.setDash()
    pdf.roundRect(bx, HEIGHT - by - bh, bw, bh, br, stroke=1, fill=0)

    # Back icon (left)
    back_reader, iw, ih = _load_button_icon(gray=is_first)
    back_x, back_y = 142.7, 125.4
    if back_reader is not None:
        pdf.saveState()
        cx = back_x + iw / 2.0
        cy = HEIGHT - back_y - ih / 2.0
        pdf.translate(cx, cy)
        pdf.rotate(180)
        pdf.translate(-iw / 2.0, -ih / 2.0)
        pdf.drawImage(back_reader, 0, 0, width=iw, height=ih, mask='auto')
        pdf.restoreState()
    else:
        # Fallback triangle
        _draw_triangle(pdf, back_x + 12.4, HEIGHT - back_y - 11.0, 24.0, 22.0, 270, 1.5)

    # Next icon (right)
    next_reader, iw, ih = _load_button_icon(gray=is_last)
    next_x, next_y = 313.1, 125.4
    if next_reader is not None:
        pdf.drawImage(next_reader, next_x, HEIGHT - next_y - ih, width=iw, height=ih, mask='auto')
    else:
        # Fallback triangle
        _draw_triangle(pdf, next_x + 12.4, HEIGHT - next_y - 11.0, 24.0, 22.0, 90, 1.5)

    # Center marker triangle
    _draw_triangle(pdf, 186.8 + 24.8 / 2.0, HEIGHT - 129.7 - 22.0 / 2.0, 22.0, 20.0, 0, 1.5)

    _draw_copyright(pdf)


def _draw_page_chrome_generic(pdf, page_num, gray_prev, gray_next):
    # All other pages (was generic): forward/back boxes + triangles + copyright
    fwd = (1283.2, 113.6, 95.8, 37.3, 10)
    bak = (1181.0, 113.6, 95.8, 37.3, 10)
    # Back (prev)
    bx, by, bw, bh, br = bak
    pdf.setStrokeColor(COLOR_GHOST if gray_prev else COLOR_BLACK)
    pdf.setLineWidth(1.0)
    pdf.setDash()
    pdf.roundRect(bx, HEIGHT - by - bh, bw, bh, br, stroke=1, fill=0)
    # Forward (next)
    fx, fy, fw, fh, fr = fwd
    pdf.setStrokeColor(COLOR_GHOST if gray_next else COLOR_BLACK)
    pdf.setLineWidth(1.0)
    pdf.setDash()
    pdf.roundRect(fx, HEIGHT - fy - fh, fw, fh, fr, stroke=1, fill=0)

    # Forward triangle
    fcx = fx + fw / 2.0
    fcy = HEIGHT - fy - fh / 2.0
    _draw_triangle(pdf, fcx, fcy, 18.0, 16.0, 270, 1.5, gray=gray_next)

    # Back triangle
    bcx = bx + bw / 2.0
    bcy = HEIGHT - by - bh / 2.0
    _draw_triangle(pdf, bcx, bcy, 18.0, 16.0, 90, 1.5, gray=gray_prev)

    _draw_copyright(pdf)


def draw_page_chrome(pdf, page_num, current_date=None, target_year=None):
    """Draw former background chrome on top of page.pdf for each section type."""
    # Annual Goals: copyright only -- fully static, no date dependency.
    if page_num == 13:
        _stamp_form(pdf, "chrome_13", _draw_page_chrome_annual_goals)
        return

    # Yearly calendar (was ycal): bottom line + copyright -- fully static.
    if page_num == 6:
        _stamp_form(pdf, "chrome_6", _draw_page_chrome_yearly)
        return

    # Notebook entry pages 1–5: copyright only (no week strip / day boxes / sub-page buttons)
    if page_num in (1, 2, 3, 4, 5, 23):
        _stamp_form(pdf, "chrome_notebook_entry", _draw_copyright)
        return

    # All other pages (was generic): forward/back boxes + triangles + copyright
    # Gray out prev/next when there is no previous/next period (month/week/quarter).
    year = target_year
    if year is None and current_date is not None:
        year = current_date.year
    gray_prev = False
    gray_next = False
    if current_date is not None and year is not None:
        # Monthly pages
        monthly_pages = [4, 7, 10, 17, 18, 19, 20, 21, 24]
        # Weekly pages
        weekly_pages = [8, 11, 14, 15, 16, 22, 25]
        # Quarterly pages
        quarterly_pages = [5, 9, 12]
        if page_num in monthly_pages:
            if PLANNER_ACADEMIC_YEAR:
                gray_prev = planner_prev_month_date(current_date, year) is None
                gray_next = planner_next_month_date(current_date, year) is None
            else:
                gray_prev = current_date.month <= 1
                gray_next = current_date.month >= 12
        elif page_num in weekly_pages:
            # Compare against first/last weekly *bookmark* dates in the planner range
            weeks = collect_year_week_starts(year)
            first_w = weeks[0] if weeks else planner_range_start(year)
            last_w = weeks[-1] if weeks else planner_range_end(year)
            cur_w = planner_week_bookmark_date(current_date, year)
            gray_prev = cur_w <= first_w
            gray_next = cur_w >= last_w
        elif page_num in quarterly_pages:
            if PLANNER_ACADEMIC_YEAR:
                q = academic_quarter_index(current_date)
            else:
                q = (current_date.month - 1) // 3 + 1
            gray_prev = q <= 1
            gray_next = q >= 4

    key = f"chrome_gen_{page_num}_{gray_prev}_{gray_next}"
    _stamp_form(pdf, key, _draw_page_chrome_generic, page_num, gray_prev, gray_next)


def _draw_navigation_buttons_content(pdf, active_button, centered=False):
    # Always solid outlines: a dash style left by earlier drawing (e.g. the Tracking
    # timeline's dotted dividers) must not leak into the 1–5 buttons.
    pdf.setDash()
    # Build per-button geometry; optionally centre the whole 1–5 group on the page
    items = sorted(BUTTONS_CONFIG.items())
    if centered and items:
        btn_w = float(items[0][1]["w"])
        btn_h = float(items[0][1]["h"])
        btn_r = float(items[0][1].get("r", 10))
        # Index: lift buttons higher (smaller top-y)
        btn_y = 72.0
        # Preserve original inter-button gap from BUTTONS_CONFIG
        if len(items) >= 2:
            gap = float(items[1][1]["x"]) - float(items[0][1]["x"]) - btn_w
        else:
            gap = 6.4
        n = len(items)
        total_w = n * btn_w + (n - 1) * gap
        start_x = (WIDTH - total_w) / 2.0
        layout = []
        for i, (num, _) in enumerate(items):
            layout.append((num, {
                "x": start_x + i * (btn_w + gap),
                "y": btn_y, "w": btn_w, "h": btn_h, "r": btn_r,
            }))
    else:
        layout = [(num, cfg) for num, cfg in items]

    for num, cfg in layout:
        y_bot = to_pdf_y(cfg["y"], cfg["h"])

        if num == active_button:
            pdf.setFillColor(active_tab_color())
            pdf.setStrokeColor(active_tab_color())
            pdf.setLineWidth(1.5)
            pdf.roundRect(cfg["x"], y_bot, cfg["w"], cfg["h"], cfg["r"], fill=True, stroke=True)
            pdf.setStrokeColor(COLOR_BLACK)
            pdf.setLineWidth(1)
            pdf.roundRect(cfg["x"], y_bot, cfg["w"], cfg["h"], cfg["r"], fill=False, stroke=True)
        else:
            pdf.setStrokeColor(COLOR_BLACK)
            pdf.setLineWidth(1)
            pdf.roundRect(cfg["x"], y_bot, cfg["w"], cfg["h"], cfg["r"], fill=False, stroke=True)

        pdf.setFillColor(COLOR_TEXT)
        font_size = 25.0
        pdf.setFont("Montserrat", font_size)
        pdf.drawCentredString(cfg["x"] + (cfg["w"] / 2), y_bot + (cfg["h"] / 2) - (font_size * 0.35), str(num))


def draw_navigation_buttons(pdf, active_button, centered=False):
    # Form key includes centered so index (centred) and section (right-aligned) stay distinct
    form_name = f"navbtn_{active_button}_{'c' if centered else 'r'}"
    if form_name not in _FORM_CACHE:
        pdf.beginForm(form_name, lowerx=0, lowery=0, upperx=WIDTH, uppery=HEIGHT)
        _draw_navigation_buttons_content(pdf, active_button, centered=centered)
        pdf.endForm()
        _FORM_CACHE.add(form_name)
    pdf.doForm(form_name)

def draw_plan_pages(pdf, current_date, page_num, targets_indent="Margin", tasks_indent="Margin", weekend_date_color=None):
    if page_num not in [24, 25]:
        return
    SCALE = 1.25
    pdf.setFillColor(COLOR_TEXT)
    left_title = "THIS MONTH" if page_num == 24 else "THIS WEEK"
    left_title_size = 20.0 * SCALE
    baseline_y = HEIGHT - 139.0 - left_title_size
    text_obj = pdf.beginText(130.0, baseline_y)
    text_obj.setFont("Montserrat", left_title_size)
    text_obj.setCharSpace(title_cs(0.0))
    text_obj.textOut(left_title)
    pdf.drawText(text_obj)
    text_obj2 = pdf.beginText(779.0, baseline_y)
    text_obj2.setFont("Montserrat", left_title_size)
    text_obj2.setCharSpace(title_cs(0.0))
    text_obj2.textOut("TARGETS")
    pdf.drawText(text_obj2)

    target_line_spacing, y_start = 45.0, 180.2
    last_target_y = y_start + (6 * target_line_spacing)
    tasks_canva_y = 525.3
    tasks_baseline_y = HEIGHT - tasks_canva_y - left_title_size
    text_obj3 = pdf.beginText(779.0, tasks_baseline_y)
    text_obj3.setFont("Montserrat", left_title_size)
    text_obj3.setCharSpace(title_cs(0.0))
    text_obj3.textOut("TASKS")
    pdf.drawText(text_obj3)

    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    target_ys = []
    for i in range(7):
        line_y = y_start + (i * target_line_spacing)
        target_ys.append(line_y)
        pdf.line(779.0, HEIGHT - line_y, 1379.0, HEIGHT - line_y)

    first_task_line_y = tasks_canva_y + 41.2
    task_ys = []
    curr_task_line_y = first_task_line_y
    while curr_task_line_y <= 1826.6:
        task_ys.append(curr_task_line_y)
        pdf.line(779.0, HEIGHT - curr_task_line_y, 1379.0, HEIGHT - curr_task_line_y)
        curr_task_line_y += target_line_spacing
    last_drawn_task_y = task_ys[-1] if task_ys else first_task_line_y

    # Shared margin x: original 50 + 20 (notes margin alignment) + further 20 = +40 total from base 50
    # Notes M/W/Q use 183+40; plan pages base margin was 779+50 → +40 → 779+90
    margin_x = 779.0 + 50.0 + 40.0

    def _apply_indent(indent, ys, top_y, bottom_y):
        if not ys or indent == "None":
            return
        if indent == "Margin":
            pdf.setLineWidth(1)
            pdf.setDash(3, 3)
            pdf.line(margin_x, HEIGHT - top_y, margin_x, HEIGHT - bottom_y)
            pdf.setDash()
        elif indent == "Checkboxes":
            box_size = 29.0
            box_x = 779.0 + 12.6  # similar inset to daily 142.6-130
            for i in range(len(ys) - 1):
                mid_y = (ys[i] + ys[i + 1]) / 2.0
                pdf.rect(box_x, HEIGHT - mid_y - box_size / 2.0, box_size, box_size, stroke=1, fill=0)
        elif indent == "Numbered":
            circle_d = 33.8
            cx = 779.0 + 10.1 + circle_d / 2.0
            pdf.setFont("Montserrat", 18)
            for i in range(len(ys) - 1):
                mid_y = (ys[i] + ys[i + 1]) / 2.0
                cy = HEIGHT - mid_y
                pdf.circle(cx, cy, circle_d / 2.0, stroke=1, fill=0)
                pdf.drawCentredString(cx, cy - 18 * 0.35, str(i + 1))

    _apply_indent(targets_indent, target_ys, y_start, last_target_y)
    _apply_indent(tasks_indent, task_ys, first_task_line_y, last_drawn_task_y)

    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setLineWidth(1)
    y_end = 1826.5
    # Monthly plan (24): one row per week of the month; Weekly plan (25): 7 day rows
    if page_num == 24:
        cal_matrix = planner_monthcalendar(current_date.year, current_date.month)
        num_rows = len(cal_matrix)
    else:
        cal_matrix = None
        num_rows = 7
    row_h = (y_end - y_start) / num_rows
    font_size_left = 17.0 * SCALE
    pdf.setFont("Montserrat-SemiBold", font_size_left)
    pdf.setFillColor(COLOR_BLACK)
    we_hex = weekend_date_color or PLANNER_LIST_WEEKEND_DATE_COLOR or "#333333"

    for i in range(num_rows):
        row_y = y_start + (i * row_h)
        pdf.line(130.0, HEIGHT - row_y, 730.0, HEIGHT - row_y)
        text_y = row_y + 23.2
        baseline_text_y = HEIGHT - text_y - (font_size_left * 0.35)
        if page_num == 24:
            week = cal_matrix[i]
            valid = [d for d in week if d != 0]
            start_day, end_day = valid[0], valid[-1]
            label = f"WEEK {i + 1:02d}  ({start_day:02d} - {end_day:02d})"
            pdf.setFillColor(COLOR_BLACK)
            pdf.drawString(130.0, baseline_text_y, label)
        else:
            week_start = get_week_start(current_date, context="weekly")
            day_date = week_start + datetime.timedelta(days=i)
            label = f"{day_date.strftime('%A').upper()[:3]}  {day_date.strftime('%d')}"
            pdf.setFillColor(HexColor(we_hex) if day_date.weekday() >= 5 else COLOR_BLACK)
            pdf.drawString(130.0, baseline_text_y, label)
    pdf.line(130.0, HEIGHT - 1826.5, 730.0, HEIGHT - 1826.5)



def _notebook_nav_button_layout(centered=False):
    """Return list of (num, {x,y,w,h,r}) matching draw_navigation_buttons geometry."""
    items = sorted(BUTTONS_CONFIG.items())
    if not items:
        return []
    if centered:
        btn_w = float(items[0][1]["w"])
        btn_h = float(items[0][1]["h"])
        btn_r = float(items[0][1].get("r", 10))
        btn_y = 72.0
        if len(items) >= 2:
            gap = float(items[1][1]["x"]) - float(items[0][1]["x"]) - btn_w
        else:
            gap = 6.4
        n = len(items)
        total_w = n * btn_w + (n - 1) * gap
        start_x = (WIDTH - total_w) / 2.0
        return [
            (num, {
                "x": start_x + i * (btn_w + gap),
                "y": btn_y, "w": btn_w, "h": btn_h, "r": btn_r,
            })
            for i, (num, _) in enumerate(items)
        ]
    return [(num, dict(cfg)) for num, cfg in items]


def add_notebook_nav_links(pdf, entry_no, section_page, centered=False, index_mode=False):
    """Hyperlink the 1–5 page buttons to the correct notebook destinations."""
    layout = _notebook_nav_button_layout(centered=centered)
    # Only the Entries Index page draws its nav under the left-handed content shift
    nav_dx = content_dx()  # 1-5 nav is drawn inside the left-handed content shift
    for num, cfg in layout:
        try:
            x, y, w, h = float(cfg["x"]), float(cfg["y"]), float(cfg["w"]), float(cfg["h"])
            rect = (x + nav_dx, HEIGHT - (y + h), x + w + nav_dx, HEIGHT - y)
            if index_mode:
                # Index sub-pages use S_{index_section}_P{n}
                idx_pg = int(section_page)
                target = f"S_{idx_pg:02d}_P{int(num)}"
            else:
                target = f"E{int(entry_no):03d}_S{int(section_page):02d}_P{int(num)}"
            pdf.linkAbsolute("", target, rect, thickness=0)
        except Exception:
            pass


def build_notebook_hyperlink_layers(pdf, sections_to_emit, active_section_page=None,
                                   entry_no=None, index_mode=False):
    """Notebook links: section tabs + top index icon. No YEARLY / calendar targets."""
    # --- Section side-tabs ---
    try:
        cfg_map = _build_section_sidebar_config(sections_to_emit)
    except Exception:
        cfg_map = {}
    for key, cfg in (cfg_map or {}).items():
        try:
            sec_pg = int(cfg.get("page") or 0)
        except Exception:
            continue
        if sec_pg <= 0:
            continue
        # Index tab always → index page 1; section tab → this entry's section page 1
        if SECTION_PAGE_IDS.get(sec_pg, {}).get("id") == "entries_index":
            # Entries Index always has the permanent S_01_P1…P5 bookmarks.
            target = f"S_{sec_pg:02d}_P1"
        elif index_mode:
            # Optional sections do not have global S_* bookmarks. From the
            # index, take the user to the first entry's page in that section.
            target = f"E001_S{sec_pg:02d}_P1"
        elif entry_no is not None:
            target = f"E{int(entry_no):03d}_S{sec_pg:02d}_P1"
        else:
            # Defensive fallback: optional sections are always entry-scoped.
            target = f"E001_S{sec_pg:02d}_P1"
        try:
            pill_x = 1327.2 if is_left_handed() else float(cfg["x"])
            x0, y0 = pill_x, float(cfg["y"])
            x1, y1 = pill_x + float(cfg["w"]), float(cfg["y"]) + float(cfg["h"])
            rect = (x0, HEIGHT - y1, x1, HEIGHT - y0)
            pdf.linkAbsolute("", target, rect, thickness=0)
        except Exception:
            pass

    # --- Top-right index icon → Entries Index page 1 ---
    icon_dx = content_dx()  # top-bar icons are drawn inside the same shift
    try:
        idx_pg = None
        for p in (sections_to_emit or []):
            if SECTION_PAGE_IDS.get(p, {}).get("id") == "entries_index":
                idx_pg = int(p)
                break
        if idx_pg is None and MANDATORY_SECTION_PAGES:
            idx_pg = int(list(MANDATORY_SECTION_PAGES)[0])
        if idx_pg is not None:
            target = f"S_{idx_pg:02d}_P1"
            icons = globals().get("TOP_RIGHT_ICONS") or {}
            linked = False
            if isinstance(icons, dict):
                for name, icfg in icons.items():
                    if "index" in str(name).lower() or "daily_notes_index" in str(name):
                        try:
                            x = float(icfg.get("x", 0))
                            y = float(icfg.get("y", 0))
                            w = float(icfg.get("w", 63))
                            h = float(icfg.get("h", 57))
                            pdf.linkAbsolute("", target, (x + icon_dx, HEIGHT - (y + h), x + w + icon_dx, HEIGHT - y), thickness=0)
                            linked = True
                        except Exception:
                            pass
                        break
            if not linked:
                # Fallback hit-box for the index icon (top-right icon bar)
                try:
                    x, y, w, h = 1300.0, 40.0, 70.0, 60.0
                    pdf.linkAbsolute("", target, (x + icon_dx, HEIGHT - (y + h), x + w + icon_dx, HEIGHT - y), thickness=0)
                except Exception:
                    pass
    except Exception:
        pass


def build_hyperlink_layers(pdf, current_date, target_year=2026, page_num=1):
    mmdd = current_date.strftime('%m%d')
    month_mapping = {
        "JAN": "01", "FEB": "02", "MAR": "03", "APR": "04", "MAY": "05", "JUN": "06",
        "JUL": "07", "AUG": "08", "SEP": "09", "OCT": "10", "NOV": "11", "DEC": "12"
    }
    # Civil quarter starts (mm): Q1=Jan, Q2=Apr, Q3=Jul, Q4=Oct
    q_mapping = {"Q1": "01", "Q2": "04", "Q3": "07", "Q4": "10"}
    # Academic quarter starts: Q1=Aug, Q2=Nov, Q3=Feb, Q4=May
    q_mapping_academic = {"Q1": "08", "Q2": "11", "Q3": "02", "Q4": "05"}

    def _quarter_start_mmdd(q_label):
        """mmdd of the first day of this quarter in the active planner year."""
        if PLANNER_ACADEMIC_YEAR:
            q_num = int(q_label[1])
            q_date = list(iter_planner_quarter_starts(target_year))[q_num - 1]
            return q_date.strftime("%m%d")
        return f"{int(q_mapping[q_label]):02d}01"

    def _quarter_start_mmdd_for_month(month_num):
        """mmdd of the quarter that contains this month number (1–12)."""
        if PLANNER_ACADEMIC_YEAR:
            # Build a synthetic date in the correct civil year for this month
            civil_y = target_year + 1 if month_num <= 7 else target_year
            d = datetime.date(civil_y, month_num, 1)
            q_idx = academic_quarter_index(d)
            q_date = list(iter_planner_quarter_starts(target_year))[q_idx - 1]
            return q_date.strftime("%m%d")
        q_start = ((month_num - 1) // 3) * 3 + 1
        return f"{q_start:02d}01"

    # Page-type sets (must match generation frequencies)
    _DAILY_PAGES = {1, 2, 3, 23}
    _WEEKLY_PAGES = {8, 11, 14, 15, 16, 22, 25}
    _MONTHLY_PAGES = {4, 7, 10, 17, 18, 19, 20, 21, 24}
    _QUARTERLY_PAGES = {5, 9, 12}
    _CALENDAR_PAGES = {4, 5, 6}
    _ANNUAL_PAGE = 13

    def _sidebar_month_dest(month_num):
        """Month tab: content stays on section; calendars stay on calendars."""
        # Annual goals / pure calendar stack (incl. Yearly Calendar) → Monthly Reflection
        # (month number alone is unambiguous in civil and academic mode; bookmarks are D_<mm>01_P17)
        if page_num == _ANNUAL_PAGE or page_num in _CALENDAR_PAGES:
            return f"D_{month_num:02d}01_P17"
        # Quarterly pages (9/12): month tab moves to that month's Monthly Reflection
        if page_num in (9, 12):
            return f"D_{month_num:02d}01_P17"
        # Weekly content → first week-start inside that month
        if page_num in _WEEKLY_PAGES:
            ws = first_weekly_bookmark_for_month(target_year, month_num)
            return f"D_{ws.strftime('%m%d')}_P{page_num}"
        # Daily (incl. ADHD), monthly content, quarterly content (9/12) → stay on section
        if page_num in _DAILY_PAGES or page_num in _MONTHLY_PAGES or page_num in (9, 12):
            # For Q notes/tasks, land on the quarter that contains this month
            if page_num in (9, 12):
                return f"D_{_quarter_start_mmdd_for_month(month_num)}_P{page_num}"
            return f"D_{month_num:02d}01_P{page_num}"
        return f"D_{month_num:02d}01_P4"

    def _sidebar_quarter_dest(q_label):
        """Quarter tab: prefer Quarterly Reflection (page 9) when present.
        Otherwise open that quarter within the current section."""
        mmdd = _quarter_start_mmdd(q_label)
        # Journal product: Q1–Q4 always open quarterly reflection
        if 9 in included_pages:
            return f"D_{mmdd}_P9"
        if page_num == _ANNUAL_PAGE or page_num in _CALENDAR_PAGES:
            return f"D_{mmdd}_P5"
        if page_num in _WEEKLY_PAGES:
            q_num = int(q_label[1])
            ws = first_weekly_bookmark_for_quarter(target_year, q_num)
            return f"D_{ws.strftime('%m%d')}_P{page_num}"
        return f"D_{mmdd}_P{page_num}"

    # --- 1. Map Sidebar (own position; not content-shifted) ---
    for label, cfg in SIDEBAR_CONFIG.items():
        if cfg["type"] == "Y":
            # Yearly calendar page removed in Smart Notebook — do not emit link
            continue
        elif cfg["type"] == "Q":
            target = _sidebar_quarter_dest(label)
            # Only link if destination page type is available
            try:
                dest_pg = 5 if target.endswith("_P5") or "YEARLY" in target else int(target.rsplit("_P", 1)[1])
            except Exception:
                dest_pg = 5
            if dest_pg in included_pages or dest_pg == 6 or dest_pg == 5:
                pdf.linkAbsolute("", target, sidebar_lrect(cfg), thickness=0)
            continue
        elif cfg["type"] == "M":
            month_num = int(month_mapping[label])
            target = _sidebar_month_dest(month_num)
            try:
                dest_pg = int(target.rsplit("_P", 1)[1])
            except Exception:
                dest_pg = 4
            if dest_pg in included_pages or dest_pg == 6 or dest_pg == 4:
                pdf.linkAbsolute("", target, sidebar_lrect(cfg), thickness=0)
            continue

    # --- 2. Map Top Right Icons (content-shifted) ---
    target_spending = f"D_{current_date.strftime('%m')}01_P19"
    target_finance = f"D_{current_date.strftime('%m')}01_P18"
    # Monthly calendar lives only on the 1st of each month
    target_calendar = f"D_{current_date.strftime('%m')}01_P4"
    target_tasks = f"D_{mmdd}_P1"

    target_monthly_notes = f"D_{current_date.strftime('%m')}01_P7"
    target_monthly_tracker = f"D_{current_date.strftime('%m')}01_P20"
    target_daily_notes_index = f"D_{current_date.strftime('%m')}01_P21"
    target_monthly_plan = f"D_{current_date.strftime('%m')}01_P24"

    # Weekly section icons:
    # - Already on a weekly page → stay on this week
    # - Any other page → month overpowers week (see weekly_landing_for_date)
    _WEEKLY_PAGES_NAV = {8, 11, 14, 15, 16, 22, 25}
    if page_num in _WEEKLY_PAGES_NAV:
        week_start = planner_week_bookmark_date(current_date, target_year)
    else:
        week_start = weekly_landing_for_date(current_date, target_year)

    target_weekly_notes = f"D_{week_start.strftime('%m%d')}_P8"
    target_weekly_schedule = f"D_{week_start.strftime('%m%d')}_P22"
    target_weekly_plan = f"D_{week_start.strftime('%m%d')}_P25"

    if PLANNER_ACADEMIC_YEAR:
        q_idx = academic_quarter_index(current_date)
        q_start_date = list(iter_planner_quarter_starts(target_year))[q_idx - 1]
        q_mmdd = q_start_date.strftime("%m%d")
    else:
        current_q = (current_date.month - 1) // 3 + 1
        start_month = (current_q - 1) * 3 + 1
        q_mmdd = f"{start_month:02d}01"
    target_quarterly_notes = f"D_{q_mmdd}_P9"

    target_monthly_tasks = f"D_{current_date.strftime('%m')}01_P10"
    target_weekly_tasks = f"D_{week_start.strftime('%m%d')}_P11"
    target_quarterly_tasks = f"D_{q_mmdd}_P12"
    target_meal_plan = f"D_{week_start.strftime('%m%d')}_P14"
    target_wellness_tracker = f"D_{week_start.strftime('%m%d')}_P15"
    target_weekly_review = f"D_{week_start.strftime('%m%d')}_P16"
    target_monthly_review = f"D_{current_date.strftime('%m')}01_P17"

    icon_targets = [
        ("weekly_schedule_icon", target_weekly_schedule),
        ("daily_notes_index_icon", target_daily_notes_index),
        ("tracker_icon", target_monthly_tracker),
        ("spending_icon", target_spending),
        ("finance_icon", target_finance),
        ("review_icon", target_weekly_review),
        ("monthly_review_icon", target_monthly_review),
        ("wellness_icon", target_wellness_tracker),
        ("calendar_icon", target_calendar),
        ("daily_icon", target_tasks),
        ("monthly_notes_icon", target_monthly_notes),
        ("weekly_notes_icon", target_weekly_notes),
        ("quarterly_notes_icon", target_quarterly_notes),
        ("monthly_tasks_icon", target_monthly_tasks),
        ("weekly_tasks_icon", target_weekly_tasks),
        ("quarterly_tasks_icon", target_quarterly_tasks),
        ("meal_plan_icon", target_meal_plan),
        ("monthly_plan_icon", target_monthly_plan),
        ("weekly_plan_icon", target_weekly_plan)
    ]

    for icon_name, target in icon_targets:
        target_pg = int(target.split('_P')[1])
        if icon_name in TOP_RIGHT_ICONS and (target_pg in included_pages or target_pg == 6):
            cfg = TOP_RIGHT_ICONS[icon_name]
            y1 = to_pdf_y(cfg["y"], cfg["h"])
            pdf.linkAbsolute("", target, lrect(cfg["x"], y1, cfg["x"] + cfg["w"], y1 + cfg["h"]), thickness=0)

    # Annual Goals: single fixed destination
    if 13 in included_pages and "annual_goals_icon" in TOP_RIGHT_ICONS:
        cfg = TOP_RIGHT_ICONS["annual_goals_icon"]
        y1 = to_pdf_y(cfg["y"], cfg["h"])
        # ANNUAL_GOALS_PAGE not emitted in Smart Notebook
        # pdf.linkAbsolute("", "ANNUAL_GOALS_PAGE",
        #                  lrect(cfg["x"], y1, cfg["x"] + cfg["w"], y1 + cfg["h"]), thickness=0)

    # ADHD Planner: optional section 23, or daily slot (page 1) when ADHD-as-daily
    if "adhd_planner_icon" in TOP_RIGHT_ICONS:
        cfg = TOP_RIGHT_ICONS["adhd_planner_icon"]
        y1 = to_pdf_y(cfg["y"], cfg["h"])
        if PLANNER_ADHD_AS_DAILY:
            pdf.linkAbsolute("", f"D_{mmdd}_P1",
                             lrect(cfg["x"], y1, cfg["x"] + cfg["w"], y1 + cfg["h"]), thickness=0)
        elif 23 in included_pages:
            pdf.linkAbsolute("", f"D_{mmdd}_P23",
                             lrect(cfg["x"], y1, cfg["x"] + cfg["w"], y1 + cfg["h"]), thickness=0)

    # --- Prev/Next Base Navigation Rects (content-shifted) ---
    TAP_PADDING = 15.0
    c_prev = WEEK_NAV_CONFIG["prev_btn"]
    px1, py1 = c_prev["x"], to_pdf_y(c_prev["y"], c_prev["h"])
    prev_rect = lrect(px1 - TAP_PADDING, py1 - TAP_PADDING, px1 + c_prev["w"] + TAP_PADDING, py1 + c_prev["h"] + TAP_PADDING)

    c_next = WEEK_NAV_CONFIG["next_btn"]
    nx1, ny1 = c_next["x"], to_pdf_y(c_next["y"], c_next["h"])
    next_rect = lrect(nx1 - TAP_PADDING, ny1 - TAP_PADDING, nx1 + c_next["w"] + TAP_PADDING, ny1 + c_next["h"] + TAP_PADDING)

    # Standard top-right prev/next buttons for pages 4-22 (and chrome)
    tr_prev_rect = lrect(1181.0, to_pdf_y(113.6, 37.3), 1181.0 + 95.8, to_pdf_y(113.6, 37.3) + 37.3)
    tr_next_rect = lrect(1283.2, to_pdf_y(113.6, 37.3), 1283.2 + 95.8, to_pdf_y(113.6, 37.3) + 37.3)

    # --- Daily Sub-Buttons (1, 2, 3) & Weekly Pills ---
    # Also treat ADHD (23) as a daily page for day-pill / week-nav purposes.
    if page_num in [1, 2, 3, 23]:
        # Normal daily stack: sub-page buttons + week day pills + week prev/next
        if page_num in [1, 2, 3, 4, 5] and not PLANNER_ADHD_AS_DAILY:
            for num, cfg in BUTTONS_CONFIG.items():
                if num in included_pages:
                    yb = to_pdf_y(cfg["y"], cfg["h"])
                    pdf.linkAbsolute("", f"D_{mmdd}_P{num}",
                                     lrect(cfg["x"], yb, cfg["x"] + cfg["w"], yb + cfg["h"]), thickness=0)

            true_week_start = get_week_start(current_date, context="weekly")
            for i in range(7):
                day_date = true_week_start + datetime.timedelta(days=i)
                # Out-of-range (prev/next year gray days) → nearest in-range day
                land = nearest_in_planner_range(day_date, target_year)
                bx = WEEKLY_CONFIG[i]["box_x"]
                pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P{page_num}",
                                 lrect(bx, HEIGHT - WEEK_BOX_Y - 60.0,
                                       bx + WEEK_BOX_W, HEIGHT - WEEK_BOX_Y), thickness=0)

            curr_ws = get_week_start(current_date, context="weekly")
            prev_ws = curr_ws - datetime.timedelta(days=7)
            next_ws = curr_ws + datetime.timedelta(days=7)
            offset = (current_date - curr_ws).days
            year_start = planner_range_start(target_year)
            year_end = planner_range_end(target_year)

            # Week arrows: land on same weekday offset, clamped into planner range.
            # Do NOT use civil year equality — academic span crosses New Year.
            if current_date > year_start:
                prev_land = prev_ws + datetime.timedelta(days=offset)
                if prev_land < year_start:
                    prev_land = year_start
                if prev_land > year_end:
                    prev_land = year_end
                pdf.linkAbsolute("", f"D_{prev_land.strftime('%m%d')}_P{page_num}", prev_rect, thickness=0)

            if current_date < year_end:
                next_land = next_ws + datetime.timedelta(days=offset)
                if next_land > year_end:
                    next_land = year_end
                if next_land < year_start:
                    next_land = year_start
                pdf.linkAbsolute("", f"D_{next_land.strftime('%m%d')}_P{page_num}", next_rect, thickness=0)

        # ADHD optional (23) or ADHD-as-daily (page 1): day-by-day prev/next only (chrome triangles)
        if page_num == 23 or (page_num == 1 and PLANNER_ADHD_AS_DAILY):
            year_start = planner_range_start(target_year)
            year_end = planner_range_end(target_year)
            if current_date > year_start:
                prev_d = current_date - datetime.timedelta(days=1)
                pdf.linkAbsolute("", f"D_{prev_d.strftime('%m%d')}_P{page_num}", tr_prev_rect, thickness=0)
            if current_date < year_end:
                next_d = current_date + datetime.timedelta(days=1)
                pdf.linkAbsolute("", f"D_{next_d.strftime('%m%d')}_P{page_num}", tr_next_rect, thickness=0)

    # --- Monthly Calendar Links (Page 4) ---
    if page_num == 4:
        year, month = current_date.year, current_date.month
        if 4 in included_pages:
            prev_m = planner_prev_month_date(current_date, target_year)
            next_m = planner_next_month_date(current_date, target_year)
            if prev_m is not None:
                pdf.linkAbsolute("", f"D_{prev_m.strftime('%m%d')}_P4", tr_prev_rect, thickness=0)
            if next_m is not None:
                pdf.linkAbsolute("", f"D_{next_m.strftime('%m%d')}_P4", tr_next_rect, thickness=0)

        cal_matrix = planner_monthcalendar(year, month)
        GRID_START_Y, DYNAMIC_ROW_GAP = 219.1, (1826.5 - 219.1) / len(cal_matrix)
        for row_idx, week in enumerate(cal_matrix):
            row_top = GRID_START_Y + (row_idx * DYNAMIC_ROW_GAP)
            valid_day = max(week)
            if valid_day > 0:
                # Month overpowers week: land on first day of *this* month in the row
                land = first_in_month_day_of_week(year, month, week)
                week_cx = CALENDAR_HEADER_CONFIG[0]["x"] + (CALENDAR_HEADER_CONFIG[0]["w"] / 2.0) - 2.5
                if 1 in included_pages:
                    pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                     lrect(week_cx - 20, HEIGHT - row_top - (DYNAMIC_ROW_GAP / 2.0) - 25,
                                           week_cx + 20, HEIGHT - row_top - (DYNAMIC_ROW_GAP / 2.0) + 25), thickness=0)
            for col_idx, day_val in enumerate(week):
                if day_val > 0:
                    if 1 in included_pages:
                        pdf.linkAbsolute("",
                                         f"D_{datetime.date(year, month, day_val).strftime('%m%d')}_P1",
                                         lrect(289.2 + (col_idx * 172.0),
                                               HEIGHT - (row_top + 10.5 + 31.6),
                                               289.2 + (col_idx * 172.0) + 43.5,
                                               HEIGHT - (row_top + 10.5)), thickness=0)

    # --- Quarterly Overview Links (Page 5) ---
    if page_num == 5:
        year = current_date.year
        q_starts = list(iter_planner_quarter_starts(target_year))
        # Find current quarter index by matching month of representative date
        cur_key = datetime.date(current_date.year, current_date.month, 1)
        try:
            qi = next(i for i, d in enumerate(q_starts) if d.month == cur_key.month and d.year == cur_key.year)
        except StopIteration:
            qi = 0
        if qi > 0 and 5 in included_pages:
            pdf.linkAbsolute("", f"D_{q_starts[qi - 1].strftime('%m%d')}_P5", tr_prev_rect, thickness=0)
        if qi < len(q_starts) - 1 and 5 in included_pages:
            pdf.linkAbsolute("", f"D_{q_starts[qi + 1].strftime('%m%d')}_P5", tr_next_rect, thickness=0)

        x_cols = [140, 195, 250, 305, 360, 415, 470, 525]
        if PLANNER_ACADEMIC_YEAR:
            base_year = year if current_date.month >= 8 else year - 1
            _q_months = academic_quarter_months(base_year, academic_quarter_index(current_date))
        else:
            start_month = (((current_date.month - 1) // 3 + 1) - 1) * 3 + 1
            _q_months = [(year, start_month + i) for i in range(3)]
        for i in range(3):
            civil_y, month = _q_months[i]
            base_y = 140 + (i * 550)
            for row_idx, week in enumerate(planner_monthcalendar(civil_y, month)):
                valid_day = max(week)
                if valid_day > 0:
                    y1, y2 = HEIGHT - (base_y + 112 + (row_idx * 50) + 24), HEIGHT - (
                            base_y + 112 + (row_idx * 50) - 10)
                    land = first_in_month_day_of_week(civil_y, month, week)
                    if 1 in included_pages:
                        pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                         lrect(x_cols[0], y1, x_cols[0] + 26.2, y2), thickness=0)
                    for col_idx, day_val in enumerate(week):
                        if day_val > 0:
                            if 1 in included_pages:
                                pdf.linkAbsolute("",
                                                 f"D_{datetime.date(civil_y, month, day_val).strftime('%m%d')}_P1",
                                                 lrect(x_cols[col_idx + 1], y1,
                                                       x_cols[col_idx + 1] + 26.2, y2), thickness=0)

    # --- Yearly Overview Links (Page 6) ---
    if page_num == 6:
        year = current_date.year
        if PLANNER_ACADEMIC_YEAR:
            base_year = year if current_date.month >= 8 else year - 1
            month_dates = list(iter_planner_month_starts(base_year))
        else:
            month_dates = [datetime.date(year, m, 1) for m in range(1, 13)]
        col_starts, row_bases = [130.0, 567.1, 1004.2], [140.0, 563.0, 986.0, 1409.0]
        for idx, month_date in enumerate(month_dates):
            m = month_date.month
            civil_y = month_date.year
            base_x, base_y = col_starts[idx % 3], row_bases[idx // 3]
            for r_idx, week in enumerate(planner_monthcalendar(civil_y, m)):
                valid_day = max(week)
                if valid_day > 0:
                    y1, y2 = HEIGHT - (base_y + 100.0 + (r_idx * 50.0) + 20.0), HEIGHT - (
                            base_y + 100.0 + (r_idx * 50.0) - 20.0)
                    land = first_in_month_day_of_week(civil_y, m, week)
                    if 1 in included_pages:
                        pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                         lrect(base_x + 13.6 - 23.4, y1, base_x + 13.6 + 23.4, y2),
                                         thickness=0)
                    for c_idx, day_val in enumerate(week):
                        if day_val > 0:
                            cx = base_x + 13.6 + ((c_idx + 1) * 46.8)
                            if 1 in included_pages:
                                pdf.linkAbsolute("",
                                                 f"D_{datetime.date(civil_y, m, day_val).strftime('%m%d')}_P1",
                                                 lrect(cx - 23.4, y1, cx + 23.4, y2), thickness=0)

    # --- Monthly Pages Nav (7, 10, 16, 17, 18, 19, 21) ---
    if page_num in [7, 10, 17, 18, 19, 20, 21, 24]:
        year, month = current_date.year, current_date.month
        if page_num in included_pages:
            prev_m = planner_prev_month_date(current_date, target_year)
            next_m = planner_next_month_date(current_date, target_year)
            if prev_m is not None:
                pdf.linkAbsolute("", f"D_{prev_m.strftime('%m%d')}_P{page_num}", tr_prev_rect, thickness=0)
            if next_m is not None:
                pdf.linkAbsolute("", f"D_{next_m.strftime('%m%d')}_P{page_num}", tr_next_rect, thickness=0)

        if page_num in [19, 20, 21]:
            num_days = calendar.monthrange(year, month)[1]
            # Match draw_* geometry for accurate DATE+DAY text hit boxes
            if page_num == 21:
                table_start_y = 180.2
                date_font = 25.0
                date_x = 135.0
                day_x = 189.0
            else:
                table_start_y = 220.0
                date_font = 21.0
                date_x = 130.0 + 17.0
                day_x = 130.0 + 59.0
            row_h = (1826.5 - table_start_y) / num_days
            for i in range(num_days):
                day_date = datetime.date(year, month, i + 1)
                row_mid_y = table_start_y + (i * row_h) + (row_h / 2.0)
                date_str = f"{i + 1:02d}"
                day_str = planner_weekday_initial(day_date)
                # Full span from date digits through weekday initial
                left = date_x - 6.0
                right = (355.0 if page_num == 21 else
                         day_x + pdf.stringWidth(day_str, "Montserrat", date_font) + 16.0)
                if 1 in included_pages:
                    pdf.linkAbsolute("",
                                     f"D_{day_date.strftime('%m%d')}_P1",
                                     lrect(left, HEIGHT - row_mid_y - date_font * 0.9,
                                           right, HEIGHT - row_mid_y + date_font * 0.7),
                                     thickness=0)

        if page_num == 24:
            cal_matrix = planner_monthcalendar(year, month)
            row_h = (1826.5 - 180.2) / len(cal_matrix)
            font_size_left = 17.0 * 1.25
            for i, week in enumerate(cal_matrix):
                row_y = 180.2 + (i * row_h)
                valid = [d for d in week if d != 0]
                start_day, end_day = valid[0], valid[-1]
                label = f"WEEK {i + 1:02d}  ({start_day:02d} - {end_day:02d})"
                text_w = pdf.stringWidth(label, "Montserrat-SemiBold", font_size_left)
                text_y = row_y + 23.2
                baseline = HEIGHT - text_y - (font_size_left * 0.35)
                if 1 in included_pages:
                    first_in_month = datetime.date(year, month, start_day)
                    pad_x, pad_y = 28.0, 14.0
                    pdf.linkAbsolute("",
                                     f"D_{first_in_month.strftime('%m%d')}_P1",
                                     lrect(130.0 - 6.0, baseline - pad_y,
                                           130.0 + text_w + pad_x, baseline + font_size_left + pad_y),
                                     thickness=0)

    # --- Weekly Pages Nav ---
    if page_num in [8, 11, 14, 15, 16, 22, 25]:
        year_start = planner_range_start(target_year)
        year_end = planner_range_end(target_year)
        curr_week_start = planner_week_bookmark_date(current_date, target_year)
        # Raw prev/next week starts (true calendar), then clamp into range
        raw_prev = get_week_start(curr_week_start - datetime.timedelta(days=7), context="weekly")
        raw_next = get_week_start(curr_week_start + datetime.timedelta(days=7), context="weekly")
        weeks = collect_year_week_starts(target_year)
        if page_num in included_pages and weeks:
            first_w, last_w = weeks[0], weeks[-1]
            if curr_week_start > first_w:
                prev_week_start = planner_week_bookmark_date(raw_prev, target_year)
                if prev_week_start < first_w:
                    prev_week_start = first_w
                if prev_week_start != curr_week_start:
                    pdf.linkAbsolute("", f"D_{prev_week_start.strftime('%m%d')}_P{page_num}", tr_prev_rect, thickness=0)
            if curr_week_start < last_w:
                next_week_start = planner_week_bookmark_date(raw_next, target_year)
                if next_week_start > last_w:
                    next_week_start = last_w
                if next_week_start != curr_week_start:
                    pdf.linkAbsolute("", f"D_{next_week_start.strftime('%m%d')}_P{page_num}", tr_next_rect, thickness=0)

        # True calendar week for day-level links on this weekly page
        true_ws = get_week_start(current_date, context="weekly")

        if page_num == 22:
            # Header day labels: full "DAY DD" text hit targets (match draw geometry)
            time_col_w = 92.0 if PLANNER_SCHEDULE_HALF_HOUR else 60.0
            x_time_div = 130.0 + time_col_w
            col_w = (1379.0 - x_time_div) / 7.0
            header_font = 17.0 * 1.25
            days_list = planner_weekday_abbrs(context="weekly")
            row_h_hdr = (1826.5 - 180.2) / 31.0  # total_rows = 1 + 15*2 = 31
            for i in range(7):
                d = true_ws + datetime.timedelta(days=i)
                if 1 not in included_pages:
                    continue
                land = nearest_in_planner_range(d, target_year)
                day_str = f"{days_list[i]} {d.strftime('%d')}"
                tw = pdf.stringWidth(day_str, "Montserrat-SemiBold", header_font)
                cx = x_time_div + (i * col_w) + (col_w / 2.0)
                y_top = HEIGHT - 180.2
                y_bot = HEIGHT - (180.2 + row_h_hdr)
                pad = 18.0
                pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                 lrect(cx - tw / 2.0 - pad, y_bot + 1.0, cx + tw / 2.0 + pad, y_top - 1.0),
                                 thickness=0)

        if page_num == 25:
            row_h = (1826.5 - 180.2) / 7
            font_size_left = 17.0 * 1.25
            for i in range(7):
                day_date = true_ws + datetime.timedelta(days=i)
                if 1 not in included_pages:
                    continue
                land = nearest_in_planner_range(day_date, target_year)
                row_y = 180.2 + (i * row_h)
                label = f"{day_date.strftime('%A').upper()[:3]}  {day_date.strftime('%d')}"
                text_w = pdf.stringWidth(label, "Montserrat-SemiBold", font_size_left)
                text_y = row_y + 23.2
                baseline = HEIGHT - text_y - (font_size_left * 0.35)
                pad_x, pad_y = 28.0, 14.0
                pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                 lrect(130.0 - 6.0, baseline - pad_y,
                                       130.0 + text_w + pad_x, baseline + font_size_left + pad_y),
                                 thickness=0)

        if page_num == 14:
            # Meal plan: rotated day labels; geometry matches draw_meal_plan_elements
            meals_ys = [180.2, 450.3, 650.5, 885.7, 1120.9, 1356.1, 1591.3, 1826.5]
            days = planner_weekday_abbrs(context="weekly")
            font_size_days = 18.0 * 1.25
            for i in range(7):
                d = true_ws + datetime.timedelta(days=i)
                if 1 not in included_pages:
                    continue
                land = nearest_in_planner_range(d, target_year)
                day_str = f"{days[i]}  {d.strftime('%d')}"
                tw = pdf.stringWidth(day_str, "Montserrat", font_size_days)
                mid_y = (meals_ys[i] + meals_ys[i + 1]) / 2.0
                pad = 22.0
                pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                 lrect(125.0, HEIGHT - mid_y - tw / 2.0 - pad,
                                       180.0, HEIGHT - mid_y + tw / 2.0 + pad),
                                 thickness=0)

        if page_num == 15:
            # Wellness: rotated day labels; geometry matches draw_wellness_tracker_elements
            y_lines = [180.2, 224.9, 453.8, 682.5, 911.3, 1140.1, 1368.9, 1597.7, 1826.5]
            days = planner_weekday_abbrs(context="weekly")
            font_size_days = 18.0 * 1.25
            for i in range(7):
                d = true_ws + datetime.timedelta(days=i)
                if 1 not in included_pages:
                    continue
                land = nearest_in_planner_range(d, target_year)
                day_str = f"{days[i]}  {d.strftime('%d')}"
                tw = pdf.stringWidth(day_str, "Montserrat", font_size_days)
                mid_y = (y_lines[i + 1] + y_lines[i + 2]) / 2.0
                pad = 22.0
                pdf.linkAbsolute("", f"D_{land.strftime('%m%d')}_P1",
                                 lrect(125.0, HEIGHT - mid_y - tw / 2.0 - pad,
                                       180.0, HEIGHT - mid_y + tw / 2.0 + pad),
                                 thickness=0)

    # --- Quarterly Pages Nav (9, 12) ---
    if page_num in [9, 12]:
        q_starts = list(iter_planner_quarter_starts(target_year))
        cur_key = datetime.date(current_date.year, current_date.month, 1)
        try:
            qi = next(i for i, d in enumerate(q_starts) if d.month == cur_key.month and d.year == cur_key.year)
        except StopIteration:
            qi = 0
        if qi > 0 and page_num in included_pages:
            pdf.linkAbsolute("",
                             f"D_{q_starts[qi - 1].strftime('%m%d')}_P{page_num}",
                             tr_prev_rect, thickness=0)
        if qi < len(q_starts) - 1 and page_num in included_pages:
            pdf.linkAbsolute("",
                             f"D_{q_starts[qi + 1].strftime('%m%d')}_P{page_num}",
                             tr_next_rect, thickness=0)

def draw_annual_goals_page(pdf, page_num, notes_lines=False, indent="Numbered"):
    """Annual Goals. right indent 140, DUE BY SemiBold, perfect Plans/Notes box."""
    if page_num != 13:
        return
    left, right = 132.9, 1379.0
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)

    top_y = 139.0
    page_bottom = 1826.5
    # Comfortable gap between last writing line and notes box
    gap_before_notes = 72.0
    rem_y_top = 1320.0
    rem_h = page_bottom - rem_y_top  # box ends exactly at page_bottom

    set_last = rem_y_top - gap_before_notes
    set_count = 15
    gap = (set_last - top_y) / set_count
    ys = [top_y + (i + 1) * gap for i in range(set_count)]

    indent_x = right - 140.0

    pdf.setLineWidth(1)
    pdf.setDash()
    pdf.line(left, HEIGHT - top_y, right, HEIGHT - top_y)
    for y in ys:
        pdf.line(left, HEIGHT - y, right, HEIGHT - y)

    pdf.setDash(3, 3)
    pdf.line(indent_x, HEIGHT - top_y, indent_x, HEIGHT - ys[-1])
    pdf.setDash()

    due_font = 20.0
    due_cx = (indent_x + right) / 2.0
    due_y = top_y - 18.0
    pdf.setFillColor(COLOR_TEXT)
    _due = "DUE BY"
    _cs = title_cs(0.0)
    _dw = pdf.stringWidth(_due, "Montserrat-SemiBold", due_font) + _cs * max(len(_due) - 1, 0)
    to = pdf.beginText(due_cx - _dw / 2.0, HEIGHT - due_y - due_font * 0.35)
    to.setFont("Montserrat-SemiBold", due_font)
    to.setCharSpace(_cs)
    to.textOut(_due)
    pdf.drawText(to)

    gap_bounds = [top_y] + ys
    if indent == "Checkboxes":
        box, bx = 29.0, 142.6
        for i in range(set_count):
            mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
            pdf.rect(bx, HEIGHT - mid_y - box / 2.0, box, box, stroke=1, fill=0)
    else:
        circle_d, circle_x, circle_font = 33.8, 140.1, 18
        for i in range(set_count):
            mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
            cy = HEIGHT - mid_y
            pdf.circle(circle_x + circle_d / 2.0, cy, circle_d / 2.0, stroke=1, fill=0)
            pdf.setFont("Montserrat", circle_font)
            pdf.drawCentredString(circle_x + circle_d / 2.0, cy - circle_font * 0.35, str(i + 1))

    # Perfect closed rectangle for Plans / Notes
    pdf.setLineWidth(1)
    pdf.setDash()
    pdf.setStrokeColor(COLOR_BLACK)
    box_x = left
    box_w = right - left
    box_y_pdf = HEIGHT - rem_y_top - rem_h
    pdf.rect(box_x, box_y_pdf, box_w, rem_h, stroke=1, fill=0)

    title_band_y = rem_y_top - 38.0
    pdf.setFillColor(COLOR_TEXT)
    text_obj = pdf.beginText(130.0, (HEIGHT - (title_band_y + 27.2)) + 4.0)
    text_obj.setFont("Montserrat-SemiBold", 21.75)
    text_obj.setCharSpace(title_cs(0.0))
    text_obj.textOut("PLANS / NOTES")
    pdf.drawText(text_obj)

    if notes_lines:
        inner_h = rem_h
        line_gap = 53.1
        n_lines = max(1, int(round(inner_h / line_gap)) - 1)
        exact_gap = inner_h / (n_lines + 1)
        pdf.setLineWidth(1)
        pdf.setDash()
        for i in range(1, n_lines + 1):
            y = rem_y_top + i * exact_gap
            pdf.line(left, HEIGHT - y, right, HEIGHT - y)


def draw_adhd_planner_page(pdf, page_num, sched_start=6, time_fmt=None, time_diff="60 mins",
                            show_small_wins=True, show_rewards=True,
                            small_wins_indent="None", rewards_indent="None",
                            extend_brain_dump=False):
    """ADHD Planner. fixed inter-section spacing; only line counts change when sections toggle.

    Drawn for optional section page 23, or for page 1 when PLANNER_ADHD_AS_DAILY is on.
    """
    if page_num == 23:
        pass
    elif page_num == 1 and PLANNER_ADHD_AS_DAILY:
        pass
    else:
        return
    pdf.setStrokeColor(COLOR_BLACK)
    pdf.setFillColor(COLOR_TEXT)

    def _header(text, x, y, h=27.2):
        baseline = (HEIGHT - (y + h)) + 4.0
        t = pdf.beginText(x, baseline)
        t.setFont("Montserrat-SemiBold", 21.75)
        t.setCharSpace(title_cs(0.0))
        t.textOut(text)
        pdf.drawText(t)

    content_top = 180.2
    title_to_topline = 38.0
    title_y = content_top - title_to_topline
    _header("TIME BLOCKS", 130.0, y=title_y)
    _header("PRIORITIES", 784.3, y=title_y)

    line_gap = 53.1
    # Baseline (all sections on, 12 hours). inter_gap is FIXED from this
    base_hours = 12
    base_first_body = content_top + 53.2
    base_n_body = base_hours * 2
    base_content_bottom = base_first_body + (base_n_body - 1) * line_gap
    base_writing = 3 + 5 + 3 + 2 + 3  # 16
    base_n_sec = 5
    base_span = base_content_bottom - content_top
    fixed_inter_gap = (base_span - base_writing * line_gap) / (base_n_sec - 1)

    # Extend Brain Dump only if at least one optional section is off
    can_extend = bool(extend_brain_dump and (not show_small_wins or not show_rewards))
    num_hours = 11 if can_extend else 12
    first_body = content_top + 53.2
    n_body = num_hours * 2
    content_bottom = first_body + (n_body - 1) * line_gap

    page_bottom = 1826.5
    gap_after_blocks = 72.0
    rem_y_top = content_bottom + gap_after_blocks
    rem_h = page_bottom - rem_y_top
    if rem_h < 80:
        rem_h = 80.0
        rem_y_top = page_bottom - rem_h

    left_full, right_full = 132.9, 1379.0
    pdf.setLineWidth(1)
    pdf.setDash()
    pdf.rect(left_full, HEIGHT - rem_y_top - rem_h, right_full - left_full, rem_h, stroke=1, fill=0)
    notes_title_y = rem_y_top - 38.0
    _header("BRAIN DUMP", 130.0, y=notes_title_y)

    # ---- Left schedule ----
    sched_left, sched_right = 130.0, 746.3
    try:
        start_hour = int(str(sched_start).strip())
    except Exception:
        start_hour = 6
    half = (time_diff == "30 mins")

    body_ys = [first_body + i * line_gap for i in range(n_body)]
    line_ys = [content_top] + body_ys

    shift_v = 36.0 if half else 0.0
    v1 = sched_left + (836.5 - 784.3) + shift_v
    v2 = sched_left + (860.6 - 784.3) + shift_v
    time_cx = (sched_left + v1) / 2.0 - 5.0  # slight left so labels feel centred in the time column

    pdf.setLineWidth(1)
    for i, y in enumerate(line_ys):
        y_pdf = HEIGHT - y
        if i == 0 or i % 2 == 0:
            pdf.setDash()
            pdf.line(sched_left, y_pdf, sched_right, y_pdf)
        else:
            pdf.setDash(3, 3)
            pdf.line(sched_left, y_pdf, sched_right, y_pdf)

    pdf.setDash(3, 3)
    pdf.line(v1, HEIGHT - content_top, v1, HEIGHT - content_bottom)
    pdf.line(v2, HEIGHT - content_top, v2, HEIGHT - content_bottom)
    pdf.setDash()

    SCALE = 1.25
    time_font = 15.5 * SCALE
    pdf.setFont("Montserrat-Bold", time_font)
    effective_fmt = time_fmt if time_fmt in ("12 Hour", "24 Hour") else PLANNER_TIME_FORMAT

    def _lbl(h, m=0):
        h24 = h % 24
        if effective_fmt == "12 Hour":
            hh = h24 % 12 or 12
            return f"{hh:02d}:{m:02d}" if half or m else f"{hh:02d}"
        return f"{h24:02d}:{m:02d}" if half or m else f"{h24:02d}"

    for hour_i in range(num_hours):
        top_b = line_ys[2 * hour_i]
        mid_b = line_ys[2 * hour_i + 1]
        bot_b = line_ys[2 * hour_i + 2]
        hour_val = start_hour + hour_i
        if half:
            y00 = (top_b + mid_b) / 2.0
            y30 = (mid_b + bot_b) / 2.0
            pdf.drawCentredString(time_cx, HEIGHT - y00 - time_font * 0.35, _lbl(hour_val, 0))
            pdf.drawCentredString(time_cx, HEIGHT - y30 - time_font * 0.35, _lbl(hour_val, 30))
        else:
            y00 = (top_b + mid_b) / 2.0
            pdf.drawCentredString(time_cx, HEIGHT - y00 - time_font * 0.35, _lbl(hour_val))

    # ---- Right sections: fixed inter_gap; only line counts change ----
    sections = [
        {"title": "PRIORITIES", "n": 3, "indent": "numbered", "draw_title": False},
        {"title": "TASKS", "n": 5, "indent": "check", "draw_title": True},
        {"title": "OPTIONAL TASKS", "n": 3, "indent": "check", "draw_title": True},
    ]
    if show_small_wins:
        sections.append({"title": "SMALL WINS", "n": 2, "indent": small_wins_indent, "draw_title": True})
    if show_rewards:
        sections.append({"title": "MY REWARDS", "n": 3, "indent": rewards_indent, "draw_title": True})

    n_sec = len(sections)
    base_lines = sum(s["n"] for s in sections)

    # Available span to content_bottom with FIXED inter gaps
    span = content_bottom - content_top
    fixed_gaps_total = (n_sec - 1) * fixed_inter_gap if n_sec > 1 else 0.0
    lines_budget = int(round((span - fixed_gaps_total) / line_gap))
    if lines_budget < base_lines:
        lines_budget = base_lines
    extra = lines_budget - base_lines

    # Distribute extra lines equally across active sections
    if extra > 0 and n_sec > 0:
        for i in range(extra):
            sections[i % n_sec]["n"] += 1

    r_left, r_right = 784.3, 1379.0
    y_cursor = content_top
    for si, sec in enumerate(sections):
        top_line_y = y_cursor
        n = sec["n"]
        ys = [top_line_y + (i + 1) * line_gap for i in range(n)]

        if sec["draw_title"]:
            sec_title_y = top_line_y - title_to_topline
            _header(sec["title"], r_left, y=sec_title_y)

        pdf.setLineWidth(1)
        pdf.setDash()
        pdf.line(r_left, HEIGHT - top_line_y, r_right, HEIGHT - top_line_y)
        for y in ys:
            pdf.line(r_left, HEIGHT - y, r_right, HEIGHT - y)

        gap_bounds = [top_line_y] + ys
        ind = sec.get("indent", "None")
        if ind in ("Numbered", "numbered"):
            circle_d, circle_x, cfont = 33.8, r_left + 10.1, 18
            for i in range(n):
                mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
                cy = HEIGHT - mid_y
                pdf.circle(circle_x + circle_d / 2.0, cy, circle_d / 2.0, stroke=1, fill=0)
                pdf.setFont("Montserrat", cfont)
                pdf.drawCentredString(circle_x + circle_d / 2.0, cy - cfont * 0.35, str(i + 1))
        elif ind in ("Checkboxes", "check"):
            box, bx = 29.0, r_left + 12.6
            for i in range(n):
                mid_y = (gap_bounds[i] + gap_bounds[i + 1]) / 2.0
                pdf.rect(bx, HEIGHT - mid_y - box / 2.0, box, box, stroke=1, fill=0)

        if si < n_sec - 1:
            y_cursor = ys[-1] + fixed_inter_gap



def generate_planner_gui(year, user_selected_optional, doc_title="Smart Notebook", status_callback=None,
                         show_cover_title=True, show_cover_date=True, cover_bg_color=None, cover_text_color=None, output_path=None,
                         cover_title=None, custom_cover_path=None, cover_layout="Full Banners", cover_year_side="Left",
                         remove_cover=False,
                         week_start=None, language=None, time_format=None, handedness=None,
                         daily_layout="Tasks & Schedule",
                         daily_page_layouts=None, daily_page_free_notes_style=None,
                         daily_page_free_notes_indent=None, daily_page_show_notes_title=None,
                         daily_page_show_energy=None, daily_page_show_weather=None,
                         daily_page_first_label=None, daily_page_second_label=None,
                         daily_page_split_box_on_top=None,
                         daily_page_reflection_prompts=None, daily_page_reflection_ellipsis=None,
                         daily_page_reflection_question=None, daily_page_reflection_icons=None,
                         daily_focus="Top 3", daily_indent="Checkboxes", daily_sched_start=6,
                         daily_time_fmt="24 Hour", daily_time_diff="60 mins", daily_show_reminders=True,
                         daily_show_diet_plan=False, daily_show_time_block_grid=True, daily_show_morning_routine=False,
                         daily_show_evening_routine=False, daily_swap_routines=False, daily_show_priorities=True,
                         daily_show_notes_title=True, daily_notes_style="Lines",
                         daily_free_notes_style="Lines",
                         daily_page2_layout="Free Notes", daily_page2_notes_style="Lines",
                         daily_page2_indent="None", daily_page2_first_label="TIME",
                         daily_page2_second_label="NOTES", daily_page2_show_notes_title=False,
                         daily_page3_layout="Free Notes", daily_page3_notes_style="Lines",
                         daily_page3_indent="None", daily_page3_first_label="TIME",
                         daily_page3_second_label="NOTES", daily_page3_show_notes_title=False,
                         daily_notes_page_style=None, daily_notes_page_indent=None,
                         daily_tasks_page_indent=None,
                         daily_review_prompts=None, daily_review_ellipsis=True, daily_review_question=False,
                         daily_review_habits_label=None, daily_review_habits_cols=None,
                         daily_monthly_review_prompts=None, daily_monthly_review_ellipsis=True, daily_monthly_review_question=False,
                         daily_monthly_habits_label=None, daily_monthly_habits_cols=None,
                         daily_quarterly_review_prompts=None, daily_quarterly_review_ellipsis=True, daily_quarterly_review_question=False,
                         daily_reflection_prompts=None, daily_reflection_ellipsis=True, daily_reflection_question=False,
                         daily_reflection_icons=False,
                         daily_free_notes_indent="None", daily_split_box_on_top=True,
                         daily_schedule_start="6", daily_schedule_time_fmt=None, daily_schedule_time_diff="60 mins",
                         daily_plan_targets_indent=None, daily_plan_tasks_indent=None,
                         daily_annual_notes_lines=False, daily_annual_indent="Numbered", daily_adhd_start="6",
                         daily_adhd_time_fmt=None, daily_adhd_time_diff="60 mins",
                         daily_adhd_show_small_wins=True, daily_adhd_show_rewards=True,
                         daily_adhd_small_wins_indent="None", daily_adhd_rewards_indent="None",
                         daily_adhd_extend_brain_dump=False,
                         daily_list_weekend_colors=None,
                         daily_weekend_box_color=None, daily_weekend_date_color=None,
                         daily_cal_shade=None, daily_cal_shade_color=None, daily_cal_date_color=None,
                         monthly_index_weekend_day_color=None, monthly_index_weekend_white_bg=None,
                         section_page_configs=None):

    global PLANNER_WEEK_START, PLANNER_LANGUAGE, PLANNER_TIME_FORMAT, PLANNER_HANDEDNESS
    global PLANNER_DAILY_WEEKEND_BOX_COLOR, PLANNER_DAILY_WEEKEND_DATE_COLOR
    global PLANNER_WEEKEND_SHADE_COLOR, PLANNER_WEEKEND_DATE_COLOR, PLANNER_SHADE_WEEKENDS
    # Sync planner settings from the UI so generation matches the live preview
    if week_start is not None:
        PLANNER_WEEK_START = week_start
    if language is not None:
        PLANNER_LANGUAGE = language
    if time_format is not None:
        PLANNER_TIME_FORMAT = time_format
    if handedness is not None:
        PLANNER_HANDEDNESS = handedness

    if daily_weekend_box_color:
        PLANNER_DAILY_WEEKEND_BOX_COLOR = daily_weekend_box_color
    if daily_weekend_date_color:
        PLANNER_DAILY_WEEKEND_DATE_COLOR = daily_weekend_date_color

    ensure_planner_fonts()
    global _EMIT_SECTION_LINKS
    _EMIT_SECTION_LINKS = True
    if status_callback: status_callback("Setting up your notebook…")
    build_dynamic_configs(user_selected_optional)

    start_date = planner_range_start(year)
    end_date = planner_range_end(year)
    delta = datetime.timedelta(days=1)

    if output_path:
        output_filename = output_path
    else:
        output_filename = f"{doc_title}.pdf"

    _fd, temp_pdf_path = tempfile.mkstemp(prefix="gdverse_draft_", suffix=".pdf")
    os.close(_fd)
    pdf = canvas.Canvas(temp_pdf_path, pagesize=(WIDTH, HEIGHT))
    _FORM_CACHE.clear()

    # === PAGE 1: COVER PAGE ===
    draw_cover_page(pdf, year, custom_cover_path, cover_title=(cover_title or doc_title),
                    show_title=show_cover_title, show_date=show_cover_date,
                    cover_bg_color=cover_bg_color, cover_text_color=cover_text_color,
                    cover_layout=cover_layout, cover_year_side=cover_year_side,
                    remove_cover=remove_cover)
    # Cover → Entries Index page 1
    try:
        _idx = SECTION_ID_TO_PAGE.get("entries_index") or (
            list(MANDATORY_SECTION_PAGES)[0] if MANDATORY_SECTION_PAGES else 1
        )
        pdf.linkAbsolute("", f"S_{int(_idx):02d}_P1", (0, 0, WIDTH, HEIGHT), thickness=0)
    except Exception:
        pass
    pdf.showPage()

    # Yearly calendar page removed in Smart Notebook


    # ------------------------------------------------------------------
    # Smart Notebook: selected sections × 5 independent sub-pages each.
    # Reflection / calendar / weekly-monthly planner stacks are not emitted.
    # ------------------------------------------------------------------
    # Always include mandatory Entries Index; plus user-selected optionals
    sections_to_emit = sorted(set(
        [p for p in included_pages if p in SECTION_PAGE_IDS] + list(MANDATORY_SECTION_PAGES)
    ))
    if not any(p in OPTIONAL_SECTION_PAGES for p in sections_to_emit):
        # Safety: require at least one non-index section — fall back to Notes
        notes_pg = SECTION_ID_TO_PAGE.get("notes")
        if notes_pg:
            sections_to_emit = sorted(set(sections_to_emit) | {notes_pg})
    daily_to_emit = []
    monthly_to_emit = []
    weekly_to_emit = []
    quarterly_to_emit = []
    once_to_emit = []

    def _emit_one_page(current_date, page_num, bookmark_name=None, section_page=None, section_name=None, entry_no=None):
        """Draw one notebook page. page_num = sub-page 1–5 for layout geometry."""
        global PLANNER_SHADE_WEEKENDS, PLANNER_WEEKEND_SHADE_COLOR, PLANNER_WEEKEND_DATE_COLOR
        if bookmark_name:
            pdf.bookmarkPage(bookmark_name)
        else:
            mmdd = current_date.strftime('%m%d')
            pdf.bookmarkPage(f"D_{mmdd}_P{page_num}")
        draw_sidebar_tabs(
            pdf, current_date, page_num, target_year=year,
            active_pages=sections_to_emit,
            active_section_page=section_page if section_page is not None else page_num,
        )
        begin_content_shift(pdf)
        _sec_pg = section_page if section_page is not None else page_num
        draw_top_right_icons(pdf, current_date, _sec_pg)
        draw_header_dates(
            pdf, current_date, page_num, target_year=year,
            section_name=section_name,
            entry_no=entry_no if entry_no is not None else page_num,
            active_section_page=section_page,
        )
        # Entries Index uses fixed 30-row ENTRY|DATE|SUBJECT table (5 pages)
        _is_index = (
            (section_page in MANDATORY_SECTION_PAGES)
            or (SECTION_PAGE_IDS.get(section_page or 0, {}).get("id") == "entries_index")
        )
        if _is_index:
            _idx_sub = int(page_num) if page_num in (1, 2, 3, 4, 5) else 1
            draw_daily_notes_index_elements(
                pdf, current_date, 21, force=True,
                entry_page=_idx_sub,
            )
            draw_navigation_buttons(
                pdf, active_button=_idx_sub, centered=True,
            )
            draw_page_chrome(pdf, 1, current_date=current_date, target_year=year)
            build_notebook_hyperlink_layers(
                pdf, sections_to_emit,
                active_section_page=section_page if section_page is not None else page_num,
                index_mode=True,
            )
            add_notebook_nav_links(
                pdf, entry_no=1, section_page=section_page,
                centered=True, index_mode=True,
            )
            end_content_shift(pdf)
            pdf.showPage()
            return
        _adhd_daily = bool(PLANNER_ADHD_AS_DAILY and page_num == 1)
        _section_id = SECTION_PAGE_IDS.get(section_page or 0, {}).get("id", "")
        _section_cfg = (
            (section_page_configs or {}).get(int(section_page), {}).get(int(page_num), {})
            if section_page is not None else {}
        )
        _layout = _section_cfg.get("layout") or daily_layout or "Tasks & Schedule"
        if not _section_cfg and daily_page_layouts and page_num in (daily_page_layouts or {}):
            _layout = daily_page_layouts.get(page_num, _layout)
        _section_notes_style = _section_cfg.get(
            "free_notes_style",
            (daily_page_free_notes_style or {}).get(page_num, daily_free_notes_style),
        )
        _section_notes_indent = _section_cfg.get(
            "free_notes_indent",
            (daily_page_free_notes_indent or {}).get(page_num, daily_free_notes_indent),
        )

        _show_prio = daily_show_priorities if _layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes") else False
        _show_rem = daily_show_reminders if _layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes") else False
        _show_sched = _layout in ("Tasks & Schedule", "Full Schedule", "Schedule & Notes")
        _show_diet = daily_show_diet_plan if _layout in ("Tasks & Schedule", "Full Tasks", "Tasks & Notes") else False
        _show_notes_title = bool(_section_cfg.get(
            "show_notes_title",
            daily_show_notes_title if _layout in ("Free Notes", "Tasks & Notes", "Schedule & Notes") else True,
        ))

        if not _adhd_daily:
            draw_daily_headers(
                pdf, page_num,
                focus=daily_focus,
                sched_start=daily_sched_start,
                time_fmt=daily_time_fmt,
                time_diff=daily_time_diff,
                show_reminders=_show_rem,
                show_priorities=_show_prio,
                layout=_layout,
                show_notes_title=_show_notes_title,
                show_diet_plan=_show_diet,
            )
            _geometry_kwargs = {
                "focus": daily_focus,
                "indent": daily_indent,
                "time_diff": daily_time_diff,
                "show_reminders": _show_rem,
                "show_diet_plan": _show_diet,
                "show_time_block_grid": daily_show_time_block_grid if _show_sched else False,
                "show_morning_routine": daily_show_morning_routine if _show_sched else False,
                "show_evening_routine": daily_show_evening_routine if _show_sched else False,
                "swap_routines": daily_swap_routines if _show_sched else False,
                "show_priorities": _show_prio,
                "layout": _layout,
                "sched_start": daily_sched_start,
                "time_fmt": daily_time_fmt,
                "show_notes_title": _show_notes_title,
                "show_energy": (daily_page_show_energy or {}).get(page_num, page_num == 1),
                "show_weather": (daily_page_show_weather or {}).get(page_num, page_num == 1),
                "notes_style": daily_notes_style,
                "free_notes_style": _section_notes_style,
                "page2_layout": daily_page2_layout,
                "page2_notes_style": daily_page2_notes_style,
                "page2_indent": daily_page2_indent,
                "page2_first_label": (daily_page_first_label or {}).get(page_num, daily_page2_first_label),
                "page2_second_label": (daily_page_second_label or {}).get(page_num, daily_page2_second_label),
                "page2_show_notes_title": daily_page2_show_notes_title,
                "page2_show_energy": (daily_page_show_energy or {}).get(2, False),
                "page2_show_weather": (daily_page_show_weather or {}).get(2, False),
                "page3_layout": daily_page3_layout,
                "page3_notes_style": daily_page3_notes_style,
                "page3_indent": daily_page3_indent,
                "page3_first_label": daily_page3_first_label,
                "page3_second_label": daily_page3_second_label,
                "page3_show_notes_title": daily_page3_show_notes_title,
                "page3_show_energy": (daily_page_show_energy or {}).get(3, False),
                "page3_show_weather": (daily_page_show_weather or {}).get(3, False),
                "daily_review_prompts": (daily_page_reflection_prompts or {}).get(page_num, daily_reflection_prompts),
                "daily_review_ellipsis": (daily_page_reflection_ellipsis or {}).get(page_num, daily_reflection_ellipsis),
                "daily_review_question": (daily_page_reflection_question or {}).get(page_num, daily_reflection_question),
                "daily_review_icons": (daily_page_reflection_icons or {}).get(page_num, daily_reflection_icons),
                "free_notes_indent": _section_notes_indent,
                "split_box_on_top": ((_section_cfg.get("split_box_pos", "Top") == "Top")
                    if _section_cfg else (daily_page_split_box_on_top or {}).get(page_num, daily_split_box_on_top)),
                "split_top_style": _section_cfg.get("split_top_style", "Lines"),
                "split_top_indent": _section_cfg.get("split_top_indent", "None"),
                "split_bot_style": _section_cfg.get("split_bot_style", "Lines"),
                "split_bot_indent": _section_cfg.get("split_bot_indent", "None"),
                "split_p1_style": _section_cfg.get("split_p1_style", "Box"),
                "split_p1_indent": _section_cfg.get("split_p1_indent", "None"),
                "split_p2_style": _section_cfg.get("split_p2_style", "Box"),
                "split_p2_indent": _section_cfg.get("split_p2_indent", "None"),
                "split_p3_style": _section_cfg.get("split_p3_style", "Box"),
                "split_p3_indent": _section_cfg.get("split_p3_indent", "None"),
                "learning_left_style": _section_cfg.get("learning_left_style", "Dots"),
                "tracking_activity_label": _section_cfg.get("tracking_activity_label", "ACTIVITY"),
                "tracking_weekend_day_color": _section_cfg.get("tracking_weekend_day_color", "#333333"),
                "tracking_show_month": _section_cfg.get("tracking_show_month", True),
                "section_id": _section_id,
                # Only the Tracking layout prints the entry number inside the geometry.
                "entry_no": int(entry_no or 1) if _layout == "Tracking" else 1,
                "dual_split": _section_id in ("todo", "diagrams", "ideas"),
                "triple_split": _section_id == "brainstorm",
                "learning_split": _section_id == "learning",
                "project_mt_col": _section_cfg.get("project_mt_col", "#BBBBBB"),
            }

            def _draw_section_geometry(target_pdf):
                draw_daily_page_geometry(target_pdf, page_num, **_geometry_kwargs)

            if _layout == "Tracking":
                # Tracking prints the current entry number, so its content is dynamic.
                _draw_section_geometry(pdf)
            else:
                # The same section/sub-page layout repeats for every notebook entry.
                # Store its vector artwork once as a PDF Form XObject and reference it
                # on subsequent pages; this sharply reduces the multi-thousand-page PDF.
                import hashlib
                _geometry_signature = repr((page_num, _geometry_kwargs)).encode("utf-8")
                _geometry_key = "nbgeom_" + hashlib.sha1(_geometry_signature).hexdigest()[:20]
                _stamp_form(pdf, _geometry_key, _draw_section_geometry)
        # Smart Notebook pages are rendered exclusively from the selected section's
        # five-page configuration above. Do not layer legacy daily/monthly planner
        # templates (Free Notes, THIS MONTH, finance, reviews, etc.) over them.
        if page_num in [1, 2, 3, 4, 5] and not (PLANNER_ADHD_AS_DAILY and page_num == 1):
            draw_navigation_buttons(pdf, active_button=page_num)

        # ADHD-as-daily page 1 uses ADHD chrome (same as page 23)
        _chrome_page = 23 if (PLANNER_ADHD_AS_DAILY and page_num == 1) else page_num
        draw_page_chrome(pdf, _chrome_page, current_date=current_date, target_year=year)
        _en = int(entry_no) if entry_no is not None else 1
        _sp = int(section_page) if section_page is not None else int(page_num)
        build_notebook_hyperlink_layers(
            pdf, sections_to_emit,
            active_section_page=_sp,
            entry_no=_en,
            index_mode=False,
        )
        add_notebook_nav_links(
            pdf, entry_no=_en, section_page=_sp,
            centered=False, index_mode=False,
        )
        end_content_shift(pdf)
        pdf.showPage()

    if status_callback:
        status_callback(f"Building notebook pages…")

    # ---- Smart Notebook page structure ----
    # Cover (already drawn)
    # Entries Index: 5 pages × 30 rows = 150 entries
    # For each entry 1..150:
    #   For each selected optional section:
    #     5 independent sub-pages
    # Total ≈ 1 + 5 + 150 × N_sections × 5
    optional_sections = [
        p for p in sections_to_emit
        if SECTION_PAGE_IDS.get(p, {}).get("id") != "entries_index"
    ]
    index_sections = [
        p for p in sections_to_emit
        if SECTION_PAGE_IDS.get(p, {}).get("id") == "entries_index"
    ]
    if not index_sections:
        index_sections = list(MANDATORY_SECTION_PAGES)

    # --- Index pages ---
    for idx_pg in index_sections:
        sec = SECTION_PAGE_IDS.get(idx_pg, {})
        sec_name = sec.get("name", "Entries Index")
        if status_callback:
            status_callback("Building Entries Index…")
        for sub in range(1, NOTEBOOK_PAGES_PER_SECTION + 1):
            bookmark = f"S_{int(idx_pg):02d}_P{sub}"
            _emit_one_page(
                start_date, sub, bookmark_name=bookmark,
                section_page=idx_pg, section_name=sec_name, entry_no=sub,
            )

    # --- Entry × Section × Page body ---
    n_opt = max(1, len(optional_sections))
    total_body = NOTEBOOK_ENTRY_COUNT * n_opt * NOTEBOOK_PAGES_PER_SECTION
    built = 0
    for entry in range(1, NOTEBOOK_ENTRY_COUNT + 1):
        if status_callback and (entry == 1 or entry % 10 == 0 or entry == NOTEBOOK_ENTRY_COUNT):
            status_callback(
                f"Building entry {entry}/{NOTEBOOK_ENTRY_COUNT}…"
            )
        for sec_page in optional_sections:
            sec = SECTION_PAGE_IDS.get(sec_page, {})
            sec_name = sec.get("name", f"Section {sec_page}")
            for sub in range(1, NOTEBOOK_PAGES_PER_SECTION + 1):
                bookmark = f"E{entry:03d}_S{int(sec_page):02d}_P{sub}"
                _emit_one_page(
                    start_date, sub, bookmark_name=bookmark,
                    section_page=sec_page, section_name=sec_name, entry_no=entry,
                )
                built += 1
        if entry % 25 == 0:
            gc.collect()

    # Announce before the heavy write so the bar does not sit near 88–91% with no feedback.
    if status_callback:
        status_callback("Writing PDF…")
        time.sleep(0.02)  # let the UI thread paint the new stage

    pdf.save()

    # Recompress PDF. Prefer a true child process when running from source so
    # aggressive garbage/deflate does not freeze the GUI under the GIL.
    # In a PyInstaller --onefile/--noconsole build, `sys.executable -c …` does
    # NOT run the -c script — the bootloader re-launches this GUI app instead
    # (second window, progress stuck at ~97%). Compress in-process when frozen.
    if status_callback:
        status_callback("Compressing PDF…")
        time.sleep(0.02)

    compressed_ok = False
    compressed_path = temp_pdf_path + ".compressed.pdf"

    def _compress_with_pymupdf(src, dst):
        doc = pymupdf.open(src)
        try:
            # First pass: preserve normal print clarity while removing excess
            # resolution from oversized embedded PNG/JPEG assets.
            if hasattr(doc, "rewrite_images"):
                doc.rewrite_images(
                    dpi_threshold=220,
                    dpi_target=160,
                    quality=85,
                    lossy=True,
                    lossless=True,
                    bitonal=False,
                    color=True,
                    gray=True,
                )
            doc.save(
                dst,
                garbage=4,
                deflate=True,
                deflate_images=True,
                deflate_fonts=True,
                clean=True,
                use_objstms=1,
            )
        finally:
            doc.close()

        # If the first pass is still over 4 MB, try a more compact image pass.
        # Vector lines, text and page geometry remain vector-based.
        target_bytes = 4 * 1024 * 1024
        if os.path.isfile(dst) and os.path.getsize(dst) > target_bytes:
            compact_path = dst + ".compact.pdf"
            compact = pymupdf.open(dst)
            try:
                if hasattr(compact, "rewrite_images"):
                    compact.rewrite_images(
                        dpi_threshold=160,
                        dpi_target=120,
                        quality=78,
                        lossy=True,
                        lossless=True,
                        bitonal=False,
                        color=True,
                        gray=True,
                    )
                compact.save(
                    compact_path,
                    garbage=4,
                    deflate=True,
                    deflate_images=True,
                    deflate_fonts=True,
                    clean=True,
                    use_objstms=1,
                )
            finally:
                compact.close()
            if os.path.isfile(compact_path) and os.path.getsize(compact_path) < os.path.getsize(dst):
                os.replace(compact_path, dst)
            elif os.path.exists(compact_path):
                os.remove(compact_path)

    try:
        is_frozen = bool(getattr(sys, "frozen", False))
        if is_frozen:
            # Same process as the generation worker thread — avoids launching
            # a second GUI instance under the PyInstaller bootloader.
            _compress_with_pymupdf(temp_pdf_path, compressed_path)
            compressed_ok = (
                os.path.exists(compressed_path) and os.path.getsize(compressed_path) > 0
            )
        else:
            import subprocess
            compress_code = (
                "import sys, os\nimport fitz as pymupdf\n"
                "src, dst = sys.argv[1], sys.argv[2]\n"
                "doc = pymupdf.open(src)\n"
                "if hasattr(doc, 'rewrite_images'): doc.rewrite_images(dpi_threshold=220, dpi_target=160, quality=85, "
                "lossy=True, lossless=True, bitonal=False, color=True, gray=True)\n"
                "doc.save(dst, garbage=4, deflate=True, deflate_images=True, "
                "deflate_fonts=True, clean=True, use_objstms=1)\n"
                "doc.close()\n"
                "if os.path.getsize(dst) > 4*1024*1024:\n"
                "    c=pymupdf.open(dst); t=dst+'.compact.pdf'\n"
                "    if hasattr(c, 'rewrite_images'): c.rewrite_images(dpi_threshold=160, dpi_target=120, quality=78, "
                "lossy=True, lossless=True, bitonal=False, color=True, gray=True)\n"
                "    c.save(t, garbage=4, deflate=True, deflate_images=True, "
                "deflate_fonts=True, clean=True, use_objstms=1); c.close()\n"
                "    if os.path.exists(t) and os.path.getsize(t)<os.path.getsize(dst): os.replace(t,dst)\n"
                "    elif os.path.exists(t): os.remove(t)\n"
            )
            proc = subprocess.run(
                [sys.executable, "-c", compress_code, temp_pdf_path, compressed_path],
                capture_output=True,
                timeout=900,
            )
            compressed_ok = (
                proc.returncode == 0
                and os.path.exists(compressed_path)
                and os.path.getsize(compressed_path) > 0
            )
    except Exception:
        compressed_ok = False

    if compressed_ok:
        try:
            os.replace(compressed_path, output_filename)
        except OSError:
            import shutil
            shutil.copy2(compressed_path, output_filename)
        try:
            if os.path.exists(compressed_path):
                os.remove(compressed_path)
        except OSError:
            pass
    else:
        try:
            if os.path.exists(compressed_path):
                os.remove(compressed_path)
        except OSError:
            pass
        # Fallback: deliver the uncompressed ReportLab output rather than failing.
        if os.path.abspath(temp_pdf_path) != os.path.abspath(output_filename):
            try:
                os.replace(temp_pdf_path, output_filename)
            except OSError:
                import shutil
                shutil.copy2(temp_pdf_path, output_filename)

    if os.path.exists(temp_pdf_path):
        try:
            os.remove(temp_pdf_path)
        except OSError:
            pass
    for cached_icon in list(ICON_CACHE.values()):
        try:
            if os.path.exists(cached_icon["reader"]):
                os.remove(cached_icon["reader"])
        except Exception:
            pass
    ICON_CACHE.clear()

    if status_callback: status_callback("Done.")

if __name__ == "__main__":
    import multiprocessing
    multiprocessing.freeze_support()
    app = PlannerApp()
    app.mainloop()