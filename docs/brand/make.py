#!/usr/bin/env python3
"""Build every file in docs/brand/ from one set of shapes and colours.

Run from anywhere:  python3 docs/brand/make.py

Needs: fontTools (pip install fonttools), rsvg-convert (brew install librsvg), and Fira Sans
installed (free, SIL Open Font Licence: https://github.com/mozilla/Fira). Text is turned into
paths here, so the SVGs it writes look the same on machines without Fira.
"""

import subprocess
from pathlib import Path

from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from fontTools.ttLib import TTFont

OUT = Path(__file__).resolve().parent
FONTS = Path.home() / "Library/Fonts"

# Colours (README.md, "Colours"): the mark is one colour, ink, in the way Rust's logo is one
# colour. `a` and `b` are the accents the poster and diagrams still use.
LIGHT = {"ink": "#1f2328", "a": "#2563eb", "b": "#e8590c", "muted": "#57606a"}
DARK = {"ink": "#e6edf3", "a": "#60a5fa", "b": "#fb923c", "muted": "#8d96a0", "bg": "#0d1117"}

# ---------------------------------------------------------------------------------------------
# The mark (Chosen by Spencer, 2026-11-30): W2 inside a square plate with crop marks, "Schematic"
# without its dot grid. W2 is drawn on a 240 grid with one stroke weight, flat-cut tops and sharp
# joins. Its two bottom points are interaction-net nodes, principal ports pointing down, and the
# bracket under them is the wire between those ports: an active pair. The first mark (2026-11-29:
# round strokes, stuck-on triangles, a curved pair wire, three weights) looked amateur.

W2_STROKE = [(14, 6), (72, 192), (120, 84), (168, 192), (226, 6)]
W2_NODES = "M50 124 L94 124 L72 192 Z M146 124 L190 124 L168 192 Z"
W2_PAIR = "M72 190 V218 H168 V190"
W2_CENTRE = (120, 128)


def w2(uid):
    """W2 on its 240 grid. `uid` keeps the clip id unique within one file."""
    d = "M" + " L".join(f"{x} {y}" for x, y in W2_STROKE)
    return (
        f'<clipPath id="cut-{uid}"><rect x="-200" y="36" width="640" height="1000"/></clipPath>'
        f'<g clip-path="url(#cut-{uid})"><path class="wire" d="{d}" fill="none" stroke-width="24" '
        f'stroke-linejoin="miter" stroke-miterlimit="10"/></g>'
        f'<path class="fill" d="{W2_NODES}"/>'
        f'<path class="wire" d="{W2_PAIR}" fill="none" stroke-width="14" stroke-linejoin="miter"/>'
    )


def mark(uid="m"):
    """The full mark on a 320 grid: the plate, crop marks at its corners, and W2 inside."""
    k = 0.78
    crops = "".join(
        f'<path class="wire" d="M{x + 14 * dx} {y} H{x} V{y + 14 * dy}" fill="none" stroke-width="5"/>'
        for x, y, dx, dy in [(14, 14, 1, 1), (306, 14, -1, 1), (14, 306, 1, -1), (306, 306, -1, -1)]
    )
    return (
        '<rect class="wire" x="34" y="34" width="252" height="252" rx="6" fill="none" stroke-width="8"/>'
        + crops
        + f'<g transform="translate({160 - W2_CENTRE[0] * k} {160 - W2_CENTRE[1] * k}) scale({k})">{w2(uid)}</g>'
    )


def mark_small(uid="s"):
    """The mark for 32 px and below, on a 32 grid: the plate and W2, without the crop marks, which
    vanish at this size."""
    k = 0.085
    return (
        '<rect class="wire" x="2" y="2" width="28" height="28" rx="1.5" fill="none" stroke-width="2.4"/>'
        + f'<g transform="translate({16 - W2_CENTRE[0] * k} {16.5 - W2_CENTRE[1] * k}) scale({k})">{w2(uid)}</g>'
    )


def style(light, dark=None):
    """CSS for the classes above. With `dark`, the file switches by itself in dark mode."""

    def rules(c):
        return (
            f".wire {{ stroke: {c['ink']}; }} .fill {{ fill: {c['ink']}; }} .text {{ fill: {c['ink']}; }}"
        )

    css = rules(light)
    if dark:
        css += f" @media (prefers-color-scheme: dark) {{ {rules(dark)} }}"
    return f"<style>{css}</style>"


def mono(colour):
    return {"ink": colour, "a": colour, "b": colour}


# ---------------------------------------------------------------------------------------------
# Text as paths, in Fira Sans.

# Fira's kerning lives in GPOS, which is awkward to read without a shaper; these few pairs are
# set by eye, in font units.
KERN = {("W", "e"): -30}


def text(s, weight, size, x, y, cls="text", fill=None, tracking=0, family="FiraSans"):
    """Return (svg path element, width) for `s` set at baseline (x, y), in `family`-`weight`.ttf."""
    font = TTFont(FONTS / f"{family}-{weight}.ttf")
    glyphs, cmap = font.getGlyphSet(), font.getBestCmap()
    scale = size / font["head"].unitsPerEm
    parts, pen_x, prev = [], 0.0, None
    for ch in s:
        if prev:
            pen_x += KERN.get((prev, ch), 0) * scale
        name = cmap[ord(ch)]
        pen = SVGPathPen(glyphs)
        glyphs[name].draw(TransformPen(pen, (scale, 0, 0, -scale, x + pen_x, y)))
        parts.append(pen.getCommands())
        pen_x += glyphs[name].width * scale + tracking
        prev = ch
    paint = f'fill="{fill}"' if fill else f'class="{cls}"'
    return f'<path {paint} d="{" ".join(parts)}"/>', pen_x


# ---------------------------------------------------------------------------------------------


DESC = (
    "The Weft logo: a geometric W in a square plate with crop marks. The W's two bottom points "
    "are interaction-net nodes, and a bracket beneath joins their principal ports."
)


def svg(view, body, title, extra=""):
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{view}" role="img" {extra}>\n'
        f"<title>{title}</title>\n<desc>{DESC}</desc>\n{body}\n</svg>\n"
    )


def write(name, content):
    (OUT / name).write_text(content)
    print("wrote", name)


def png(src, dest, width=None, background=None):
    cmd = ["rsvg-convert", str(OUT / src), "-o", str(OUT / dest)]
    if width:
        cmd[1:1] = ["-w", str(width)]
    if background:
        cmd[1:1] = ["-b", background]
    subprocess.run(cmd, check=True)
    print("wrote", dest)


# ---------------------------------------------------------------------------------------------
# The poster (voice.md, "Visual direction"): gritty, griddy, and it teaches. Iron-dark ground with
# film grain, type on a grid, and one documentary plate: how Weft's quantities become nets. A neon
# version (2026-11-29) was too flashy, and a weaving version (2026-11-30) put cloth ahead of the
# nets; both were replaced. Code is set in JuliaMono (free, SIL Open Font Licence).

IRON = {
    "ground": "#14100d", "grid": "#211a16", "glow": "#c2541b",
    "rust": "#d4622a", "steel": "#7f9bb5", "paper": "#efe6dc", "muted": "#a8998b",
}


def text_left(s, weight, size, x, y, fill, tracking=0, family="FiraSans"):
    return text(s, weight, size, x, y, fill=fill, tracking=tracking, family=family)[0]


def quantity_panel(i, x0, top):
    """One panel of the plate: a heading, a line of code, the net it compiles to, a caption."""
    c = IRON
    cx = x0 + 110  # the drawing's centre line
    v, end = top + 135, top + 290  # where the value sits; where its uses sit
    line = f'stroke="{c["paper"]}" stroke-width="3" fill="none" stroke-linecap="round"'
    dot = lambda x, y: f'<circle cx="{x}" cy="{y}" r="7" fill="{c["paper"]}"/>'
    value = dot(cx, v) + text_left("x", "Regular", 20, cx + 16, v + 7, c["muted"], family="JuliaMono")
    heading, code, caption, drawing = [
        ("USED ONCE", "x + 1", "a wire",
         value + f'<path d="M{cx} {v} C{cx + 40} {v + 60} {cx - 40} {end - 60} {cx} {end}" {line}/>' + dot(cx, end)),
        ("DROPPED", "let _ = x;", "an eraser frees it",
         value + f'<line x1="{cx}" y1="{v}" x2="{cx}" y2="{v + 92}" {line}/>'
         f'<circle cx="{cx}" cy="{v + 106}" r="14" fill="{c["rust"]}"/>'),
        ("SHARED", "x * x", "a copy node",
         value + f'<line x1="{cx}" y1="{v}" x2="{cx}" y2="{v + 60}" {line}/>'
         f'<path d="M{cx} {v + 60} L{cx + 32} {v + 112} H{cx - 32} Z" fill="{c["steel"]}" stroke="{c["steel"]}" '
         f'stroke-width="6" stroke-linejoin="round"/>'
         f'<path d="M{cx - 22} {v + 112} L{cx - 52} {end}" {line}/><path d="M{cx + 22} {v + 112} L{cx + 52} {end}" {line}/>'
         + dot(cx - 52, end) + dot(cx + 52, end)),
        ("ERASED", "Vec<T, n>", "nothing left to run",
         f'<rect x="{cx - 70}" y="{v - 10}" width="140" height="{end - v + 20}" rx="10" fill="none" '
         f'stroke="{c["muted"]}" stroke-width="2" stroke-dasharray="6 8"/>'
         + text_left("n", "Regular", 26, cx - 7, v + (end - v) / 2 + 8, c["muted"], family="JuliaMono")),
    ][i]
    return "".join([
        text_left(heading, "SemiBold", 22, x0, top + 40, c["paper"], tracking=4),
        text_left(code, "Regular", 20, x0, top + 78, c["muted"], family="JuliaMono"),
        drawing,
        text_left(caption, "Regular", 20, x0, end + 52, c["muted"]),
    ])


def poster():
    c = IRON
    W, H, M = 1200, 1600, 120  # size and margin
    pitch, top = 40, 900  # grid spacing; where the plate starts
    defs = f'''<defs>
<radialGradient id="dawn" cx="0.5" cy="1.05" r="0.75">
  <stop offset="0" stop-color="{c["glow"]}" stop-opacity="0.42"/>
  <stop offset="0.55" stop-color="{c["glow"]}" stop-opacity="0.08"/>
  <stop offset="1" stop-color="{c["glow"]}" stop-opacity="0"/>
</radialGradient>
<filter id="grain" x="0" y="0" width="100%" height="100%">
  <feTurbulence type="fractalNoise" baseFrequency="0.9" numOctaves="2" seed="7" result="noise"/>
  <feColorMatrix in="noise" type="saturate" values="0"/>
  <feComponentTransfer><feFuncA type="table" tableValues="0 0.22"/></feComponentTransfer>
</filter>
</defs>'''

    grid = "".join(f'<line x1="{x}" y1="0" x2="{x}" y2="{H}"/>' for x in range(pitch // 2, W, pitch))

    # The mark, in paper white.
    s = 0.4
    mark_svg = (f'<g transform="translate({M - 34 * s} {M - 34 * s}) scale({s})">'
                f'{style({"ink": c["paper"]})}{mark("poster")}</g>')

    # The documentary plate (the PBS part): Weft's quantities and the nets they compile to, in
    # four panels on the grid, between two rules, with a numbered caption.
    panels = "".join(quantity_panel(i, M + 240 * i, top) for i in range(4))
    rules = (f'<g stroke="{c["muted"]}" stroke-width="1.5">'
             f'<line x1="{M}" y1="{top}" x2="{W - M}" y2="{top}"/>'
             f'<line x1="{M}" y1="{top + 380}" x2="{W - M}" y2="{top + 380}"/></g>')
    plate = rules + panels + text_left(
        "Fig. 1  The type checker counts how each value is used, and the count picks its net.",
        "Italic", 21, M, top + 430, c["muted"])

    words = "".join([
        text_left("Parallel by", "Bold", 150, M - 8, 540, c["paper"], tracking=-3),
        text_left("construction.", "Bold", 150, M - 8, 700, c["paper"], tracking=-3),
        text_left("Write the plain program. Run it on every core.", "Regular", 38, M, 795, c["muted"]),
        text_left("WEFT", "SemiBold", 22, W - M - 78, 1500, c["rust"], tracking=6),
    ])

    body = (
        f'{defs}\n<rect width="{W}" height="{H}" fill="{c["ground"]}"/>\n'
        f'<rect width="{W}" height="{H}" fill="url(#dawn)"/>\n'
        f'<g stroke="{c["grid"]}" stroke-width="1.5">{grid}</g>\n'
        f'{plate}\n{mark_svg}\n{words}\n'
        f'<rect width="{W}" height="{H}" filter="url(#grain)"/>'
    )
    return svg(f"0 0 {W} {H}", body, "Parallel by construction.", f'width="{W}" height="{H}"')


def main():
    title = "Weft"

    # Marks.
    write("logo.svg", svg("0 0 320 320", style(LIGHT, DARK) + "\n" + mark(), title))
    write("logo-small.svg", svg("0 0 32 32", style(LIGHT, DARK) + "\n" + mark_small(), title))
    write("logo-black.svg", svg("0 0 320 320", style(mono("#000000")) + "\n" + mark(), title))
    write("logo-white.svg", svg("0 0 320 320", style(mono("#ffffff")) + "\n" + mark(), title))

    # Lockup: the mark, then the name, its capitals centred on the plate.
    word, width = text("Weft", "Bold", 180, 340, 222, tracking=-2)
    body = f'{style(LIGHT, DARK)}\n<g>{mark()}</g>\n{word}'
    write("lockup.svg", svg(f"0 0 {int(340 + width + 24)} 320", body, title))
    body = f'{style(mono("#000000"))}\n<g>{mark()}</g>\n{word}'
    write("lockup-black.svg", svg(f"0 0 {int(340 + width + 24)} 320", body, title))
    body = f'{style(mono("#ffffff"))}\n<g>{mark()}</g>\n{word}'
    write("lockup-white.svg", svg(f"0 0 {int(340 + width + 24)} 320", body, title))

    # Social card, 1280 x 640, always dark.
    d = DARK
    name, _ = text("Weft", "Bold", 148, 456, 330, fill=d["ink"], tracking=-3)
    line1, _ = text("Parallel by construction.", "Regular", 34, 460, 400, fill=d["muted"])
    line2, _ = text("A typed language that compiles to interaction nets", "Medium", 26, 460, 458, fill=d["muted"])
    body = (
        f'<rect width="1280" height="640" fill="{d["bg"]}"/>\n'
        f'{style(d)}\n<g transform="translate(80 160)">{mark()}</g>\n'
        f"{name}\n{line1}\n{line2}"
    )
    write("social-card.svg", svg("0 0 1280 640", body, title, 'width="1280" height="640"'))

    # The poster, 1200 x 1600 (3:4).
    write("poster.svg", poster())

    # PNGs, for places that don't take SVG. rsvg-convert renders the light scheme.
    png("logo.svg", "logo-512.png", 512)
    png("logo-small.svg", "favicon-16.png", 16)
    png("logo-small.svg", "favicon-32.png", 32)
    png("lockup.svg", "lockup.png", 1200)
    png("social-card.svg", "social-card.png")
    png("poster.svg", "poster.png")


if __name__ == "__main__":
    main()
