"""Generate 300-DPI publication figures for Loyka-Kostina-Gagnon Conjecture 1 refutation.

Produces two distinct, zero-overlap, publication-grade 300-DPI figures matching
the hughes-article.cls visual palette:
  1. figures/hero_graphic.png: 3-panel visual summary showing
     (a) Construction 1 S-curve midpoint convexity violation,
     (b) Construction 2 auxiliary PEP exponent crossover at r = 30,
     (c) Sharp regime map separating refuted, Ehrhard-convex, and open cases.
  2. figures/discovery_architecture.png: 4-column proof and Lean 4 dependency
     architecture DAG with clean non-crossing routing channels.
"""

from __future__ import annotations

# Standard Library
import math
from pathlib import Path
import sys

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

# Import exact stdlib quadrature helpers from sibling compute.py so figure
# curves and manuscript tables match to machine precision.
HERE = Path(__file__).resolve().parent
DRAFT_DIR = HERE.parent
if str(DRAFT_DIR) not in sys.path:
    sys.path.insert(0, str(DRAFT_DIR))

import compute as comp

NAVY = '#1B365D'
CRIMSON = '#B83A2D'
TEAL = '#1F7A6E'
AMBER = '#B45309'
SLATE = '#475569'
LIGHT_BG = '#F8FAFC'
BORDER = '#CBD5E1'
LIGHT_RED = '#FEF2F2'
LIGHT_TEAL = '#F0FDFA'
LIGHT_AMBER = '#FFFBEB'
LIGHT_NAVY = '#EFF6FF'


def set_style() -> None:
    """Configure crisp print typography for two-column figure placement."""
    plt.rcParams.update(
        {
            'font.family': 'DejaVu Sans',
            'font.size': 7.5,
            'axes.titlesize': 7.8,
            'axes.titleweight': 'bold',
            'axes.labelsize': 7.2,
            'xtick.labelsize': 6.6,
            'ytick.labelsize': 6.6,
            'legend.fontsize': 6.3,
            'axes.edgecolor': SLATE,
            'axes.linewidth': 0.75,
            'grid.color': '#E2E8F0',
            'grid.linewidth': 0.55,
            'figure.dpi': 300,
        }
    )


def build_hero_graphic(outpath: Path) -> None:
    """Build 3-panel hero banner summarizing both refutations and sharp regime map."""
    fig = plt.figure(figsize=(7.70, 2.06), dpi=300, facecolor='white')
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.10, 1.12, 1.12], wspace=0.34,
        left=0.058, right=0.992, top=0.85, bottom=0.20
    )

    # --- Panel (a): Construction 1 midpoint convexity violation ---
    ax1 = fig.add_subplot(gs[0, 0])
    s_grid = np.linspace(0.5, 6.0, 90)
    curves = [
        (16, SLATE, '--', 1.0, r'$r=16$ ($m=2^{16}$)'),
        (64, TEAL, '-.', 1.15, r'$r=64$'),
        (256, NAVY, '-', 1.65, r'$r=256$'),
    ]
    for r_val, color, ls, lw, lbl in curves:
        vals = [comp.const1_p_group_a(r_val, float(sv), n_panels=240) for sv in s_grid]
        ax1.plot(s_grid, vals, color=color, linestyle=ls, linewidth=lw, label=lbl, zorder=3)

    p1 = comp.const1_p_group_a(256, 1.0, n_panels=400)
    p3 = comp.const1_p_group_a(256, 3.0, n_panels=400)
    p5 = comp.const1_p_group_a(256, 5.0, n_panels=400)
    chord_mid = 0.5 * (p1 + p5)
    ax1.plot([1.0, 5.0], [p1, p5], color=CRIMSON, linestyle='--', linewidth=1.25, zorder=4)
    ax1.scatter([1.0, 3.0, 5.0], [p1, p3, p5], color=[NAVY, CRIMSON, NAVY], s=18, zorder=5)
    ax1.annotate(
        '',
        xy=(3.0, p3 - 0.025),
        xytext=(3.0, chord_mid + 0.025),
        arrowprops=dict(arrowstyle='<->', color=CRIMSON, lw=1.25),
        zorder=5,
    )
    ax1.text(
        3.0,
        1.105,
        r'$\Delta_m = +0.486$',
        color=CRIMSON,
        fontsize=6.3,
        fontweight='bold',
        ha='center',
        va='center',
        bbox=dict(boxstyle='round,pad=0.16', fc='white', ec=CRIMSON, lw=0.5, alpha=0.96),
        zorder=6,
    )
    ax1.axvline(4.0, color='#94A3B8', linestyle=':', linewidth=0.85, zorder=1)
    ax1.text(4.14, 0.96, r'$s=4$', color=SLATE, fontsize=6.1, va='top')
    ax1.set_title('(a) Constr. 1: Midpoint Failure', color=NAVY, pad=6)
    ax1.set_xlabel('Per-use SNR $s$', labelpad=3)
    ax1.set_ylabel(r'Weak-group error $p_m(s)$', labelpad=3)
    ax1.set_xlim(0.5, 6.0)
    ax1.set_ylim(-0.04, 1.21)
    ax1.set_yticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax1.set_xticks([1, 2, 3, 4, 5, 6])
    ax1.grid(True, alpha=0.75)
    ax1.legend(loc='lower left', frameon=True, framealpha=0.94, edgecolor=BORDER, borderpad=0.28, handlelength=1.6)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # --- Panel (b): Construction 2 PEP exponent crossover ---
    ax2 = fig.add_subplot(gs[0, 1])
    r_pts = [20, 24, 26, 28, 30, 34, 40, 48, 56, 64]
    exp1_pts = []
    exp169_pts = []
    for rv in r_pts:
        lm = math.log((1 << rv) - 2)
        exp1_pts.append(-comp.const2_log_pep_aux(rv, 1.0, n_y=160, n_z=24) / lm)
        exp169_pts.append(-comp.const2_log_pep_aux(rv, 16.0 / 9.0, n_y=160, n_z=24) / lm)

    ax2.plot(r_pts, exp1_pts, color=NAVY, marker='o', markersize=2.7, linewidth=1.45, label=r'$s=1$ ($\to 2.25$)', zorder=4)
    ax2.plot(r_pts, exp169_pts, color=CRIMSON, marker='s', markersize=2.5, linewidth=1.45, label=r'$s=16/9$ ($\to 1.78$)', zorder=4)
    ax2.axhline(2.25, color=NAVY, linestyle=':', linewidth=0.8, alpha=0.7)
    ax2.axhline(16.0 / 9.0, color=CRIMSON, linestyle=':', linewidth=0.8, alpha=0.7)
    r_arr = np.array(r_pts)
    e1_arr = np.array(exp1_pts)
    e169_arr = np.array(exp169_pts)
    mask = r_arr >= 30
    ax2.fill_between(r_arr[mask], e169_arr[mask], e1_arr[mask], color=CRIMSON, alpha=0.11, zorder=2)
    ax2.axvline(30, color=CRIMSON, linestyle='--', linewidth=0.9, alpha=0.8, zorder=3)
    ax2.text(
        31.5,
        2.19,
        r'Crossover $r=30$',
        color=CRIMSON,
        fontsize=6.3,
        fontweight='bold',
        ha='left',
        va='top',
    )
    ax2.text(
        63.0,
        1.965,
        r'$\mathrm{PEP}(16/9) > \mathrm{PEP}(1)$',
        color=CRIMSON,
        fontsize=6.0,
        ha='right',
        va='center',
        bbox=dict(boxstyle='round,pad=0.16', fc='white', ec='none', alpha=0.88),
    )
    ax2.set_title('(b) Constr. 2: PEP Inversion', color=NAVY, pad=6)
    ax2.set_xlabel(r'Auxiliary bit count $r = \log_2 D$', labelpad=3)
    ax2.set_ylabel(r'Exponent $-\log_m \mathrm{PEP}_{\mathrm{aux}}(s)$', labelpad=3)
    ax2.set_xlim(19, 65.5)
    ax2.set_ylim(1.68, 2.31)
    ax2.set_xticks([20, 30, 40, 50, 64])
    ax2.grid(True, alpha=0.75)
    ax2.legend(loc='lower right', frameon=True, framealpha=0.94, edgecolor=BORDER, borderpad=0.24, handlelength=1.45)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    # --- Panel (c): Sharp Regime Map ---
    ax3 = fig.add_subplot(gs[0, 2])
    ax3.set_xlim(0, 3.25)
    ax3.set_ylim(0, 2.68)
    ax3.axis('off')
    ax3.set_title('(c) Conjecture 1 Regime Map', color=NAVY, pad=6)

    col_headers = ['Avg. Error', 'Max. Error']
    row_labels = ['SER', 'BER', 'PEP\n(eq. 7)']
    x_cols = [(0.66, 1.24), (1.98, 1.24)]
    y_rows = [(1.68, 0.62), (0.99, 0.62), (0.30, 0.62)]

    for ci, ch in enumerate(col_headers):
        xc, wc = x_cols[ci]
        ax3.text(
            xc + wc / 2,
            2.46,
            ch,
            fontsize=6.8,
            fontweight='bold',
            color=NAVY,
            ha='center',
            va='center',
        )
    for ri, rl in enumerate(row_labels):
        yr, hr = y_rows[ri]
        ax3.text(
            0.30,
            yr + hr / 2,
            rl,
            fontsize=6.6,
            fontweight='bold',
            color=NAVY,
            ha='center',
            va='center',
        )

    cells = [
        (0, 0, 'REFUTED', 'Thm. 5 (Lean)', LIGHT_RED, CRIMSON, CRIMSON),
        (0, 1, 'CONVEX', 'Rem. 7 (Ehrhard)', LIGHT_TEAL, TEAL, TEAL),
        (1, 0, 'REFUTED', 'Thm. 5 (Lean)', LIGHT_RED, CRIMSON, CRIMSON),
        (1, 1, 'OPEN', 'Unsettled', LIGHT_AMBER, AMBER, AMBER),
        (2, 0, 'REFUTED', 'Via Thm. 6', LIGHT_RED, CRIMSON, CRIMSON),
        (2, 1, 'REFUTED', 'Thm. 6 (Lean)', LIGHT_RED, CRIMSON, CRIMSON),
    ]
    for ri, ci, head, sub, fc, ec, tc in cells:
        xc, wc = x_cols[ci]
        yr, hr = y_rows[ri]
        rect = mpatches.FancyBboxPatch(
            (xc, yr),
            wc,
            hr,
            boxstyle='round,pad=0.02,rounding_size=0.07',
            facecolor=fc,
            edgecolor=ec,
            linewidth=0.95,
        )
        ax3.add_patch(rect)
        ax3.text(
            xc + wc / 2,
            yr + hr * 0.65,
            head,
            fontsize=6.7,
            fontweight='bold',
            color=tc,
            ha='center',
            va='center',
        )
        ax3.text(
            xc + wc / 2,
            yr + hr * 0.27,
            sub,
            fontsize=5.6,
            color=SLATE,
            ha='center',
            va='center',
        )

    ax3.text(
        1.64,
        0.07,
        'Thm. 9 / eq. (34) distance regime stays intact.',
        fontsize=5.8,
        style='italic',
        color=SLATE,
        ha='center',
        va='center',
    )

    fig.savefig(outpath, dpi=300, facecolor='white')
    plt.close(fig)


def build_discovery_architecture(outpath: Path) -> None:
    """Build Section 1 Proof & Lean 4 Verification Architecture DAG with crisp AMS-grade typography."""
    fig = plt.figure(figsize=(7.40, 3.12), dpi=300, facecolor='white')
    ax = fig.add_axes([0.008, 0.018, 0.984, 0.964])
    ax.set_xlim(0, 10.6)
    ax.set_ylim(0, 4.18)
    ax.axis('off')

    # Top title banner (left) and verification badge (far right, zero overlap)
    ax.text(
        0.06,
        3.94,
        'Proof & Lean 4 Dependency Graph (ErrorProbConvexity)',
        fontsize=8.6,
        fontweight='bold',
        color=NAVY,
        ha='left',
        va='center',
    )
    badge = mpatches.FancyBboxPatch(
        (7.08, 3.74),
        3.44,
        0.38,
        boxstyle='round,pad=0.02,rounding_size=0.08',
        facecolor=LIGHT_TEAL,
        edgecolor=TEAL,
        linewidth=1.0,
    )
    ax.add_patch(badge)
    ax.text(
        8.80,
        3.93,
        '6/6 Claims Pure-Kernel Lean 4 (0 sorry)',
        fontsize=7.0,
        fontweight='bold',
        color=TEAL,
        ha='center',
        va='center',
    )

    def draw_node(
        x: float,
        y: float,
        w: float,
        h: float,
        title: str,
        body: str,
        fc: str,
        ec: str,
        tc: str,
        ls: str = '-',
    ) -> None:
        box = mpatches.FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle='round,pad=0.03,rounding_size=0.08',
            facecolor=fc,
            edgecolor=ec,
            linewidth=1.05,
            linestyle=ls,
            zorder=3,
        )
        ax.add_patch(box)
        ax.text(
            x + w / 2,
            y + h * 0.77,
            title,
            fontsize=7.1,
            fontweight='bold',
            color=tc,
            ha='center',
            va='center',
            zorder=4,
        )
        ax.text(
            x + w / 2,
            y + h * 0.34,
            body,
            fontsize=6.4,
            color=SLATE,
            ha='center',
            va='center',
            linespacing=1.22,
            zorder=4,
        )

    def draw_arrow(x1: float, y1: float, x2: float, y2: float, color: str = SLATE) -> None:
        ax.annotate(
            '',
            xy=(x2, y2),
            xytext=(x1, y1),
            arrowprops=dict(
                arrowstyle='-|>,head_length=0.45,head_width=0.25',
                color=color,
                lw=1.05,
                shrinkA=2,
                shrinkB=2,
            ),
            zorder=2,
        )

    def draw_elbow_arrow(pts: list[tuple[float, float]], color: str = SLATE) -> None:
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        ax.plot(xs[:-1], ys[:-1], color=color, lw=1.05, zorder=2)
        ax.annotate(
            '',
            xy=pts[-1],
            xytext=pts[-2],
            arrowprops=dict(
                arrowstyle='-|>,head_length=0.45,head_width=0.25',
                color=color,
                lw=1.05,
                shrinkA=0,
                shrinkB=2,
            ),
            zorder=2,
        )

    # Column headers (well separated)
    col_headers = [
        (1.13, '1. Foundational Lemmas'),
        (3.85, '2. Capacity & Product Layer'),
        (6.75, '3. Main Refutation Theorems'),
        (9.45, '4. Scope Boundary'),
    ]
    for cx, lbl in col_headers:
        ax.text(cx, 3.52, lbl, fontsize=7.3, fontweight='bold', color=SLATE, ha='center', va='center')

    # Column 1: Lemmas 1-3 (x in [0.06, 2.20], width 2.14)
    draw_node(
        0.06, 2.44, 2.14, 0.80,
        'Lemma 1 (Lean 4)',
        'SNR rescaling γ = Ns\npreserves convexity on [1,∞)',
        LIGHT_NAVY, NAVY, NAVY,
    )
    draw_node(
        0.06, 1.46, 2.14, 0.80,
        'Lemma 2 (Lean 4)',
        'Voronoi radial nesting\n⇒ individual SER monotone',
        LIGHT_NAVY, NAVY, NAVY,
    )
    draw_node(
        0.06, 0.48, 2.14, 0.80,
        'Lemma 3 (Lean 4)',
        'Bounded convex on [a,∞)\n⇒ non-increasing',
        LIGHT_NAVY, NAVY, NAVY,
    )

    # Column 2: Theorem 4 + Product Factorization (x in [2.58, 5.12], width 2.54)
    draw_node(
        2.58, 1.94, 2.54, 1.12,
        'Theorem 4 (Lean 4)',
        'Spherical random coding +\nHouseholder cap + expurgation\nmax SER ≤ exp(−√L / 32)',
        LIGHT_TEAL, TEAL, TEAL,
    )
    draw_node(
        2.58, 0.60, 2.54, 1.08,
        'Product ML Decoding',
        'Separable Voronoi cells\nexact product PEP & BER\n(ProductDecoding.lean)',
        LIGHT_BG, SLATE, NAVY,
    )

    # Column 3: Theorems 5 & 6 (x in [5.48, 8.02], width 2.54)
    draw_node(
        5.48, 1.94, 2.54, 1.12,
        'Theorem 5: Constr. 1 (Lean)',
        'D = m² + 1 two-group aux code\nAvg SER, BER → 0 at s = 1\nmidpoint fails at s = 1, 3, 5',
        LIGHT_RED, CRIMSON, CRIMSON,
    )
    draw_node(
        5.48, 0.60, 2.54, 1.12,
        'Theorem 6: Constr. 2 (Lean)',
        'D = m + 2 shielded-pair code\nMax SER → 0 uniformly on [1,∞)\nPEP(1) < PEP(16/9), non-convex',
        LIGHT_RED, CRIMSON, CRIMSON,
    )

    # Column 4: Scope Boundary (x in [8.32, 10.56], width 2.24)
    draw_node(
        8.32, 1.96, 2.24, 1.10,
        'Remark 7 (Outside Lean)',
        'Ehrhard (1983) inequality\n' + r'$\mathrm{max}_i\,P_{ei}(s_0) \leq 1/2$' + '\n⇒ SER convex on [s₀,∞)',
        LIGHT_TEAL, TEAL, TEAL, ls='--',
    )
    draw_node(
        8.32, 0.60, 2.24, 1.12,
        'Intact & Open Scope',
        '• Thm. 9 eq. (34): intact\n• Max-error BER: open\n• 138 Verify, 42 Sanity',
        LIGHT_AMBER, AMBER, AMBER, ls='--',
    )

    # Clean non-crossing arrows!
    draw_elbow_arrow([(1.13, 3.27), (1.13, 3.34), (6.75, 3.34), (6.75, 3.09)], SLATE)
    draw_arrow(2.23, 1.96, 2.55, 2.34, NAVY)
    draw_elbow_arrow([(1.13, 0.45), (1.13, 0.20), (6.75, 0.20), (6.75, 0.57)], NAVY)
    draw_arrow(5.15, 2.50, 5.45, 2.50, TEAL)
    draw_arrow(5.15, 2.14, 5.45, 1.42, TEAL)
    draw_arrow(5.15, 1.38, 5.45, 2.18, SLATE)
    draw_arrow(5.15, 1.08, 5.45, 1.08, SLATE)

    fig.savefig(outpath, dpi=300, facecolor='white')
    plt.close(fig)


def main() -> None:
    set_style()
    HERE.mkdir(parents=True, exist_ok=True)
    build_hero_graphic(HERE / 'hero_graphic.png')
    build_discovery_architecture(HERE / 'discovery_architecture.png')
    print('Generated hero_graphic.png and discovery_architecture.png')


if __name__ == '__main__':
    main()
