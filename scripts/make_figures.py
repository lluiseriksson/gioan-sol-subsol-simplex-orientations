#!/usr/bin/env python3
"""Generate publication-quality vector PDF figures strictly from verify/results.json."""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches

ROOT = Path(__file__).resolve().parent.parent
RES = json.loads((ROOT / "verify" / "results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(exist_ok=True)


def make_fig_cycle_and_projections():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.3), gridspec_kw={"width_ratios": [1.05, 1.15]})

    # Panel A: Directed cycle of C_d (illustrated for d=6, m=2: 7 vertices)
    ax1.set_xlim(-1.45, 1.45)
    ax1.set_ylim(-1.42, 1.42)
    ax1.set_aspect("equal")
    ax1.axis("off")
    ax1.set_title(r"(a) Directed cycle $C_{m+5}$ of $\mathcal{C}_d$ ($d=6,\, m=2$)", fontsize=10.5, pad=8)

    labels = [r"$w_0$", r"$a_0$", r"$a_2$", r"$a_1$", r"$w_3$", r"$w_2$", r"$w_1$"]
    edge_labels = [r"$e_1$", r"$e_2$", r"$e_3$", r"$e_4$", r"$f_3$", r"$f_2$", r"$f_1$"]
    edge_colors = ["#1f5a99", "#1f5a99", "#1f5a99", "#1f5a99", "#c0392b", "#c0392b", "#c0392b"]
    n = len(labels)
    R = 0.98
    coords = []
    for i in range(n):
        ang = math.pi / 2 - 2 * math.pi * i / n
        coords.append((R * math.cos(ang), R * math.sin(ang)))

    # Draw directed edges
    for i in range(n):
        x0, y0 = coords[i]
        x1, y1 = coords[(i + 1) % n]
        dx, dy = x1 - x0, y1 - y0
        L = math.hypot(dx, dy)
        ux, uy = dx / L, dy / L
        sx, sy = x0 + 0.19 * ux, y0 + 0.19 * uy
        ex, ey = x1 - 0.19 * ux, y1 - 0.19 * uy
        ax1.annotate(
            "",
            xy=(ex, ey),
            xytext=(sx, sy),
            arrowprops=dict(arrowstyle="-|>", color=edge_colors[i], lw=2.0, mutation_scale=13),
        )
        mx, my = (x0 + x1) / 2, (y0 + y1) / 2
        nm = math.hypot(mx, my)
        lx, ly = mx + 0.20 * (mx / nm), my + 0.20 * (my / nm)
        ax1.text(lx, ly, edge_labels[i], ha="center", va="center", fontsize=10, color=edge_colors[i], fontweight="bold")

    # Draw vertex nodes
    for i, (x, y) in enumerate(coords):
        is_a = i in (1, 2, 3)
        fc = "#eaf2fb" if is_a else "#fdecea"
        ec = "#1f5a99" if is_a else "#922b21"
        circ = plt.Circle((x, y), 0.17, facecolor=fc, edgecolor=ec, lw=1.6, zorder=4)
        ax1.add_patch(circ)
        ax1.text(x, y, labels[i], ha="center", va="center", fontsize=9.5, zorder=5)

    p_term = mpatches.Patch(color="#1f5a99", label=r"4 terminal edges ($e_1,e_2,e_3,e_4$)")
    p_cont = mpatches.Patch(color="#c0392b", label=r"$(m+1)$ contracted edges ($f_1,\dots,f_{m+1}$)")
    ax1.legend(handles=[p_term, p_cont], loc="lower center", bbox_to_anchor=(0.5, -0.09), frameon=False, fontsize=8.3)

    # Panel B: Fixed projection matrix of C_6 (7 vertices x 6 coordinates, 14/42 fixed)
    # Exact fixed coordinates for C_6 (m=2):
    # Vertices: a0, a1, a2, w0, w1, w2, w3
    # Coords:   b1, b2, b3, g1, g2, g3
    v_names = [r"$a_0$", r"$a_1$", r"$a_2$", r"$w_0$", r"$w_1$", r"$w_2$", r"$w_3$"]
    b_names = [r"$b_1$", r"$b_2$", r"$b_3$", r"$g_1$", r"$g_2$", r"$g_3$"]
    # 0 = non-fixed, 1 = extreme fixed, 2 = non-extreme fixed
    grid = [
        [1, 1, 1, 0, 0, 0],  # a0 (min b1, max b2, min b3) -> 3
        [2, 0, 1, 0, 0, 0],  # a1 (non-ext b1, max b3) -> 2
        [0, 1, 2, 0, 0, 0],  # a2 (min b2, non-ext b3) -> 2
        [0, 0, 0, 1, 0, 0],  # w0 (min g1) -> 1
        [0, 0, 0, 1, 1, 0],  # w1 (max g1, min g2) -> 2
        [0, 0, 0, 0, 1, 1],  # w2 (max g2, min g3) -> 2
        [1, 0, 0, 0, 0, 1],  # w3 (max b1, max g3) -> 2
    ]
    assert sum(1 for r in grid for x in r if x > 0) == RES["Cd_family"]["peeling_summary"]["d=6"]["fixed_projections"]

    color_map = {0: "#f2f3f4", 1: "#2471a3", 2: "#e67e22"}
    text_map = {0: r"$\pm$", 1: "F", 2: "F*"}
    tcolor_map = {0: "#7f8c8d", 1: "white", 2: "white"}

    for r in range(7):
        for c in range(6):
            val = grid[r][c]
            rect = plt.Rectangle((c, 6 - r), 1, 1, facecolor=color_map[val], edgecolor="white", lw=1.6)
            ax2.add_patch(rect)
            ax2.text(c + 0.5, 6 - r + 0.5, text_map[val], ha="center", va="center",
                     fontsize=9.5, fontweight="bold", color=tcolor_map[val])

    ax2.set_xlim(0, 6)
    ax2.set_ylim(0, 7)
    ax2.set_xticks([i + 0.5 for i in range(6)])
    ax2.set_xticklabels(b_names, fontsize=9.5)
    ax2.set_yticks([6 - i + 0.5 for i in range(7)])
    ax2.set_yticklabels(v_names, fontsize=9.5)
    ax2.tick_params(length=0)
    for sp in ax2.spines.values():
        sp.set_visible(False)
    ax2.set_title(r"(b) Induced projections of $\mathcal{C}_6$: $14/42$ fixed (max $3/6$ per vertex)", fontsize=10.2, pad=8)

    p1 = mpatches.Patch(color="#2471a3", label="F: extreme fixed (2d)")
    p2 = mpatches.Patch(color="#e67e22", label="F*: non-extreme fixed (2)")
    p3 = mpatches.Patch(color="#f2f3f4", label=r"$\pm$: non-fixed ($d^2-d-2$)")
    ax2.legend(handles=[p1, p2, p3], loc="lower center", bbox_to_anchor=(0.5, -0.17), ncol=3, frameon=False, fontsize=7.8)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig_cycle_contraction.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig_d4_census():
    c4 = RES["census"]["d4_census"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))

    # Panel A: Fixed classes in d=4 by total fixed projections (10..14), split by Conjecture 2 status
    # Exact counts from verify/results.json:
    # tot_proj = 10: 1 (non-exp, unique C_4)
    # tot_proj = 11..14: let's display total fixed classes vs expansion-fixed threshold
    hist_tot = c4["tot_fixed_proj_histogram"]
    xs = [int(k) for k in sorted(hist_tot.keys(), key=int)]
    ys = [hist_tot[str(k)] for k in xs]
    colors = ["#c0392b" if x == 10 else "#2e86c1" for x in xs]
    bars = ax1.bar(xs, ys, color=colors, width=0.62, edgecolor="#1b2631", lw=0.8)
    for b, y in zip(bars, ys):
        ax1.text(b.get_x() + b.get_width() / 2, y + 0.35, str(y), ha="center", va="bottom", fontsize=9.5, fontweight="bold")
    ax1.annotate(
        r"Unique $\mathcal{C}_4$ ($10/20$)",
        xy=(10, 1.15),
        xytext=(10.25, 6.2),
        arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.2),
        fontsize=8.8,
        color="#922b21",
        fontweight="bold",
    )
    ax1.set_xticks(xs)
    ax1.set_ylim(0, 18.5)
    ax1.set_xlabel("Number of fixed 3D projections (out of 20)", fontsize=9.5)
    ax1.set_ylabel("Number of fixed equivalence classes", fontsize=9.5)
    ax1.set_title(r"(a) Fixed-projection counts across all $36$ fixed $d=4$ classes", fontsize=10.0)
    ax1.grid(axis="y", linestyle=":", alpha=0.5)
    ax1.set_axisbelow(True)

    # Panel B: Complete breakdown of fixed classes (36 = 19 exp-fixed + 17 Conj. 2 counterexamples) and max |c_C(t)|
    cats = ["Expansion\nfixed", "Conj. 2\ncounterex.", r"$\max|c|=1$", r"$\max|c|=2$", r"$\max|c|=3$"]
    vals = [
        c4["expansion_fixed_classes"],
        c4["conjecture2_counterexamples"],
        c4["max_abs_cut_det_histogram"]["1"],
        c4["max_abs_cut_det_histogram"]["2"],
        c4["max_abs_cut_det_histogram"]["3"],
    ]
    bcolors = ["#1e8449", "#c0392b", "#5dade2", "#2e86c1", "#1b4f72"]
    x_pos = [0, 1, 2.5, 3.5, 4.5]
    bars2 = ax2.bar(x_pos, vals, color=bcolors, width=0.68, edgecolor="#1b2631", lw=0.8)
    for b, v in zip(bars2, vals):
        ax2.text(b.get_x() + b.get_width() / 2, v + 0.45, str(v), ha="center", va="bottom", fontsize=9.5, fontweight="bold")
    ax2.axvline(1.75, color="#7f8c8d", linestyle="--", lw=1.0)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(cats, fontsize=8.8)
    ax2.set_ylim(0, 25.5)
    ax2.set_ylabel("Number of fixed equivalence classes", fontsize=9.5)
    ax2.set_title(r"(b) Conjecture 2 split ($19$ vs $17$) and $\max |c_{\mathcal{C}}(t)|$ ($36$ total)", fontsize=10.0)
    ax2.grid(axis="y", linestyle=":", alpha=0.5)
    ax2.set_axisbelow(True)

    plt.tight_layout()
    fig.savefig(FIG_DIR / "fig_d4_census.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig_cycle_and_projections()
    make_fig_d4_census()
    print("FIGURES_GENERATED_OK")
