#!/usr/bin/env python3
"""
Generate all 3 publication-grade quantitative vector PDF figures directly from
the formally verified quantum circuits in data/*.json:
  1. paper/fig_gidney_pareto.pdf  -- Gidney AND/AND^dagger AES S-box Space-Time Pareto Frontier
  2. paper/fig_nct_pareto.pdf     -- Unitary NCT ({X, CNOT, Toffoli}) AES S-box Pareto Frontier
  3. paper/fig_layer_profiles.pdf -- Exact Per-Layer Parallel AND & Qubit-Liveness Profiles
"""

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO = pathlib.Path(__file__).resolve().parent.parent
DATA = REPO / "data"
PAPER = REPO / "paper"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Computer Modern Roman", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

C_PRIOR = "#6B7280"
C_ASIA23 = "#D97706"
C_OUR_C1 = "#0F4C81"
C_OUR_C2 = "#B91C1C"
C_TEAL = "#0D9488"
C_LIGHT = "#CBD5E1"


def load_metrics(fname: str) -> dict:
    return json.loads((DATA / fname).read_text(encoding="utf-8"))


def compute_layer_breakdown(fname: str) -> list[dict]:
    """Compute exact per-layer qubit accounting directly from data/*.json."""
    d = load_metrics(fname)
    n = d["n_bits"]
    W = d["width"]
    ones = (1 << (1 << n)) - 1
    state = [0] * W
    for x in range(1 << n):
        for bit in range(n):
            if (x >> bit) & 1:
                state[d["in_wires"][bit]] |= 1 << x
    masks = [0] * W
    if d["mapping"] == "C2_out_of_place_xor":
        for bit in range(n):
            masks[d["out_wires"][bit]] = 1 << bit

    t_layer = [0] * W
    layers = []
    for g in d["gates"]:
        op = g[0]
        if op == "X":
            state[g[1]] ^= ones
        elif op == "CNOT":
            c, t = g[1], g[2]
            state[t] ^= state[c]
            masks[t] ^= masks[c]
            t_layer[c] = t_layer[t] = max(t_layer[c], t_layer[t])
        elif op == "AND":
            c1, c2, t = g[1], g[2], g[3]
            l = max(t_layer[c1], t_layer[c2], t_layer[t]) + 1
            t_layer[c1] = t_layer[c2] = t_layer[t] = l
            while len(layers) < l:
                layers.append({"k": 0, "touched": [False] * W, "nonzero": [False] * W})
            layers[l - 1]["k"] += 1
            layers[l - 1]["touched"][c1] = True
            layers[l - 1]["touched"][c2] = True
            layers[l - 1]["touched"][t] = True
            for q in range(W):
                if state[q] != 0 or masks[q] != 0:
                    layers[l - 1]["nonzero"][q] = True
            state[t] = state[c1] & state[c2]
        elif op == "AND_dg":
            c1, c2, t = g[1], g[2], g[3]
            state[t] ^= state[c1] & state[c2]
            l = max(t_layer[c1], t_layer[c2], t_layer[t])
            t_layer[c1] = t_layer[c2] = t_layer[t] = l

    out = []
    for i, lay in enumerate(layers):
        k = lay["k"]
        touched = sum(lay["touched"])
        live_idle = sum(1 for q in range(W) if (not lay["touched"][q]) and lay["nonzero"][q])
        free_clean = sum(1 for q in range(W) if (not lay["touched"][q]) and (not lay["nonzero"][q]))
        reused_aux = min(k, free_clean)
        unused_clean = free_clean - reused_aux
        extra_aux = max(0, k - free_clean)
        assert touched + live_idle + reused_aux + unused_clean == W
        out.append({
            "layer": i + 1,
            "k": k,
            "touched": touched,
            "live_idle": live_idle,
            "reused_aux": reused_aux,
            "unused_clean": unused_clean,
            "extra_aux": extra_aux,
            "total_w": W + extra_aux,
        })
    return out


def make_fig1_gidney_pareto() -> None:
    # Load verified data from JSON
    c1_td3 = load_metrics("aes_gidney_td3_42and_c1.json")["metrics"]
    c2_td3 = load_metrics("aes_gidney_td3_42and_c2.json")["metrics"]
    c1_td4_w76 = load_metrics("aes_gidney_td4_b121_42and_c1.json")["metrics"]
    c2_td4_w84 = load_metrics("aes_gidney_td4_b121_42and_c2.json")["metrics"]
    c1_td4_33 = load_metrics("aes_gidney_td4_33and_c1.json")["metrics"]
    c2_td4_33 = load_metrics("aes_gidney_td4_33and_c2.json")["metrics"]
    c1_td5_32 = load_metrics("aes_gidney_td5_32and_c1.json")["metrics"]
    c1_td6_33 = load_metrics("aes_gidney_td6_33and_c1.json")["metrics"]
    c2_td6_33 = load_metrics("aes_gidney_td6_33and_c2.json")["metrics"]
    c1_td7_32 = load_metrics("aes_gidney_td7_32and_c1.json")["metrics"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.35), dpi=300)

    # Prior art points: (TD, W_CT, label)
    prior = [
        (6, 136, "Jaques et al.\n(EUROCRYPT '20)"),
        (4, 136, "Huang & Sun\n(ASIACRYPT '22)"),
        (4, 99,  "Liu et al.\n(ASIACRYPT '23)"),
    ]

    # Our C1 Pareto frontier (minimum W_CT at each TD)
    c1_frontier = [c1_td3, c1_td4_w76, c1_td5_32, c1_td6_33, c1_td7_32]
    c1_tds = [m["gidney_t_depth"] for m in c1_frontier]
    c1_ws  = [m["gidney_clifford_t_width"] for m in c1_frontier]
    c1_vols = [t * w for t, w in zip(c1_tds, c1_ws)]

    # Our C2 points
    c2_pts = [c2_td3, c2_td4_w84, c2_td4_33, c2_td6_33]
    c2_tds = [m["gidney_t_depth"] for m in c2_pts]
    c2_ws  = [m["gidney_clifford_t_width"] for m in c2_pts]
    c2_vols = [t * w for t, w in zip(c2_tds, c2_ws)]

    # --- Panel (a): T-depth vs W_CT ---
    ax1.grid(True, linestyle="--")
    ax1.plot(c1_tds, c1_ws, color=C_OUR_C1, linewidth=1.8, zorder=3, label="Ours ($C_1$, verified frontier)")
    ax1.scatter(c1_tds, c1_ws, color=C_OUR_C1, s=55, zorder=5, edgecolors="white", linewidth=0.7)
    # 33-AND TD=4 C1 (strict dominance point)
    ax1.scatter([4], [c1_td4_33["gidney_clifford_t_width"]], color=C_TEAL, marker="s", s=52, zorder=6,
                edgecolors="white", linewidth=0.7, label="Ours ($C_1$, 33 AND, $T=132$)")
    # C2 points
    ax1.scatter(c2_tds, c2_ws, facecolors="white", edgecolors=C_OUR_C2, marker="D", s=44, linewidth=1.3,
                zorder=5, label="Ours ($C_2$, arbitrary $b$)")
    # Prior art
    ax1.scatter([6, 4], [136, 136], color=C_PRIOR, marker="^", s=55, zorder=4, label="Prior art (2020–2022)")
    ax1.scatter([4], [99], color=C_ASIA23, marker="*", s=130, zorder=6, edgecolors="black", linewidth=0.5,
                label="Liu et al. (ASIACRYPT '23)")

    # Annotations Panel (a)
    ax1.annotate("Jaques '20\n$(6, 136)$", xy=(6, 136), xytext=(6.0, 121), fontsize=7.6, color="#374151", ha="center",
                 arrowprops=dict(arrowstyle="->", color=C_PRIOR, lw=0.75))
    ax1.annotate("Huang–Sun '22\n$(4, 136)$", xy=(4, 136), xytext=(4.32, 136.5), fontsize=7.6, color="#374151", ha="left", va="center")
    ax1.annotate("ASIACRYPT '23\n$(4, 99, T=136)$", xy=(4, 99), xytext=(4.55, 108), fontsize=7.8,
                 color="#92400E", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_ASIA23, lw=0.9))
    ax1.annotate("$C_2$ TD=3\n$(3, 97)$", xy=(3, 97), xytext=(3.18, 117), fontsize=7.6, color=C_OUR_C2,
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C2, lw=0.8))
    ax1.annotate("$C_1$ TD=3\n$(3, 89)$", xy=(3, 89), xytext=(2.68, 67), fontsize=7.8, color=C_OUR_C1, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.9))
    ax1.annotate("33-AND $C_1$\n$(4, 83, T=132)$", xy=(4, 83), xytext=(4.85, 86), fontsize=7.5, color=C_TEAL,
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=0.8))
    ax1.annotate("$C_1$ TD=4\n$(4, 76)$", xy=(4, 76), xytext=(3.28, 52), fontsize=7.7, color=C_OUR_C1, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.85))
    ax1.annotate("$T=128$\n$(5, 64)$", xy=(5, 64), xytext=(5.15, 70), fontsize=7.5, color=C_OUR_C1)
    ax1.annotate("$C_1/C_2$\n$(6, 47)$", xy=(6, 47), xytext=(5.85, 56), fontsize=7.5, color=C_OUR_C1, ha="center")
    ax1.annotate("$T=128$\n$(7, 44)$", xy=(7, 44), xytext=(6.65, 34), fontsize=7.5, color=C_OUR_C1, ha="center")

    ax1.set_xlim(2.55, 7.45)
    ax1.set_ylim(28, 152)
    ax1.set_xticks([3, 4, 5, 6, 7])
    ax1.set_xlabel("$T$-Depth ($\\mathrm{TD}$)")
    ax1.set_ylabel("Exact Clifford+$T$ Physical Width $W_{\\mathrm{CT}}$ (qubits)")
    ax1.set_title("(a) Gidney $\\mathrm{AND}/\\mathrm{AND}^\\dagger$ Width vs. $T$-Depth")

    # --- Panel (b): T-depth vs Space-Time Volume TD * W_CT ---
    ax2.grid(True, linestyle="--")
    ax2.axhline(396, color=C_ASIA23, linestyle=":", linewidth=1.1, zorder=2)
    ax2.text(7.35, 406, "ASIACRYPT '23: $\\mathrm{TD}\\times W_{\\mathrm{CT}} = 396$",
             fontsize=7.6, color="#92400E", ha="right", va="bottom")

    ax2.plot(c1_tds, c1_vols, color=C_OUR_C1, linewidth=1.8, zorder=3)
    ax2.scatter(c1_tds, c1_vols, color=C_OUR_C1, s=55, zorder=5, edgecolors="white", linewidth=0.7)
    ax2.scatter([4], [4 * c1_td4_33["gidney_clifford_t_width"]], color=C_TEAL, marker="s", s=52, zorder=6,
                edgecolors="white", linewidth=0.7)
    ax2.scatter(c2_tds, c2_vols, facecolors="white", edgecolors=C_OUR_C2, marker="D", s=44, linewidth=1.3, zorder=5)
    ax2.scatter([6, 4], [816, 544], color=C_PRIOR, marker="^", s=55, zorder=4)
    ax2.scatter([4], [396], color=C_ASIA23, marker="*", s=130, zorder=6, edgecolors="black", linewidth=0.5)

    # Improvement arrow from ASIACRYPT 2023 (4, 396) to our TD=3 C1 (3, 267)
    ax2.annotate("", xy=(3.06, 274), xytext=(3.92, 386),
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=1.25, ls="--"))
    ax2.text(3.38, 355, "$-32.6\\%$", fontsize=8.2, color=C_OUR_C1, fontweight="bold", rotation=36, ha="center")

    ax2.annotate("Jaques '20\n$816$", xy=(6, 816), xytext=(5.55, 765), fontsize=7.6, color="#374151", ha="center")
    ax2.annotate("Huang–Sun '22\n$544$", xy=(4, 544), xytext=(4.25, 558), fontsize=7.6, color="#374151")
    ax2.annotate("267 ($C_1$)\n291 ($C_2$)", xy=(3, 267), xytext=(2.68, 175), fontsize=7.8,
                 color=C_OUR_C1, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.85))
    ax2.annotate("304 ($C_1$)", xy=(4, 304), xytext=(4.28, 222), fontsize=7.6, color=C_OUR_C1,
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.8))
    ax2.annotate("364 ($C_2$)", xy=(4, 364), xytext=(4.52, 355), fontsize=7.4, color=C_OUR_C2)
    ax2.annotate("282\n($C_1/C_2$)", xy=(6, 282), xytext=(6.0, 182), fontsize=7.7, color=C_OUR_C1,
                 ha="center", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.8))
    ax2.annotate("308", xy=(7, 308), xytext=(7.08, 250), fontsize=7.5, color=C_OUR_C1, ha="center")

    ax2.set_xlim(2.55, 7.45)
    ax2.set_ylim(150, 865)
    ax2.set_xticks([3, 4, 5, 6, 7])
    ax2.set_xlabel("$T$-Depth ($\\mathrm{TD}$)")
    ax2.set_ylabel("Space–Time Volume $\\mathrm{TD} \\times W_{\\mathrm{CT}}$")
    ax2.set_title("(b) Grover Space–Time Metric $\\mathrm{TD} \\times W_{\\mathrm{CT}}$")

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, frameon=True,
               edgecolor="#D1D5DB", bbox_to_anchor=(0.5, -0.07), fontsize=8.0)
    fig.tight_layout(rect=[0, 0.06, 1, 1], pad=1.1)
    out = PAPER / "fig_gidney_pareto.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2_nct_pareto() -> None:
    files_c1 = [
        "aes_nct_w20_c1.json",
        "aes_nct_w21_c1.json",
        "aes_nct_w25_46toff_c1.json",
        "aes_nct_w26_48toff_c1.json",
        "aes_nct_w30_48toff_par_c1.json",
        "aes_nct_td6_42and_c1.json",
    ]
    ours = [load_metrics(f)["metrics"] for f in files_c1]
    w20_c2 = load_metrics("aes_nct_w20_c2.json")["metrics"]

    ws = [m["width"] for m in ours]
    tds = [m["toffoli_depth"] for m in ours]
    vols = [w * t for w, t in zip(ws, tds)]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.3), dpi=300)

    # --- Panel (a): Width W vs Toffoli-Depth TD ---
    ax1.grid(True, linestyle="--")
    ax1.plot(ws, tds, color=C_OUR_C1, linewidth=1.8, zorder=3, label="Ours ($C_1$, verified Unitary NCT)")
    ax1.scatter(ws, tds, color=C_OUR_C1, s=55, zorder=5, edgecolors="white", linewidth=0.7)
    ax1.scatter([w20_c2["width"]], [w20_c2["toffoli_depth"]], facecolors="white", edgecolors=C_OUR_C2,
                marker="D", s=46, linewidth=1.3, zorder=6, label="Ours ($C_2$, $W=20$)")

    # Prior art (out-of-place Unitary NCT)
    ax1.scatter([32, 20], [40, 42], color=C_PRIOR, marker="^", s=55, zorder=4, label="Prior art (2020–2023)")
    ax1.scatter([20, 21], [32, 30], color=C_ASIA23, marker="*", s=120, zorder=6, edgecolors="black", linewidth=0.5,
                label="Chen et al. (2025)")

    ax1.annotate("Li et al. '23\n$(20, 42)$", xy=(20, 42), xytext=(23.5, 43.2), fontsize=7.6, color="#374151")
    ax1.annotate("Langenberg '20\n$(32, 40)$", xy=(32, 40), xytext=(36.0, 40.5), fontsize=7.6, color="#374151")
    ax1.annotate("Chen '25: $(20,32)$\n& $(21,30)$", xy=(20.5, 31.5), xytext=(28.5, 34.0), fontsize=7.6,
                 color="#92400E", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_ASIA23, lw=0.85))
    ax1.annotate("$W=20$ $C_1/C_2$\n$\\mathrm{TD}=30/31$", xy=(20, 30), xytext=(22.5, 13.5), fontsize=7.6,
                 color=C_OUR_C1, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.85))
    ax1.annotate("46 Toff\n$(25, 25)$", xy=(25, 25), xytext=(33.5, 26.8), fontsize=7.5, color=C_OUR_C1,
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.8))
    ax1.annotate("$(26, 21)$", xy=(26, 21), xytext=(34.5, 21.0), fontsize=7.5, color=C_OUR_C1,
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.75))
    ax1.annotate("$(30, 18)$", xy=(30, 18), xytext=(37.5, 16.0), fontsize=7.5, color=C_OUR_C1,
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.75))
    ax1.annotate("Pure Unitary NCT\n$(76, \\mathrm{TD}=6)$", xy=(76, 6), xytext=(60.5, 12.8), fontsize=7.8,
                 color=C_OUR_C1, fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.9))

    ax1.set_xlim(16, 82)
    ax1.set_ylim(2, 48)
    ax1.set_xlabel("Qubit Width $W$ (Unitary NCT, zero measurements)")
    ax1.set_ylabel("Toffoli-Depth ($\\mathrm{TD}$)")
    ax1.set_title("(a) Unitary NCT Toffoli-Depth vs. Width")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#D1D5DB")

    # --- Panel (b): Width W vs Space-Time Volume TD * W ---
    ax2.grid(True, linestyle="--")
    ax2.axhline(630, color=C_ASIA23, linestyle=":", linewidth=1.1, zorder=2)
    ax2.text(80.5, 642, "Chen et al. '25 best: $\\mathrm{TD}\\times W = 630$",
             fontsize=7.6, color="#92400E", ha="right", va="bottom")

    ax2.plot(ws, vols, color=C_OUR_C1, linewidth=1.8, zorder=3, label="Ours ($C_1$, verified)")
    ax2.scatter(ws, vols, color=C_OUR_C1, s=55, zorder=5, edgecolors="white", linewidth=0.7)
    ax2.scatter([w20_c2["width"]], [w20_c2["width"] * w20_c2["toffoli_depth"]], facecolors="white",
                edgecolors=C_OUR_C2, marker="D", s=46, linewidth=1.3, zorder=6, label="Ours ($C_2$, $W=20$: $620$)")
    ax2.scatter([32, 20], [1280, 840], color=C_PRIOR, marker="^", s=55, zorder=4)
    ax2.scatter([20, 21], [640, 630], color=C_ASIA23, marker="*", s=120, zorder=6, edgecolors="black", linewidth=0.5)

    ax2.annotate("Langenberg '20\n$1280$", xy=(32, 1280), xytext=(38, 1230), fontsize=7.6, color="#374151")
    ax2.annotate("Li '23\n$840$", xy=(20, 840), xytext=(24, 865), fontsize=7.6, color="#374151")
    ax2.annotate("600 ($C_1$)", xy=(20, 600), xytext=(21.5, 455), fontsize=7.7, color=C_OUR_C1, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.85))
    ax2.annotate("546 ($W=26$)", xy=(26, 546), xytext=(33, 568), fontsize=7.5, color=C_OUR_C1)
    ax2.annotate("540 ($W=30$)", xy=(30, 540), xytext=(37.5, 435), fontsize=7.6, color=C_OUR_C1,
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.8))
    ax2.annotate("456 ($W=76, \\mathrm{TD}=6$)\n$-27.6\\%$ vs. $630$", xy=(76, 456), xytext=(60, 535),
                 fontsize=7.8, color=C_OUR_C1, fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="->", color=C_OUR_C1, lw=0.9))

    ax2.set_xlim(16, 82)
    ax2.set_ylim(380, 1340)
    ax2.set_xlabel("Qubit Width $W$ (Unitary NCT, zero measurements)")
    ax2.set_ylabel("Space–Time Volume $\\mathrm{TD} \\times W$")
    ax2.set_title("(b) Unitary NCT Space–Time Metric $\\mathrm{TD} \\times W$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#D1D5DB")

    fig.tight_layout(pad=1.2)
    out = PAPER / "fig_nct_pareto.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig3_layer_profiles() -> None:
    prof_td3 = compute_layer_breakdown("aes_gidney_td3_42and_c1.json")
    prof_td4 = compute_layer_breakdown("aes_gidney_td4_b121_42and_c1.json")
    prof_td4_33 = compute_layer_breakdown("aes_gidney_td4_33and_c1.json")

    fig, axes = plt.subplots(1, 3, figsize=(11.0, 3.85), dpi=300, sharey=True)
    configs = [
        (axes[0], prof_td3,    "(a) Model-Minimal $T$-Depth $3$ (42 AND)\n$W_{\\mathrm{and}}=68,\\; W_{\\mathrm{CT}}=89$"),
        (axes[1], prof_td4,    "(b) Minimum $T$-Depth $4$ Width (42 AND)\n$W_{\\mathrm{and}}=64,\\; W_{\\mathrm{CT}}=76$"),
        (axes[2], prof_td4_33, "(c) $T=132$ Dominance $T$-Depth $4$ (33 AND)\n$W_{\\mathrm{and}}=65,\\; W_{\\mathrm{CT}}=83$"),
    ]

    cols = {
        "touched": "#0F4C81",
        "live_idle": "#4B5563",
        "reused_aux": "#0D9488",
        "unused_clean": "#CBD5E1",
        "extra_aux": "#DC2626",
    }

    for ax, prof, title in configs:
        x = np.arange(len(prof))
        touched = np.array([p["touched"] for p in prof])
        live_idle = np.array([p["live_idle"] for p in prof])
        reused = np.array([p["reused_aux"] for p in prof])
        unused = np.array([p["unused_clean"] for p in prof])
        extra = np.array([p["extra_aux"] for p in prof])
        ks = [p["k"] for p in prof]
        totals = [p["total_w"] for p in prof]
        w_and = int(touched[0] + live_idle[0] + reused[0] + unused[0])

        b1 = touched
        b2 = b1 + live_idle
        b3 = b2 + reused
        b4 = b3 + unused

        bar_w = 0.58
        ax.grid(True, axis="y", linestyle="--", zorder=0)
        ax.bar(x, touched, width=bar_w, color=cols["touched"], edgecolor="white", linewidth=0.5,
               label="Active AND wires ($c_1,c_2,t$)", zorder=3)
        ax.bar(x, live_idle, bottom=b1, width=bar_w, color=cols["live_idle"], edgecolor="white", linewidth=0.5,
               label="Live nonzero idle qubits", zorder=3)
        ax.bar(x, reused, bottom=b2, width=bar_w, color=cols["reused_aux"], edgecolor="white", linewidth=0.5,
               label="Reused clean $|0\\rangle$ Gidney aux", zorder=3)
        ax.bar(x, unused, bottom=b3, width=bar_w, color=cols["unused_clean"], edgecolor="white", linewidth=0.5,
               label="Unused clean $|0\\rangle$ idle qubits", zorder=3)
        ax.bar(x, extra, bottom=b4, width=bar_w, color=cols["extra_aux"], edgecolor="white", linewidth=0.5,
               hatch="///", label="Extra temporary Gidney aux", zorder=3)

        ax.axhline(w_and, color="#111827", linestyle="--", linewidth=0.9, zorder=4)
        for xi, k, tot, ex in zip(x, ks, totals, extra):
            lbl = f"$k={k}$\n(+{ex} aux)" if ex > 0 else f"$k={k}$\n(0 aux)"
            ax.text(xi, tot + 1.8, lbl, ha="center", va="bottom", fontsize=7.6,
                    color=("#991B1B" if ex > 0 else "#0F4C81"), fontweight="bold")

        ax.set_xticks(x)
        ax.set_xticklabels([f"Layer {p['layer']}" for p in prof])
        ax.set_title(title, fontsize=9.2)
        ax.set_ylim(0, 106)

    axes[0].set_ylabel("Physical Clifford+$T$ Qubit Budget per $T$-Layer")
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=3, frameon=True,
               edgecolor="#D1D5DB", bbox_to_anchor=(0.5, -0.07), fontsize=8.0)
    fig.tight_layout(rect=[0, 0.06, 1, 1], pad=1.0)
    out = PAPER / "fig_layer_profiles.pdf"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    PAPER.mkdir(parents=True, exist_ok=True)
    make_fig1_gidney_pareto()
    make_fig2_nct_pareto()
    make_fig3_layer_profiles()
