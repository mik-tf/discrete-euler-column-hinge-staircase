#!/usr/bin/env python3
"""
Generate all publication figures for the research paper and companion introduction
without scipy (pure NumPy + Matplotlib + fractions.Fraction).

Outputs:
  figures/fig1_staircase_and_load.{pdf,png}
  figures/fig2_spring_profile_and_modes.{pdf,png}
  figures/fig3_spectrum_and_pell_ties.{pdf,png}
  intro/figures/fig1_intro_hinge_staircase.{pdf,png}
"""

from fractions import Fraction
import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from verify import B_frac, opt_k_frac, reduced_buckling_matrix, selector_ok

# Okabe-Ito colorblind-safe palette
BLUE = "#0072B2"
VERMILION = "#D55E00"
TEAL = "#009E73"
AMBER = "#E69F00"
CHARCOAL = "#222222"
SLATE = "#666666"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.3,
    "figure.dpi": 200,
    "savefig.dpi": 200,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def best_ms(N: int) -> list[int]:
    return [m for m in range(N - 1) if selector_ok(N, m)]


def make_fig1(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))
    fig.subplots_adjust(wspace=0.28, top=0.88, bottom=0.15, left=0.07, right=0.98)

    Ns = np.arange(3, 61)
    m_high = np.array([max(best_ms(int(N))) for N in Ns])

    # Panel (a): Hinge-migration staircase m*(N)
    ax1.step(Ns, m_high, where="mid", color=BLUE, linewidth=1.8,
             label=r"Upper optimal hinge $m^*_{\max}(N)$")
    slope = 1.0 - 1.0 / math.sqrt(2.0)
    N_line = np.linspace(3, 60, 200)
    ax1.plot(N_line, slope * N_line, "--", color=VERMILION, linewidth=1.4,
             label=r"Asymptote $(1 - 1/\sqrt{2})N$")

    # Highlight Pell ties N=3 (m=0,1) and N=20 (m=5,6) in clean open whitespace
    for N_t, m0, m1, tx, ty in [(3, 0, 1, 14, 0.0), (20, 5, 6, 30, 2.2)]:
        ax1.plot([N_t, N_t], [m0, m1], color=TEAL, linewidth=2.0, zorder=4)
        ax1.scatter([N_t], [m0], facecolors="white", edgecolors=TEAL, s=38, lw=1.5, zorder=5)
        ax1.scatter([N_t], [m1], facecolors=TEAL, edgecolors=TEAL, s=38, lw=1.2, zorder=5)
        ax1.annotate(
            f"Pell tie $N={N_t}$\n($m={m0},{m1}$)",
            xy=(N_t + 0.4, m0),
            xytext=(tx, ty),
            fontsize=8.0,
            color=TEAL,
            arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0, shrinkA=2, shrinkB=4),
        )

    ax1.set_xlim(1, 62)
    ax1.set_ylim(-1.6, 22.0)
    ax1.set_xlabel(r"Number of links $N$")
    ax1.set_ylabel(r"Optimal hinge index $m^*(N)$")
    ax1.set_title("(a) Integer hinge-migration staircase", pad=8)
    ax1.grid(True, linestyle=":", alpha=0.4)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # Panel (b): Rescaled buckling load N^3 P*(N) -> 12 + 9 sqrt(2)
    Ns2 = np.arange(3, 121)
    scaled_P = np.array([
        float(Fraction(int(N) ** 3, 1) / B_frac(int(N), max(best_ms(int(N)))))
        for N in Ns2
    ])
    P_lim = 12.0 + 9.0 * math.sqrt(2.0)

    ax2.plot(Ns2, scaled_P, color=BLUE, linewidth=1.6, label=r"$N^3 P_*(N)$")
    ax2.axhline(P_lim, color=VERMILION, linestyle="--", linewidth=1.4,
                label=r"Continuum limit $12 + 9\sqrt{2} \approx 24.728$")

    ax2.scatter([3, 8, 20], [scaled_P[0], scaled_P[5], scaled_P[17]],
                color=TEAL, s=34, zorder=5)
    ax2.annotate(
        r"$N=3$: $27/2$",
        xy=(3, scaled_P[0]),
        xytext=(15, 14.3),
        fontsize=8.0,
        color=CHARCOAL,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.9, shrinkA=2, shrinkB=4),
    )
    ax2.annotate(
        r"$N=8$: $64/3$",
        xy=(8, scaled_P[5]),
        xytext=(24, 19.3),
        fontsize=8.0,
        color=CHARCOAL,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.9, shrinkA=2, shrinkB=4),
    )
    ax2.annotate(
        r"$N=20$: $160/7$",
        xy=(20, scaled_P[17]),
        xytext=(42, 21.4),
        fontsize=8.0,
        color=CHARCOAL,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.9, shrinkA=2, shrinkB=4),
    )

    ax2.set_xlim(0, 124)
    ax2.set_ylim(12.0, 27.5)
    ax2.set_xlabel(r"Number of links $N$")
    ax2.set_ylabel(r"Rescaled load $N^3 P_*(N)$")
    ax2.set_title("(b) Convergence to the continuum limit", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    for ext in ("pdf", "png"):
        fig.savefig(out_dir / f"fig1_staircase_and_load.{ext}")
    plt.close(fig)


def make_fig2(out_dir: Path) -> None:
    N, m = 12, 3
    n = N - m
    k_exact = np.array([float(x) for x in opt_k_frac(N, m)])
    t_val = m * (m + 1) / (2.0 * n)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))
    fig.subplots_adjust(wspace=0.28, top=0.88, bottom=0.15, left=0.07, right=0.98)

    # Panel (a): Spring stiffness distribution k*_j for N=12, m*=3
    js = np.arange(N)
    ax1.bar(js[:m], k_exact[:m], color=BLUE, alpha=0.85, edgecolor=CHARCOAL, linewidth=0.6,
            label=r"Stub springs ($0 \leq j < m^*$)")
    ax1.bar(js[m + 1:], k_exact[m + 1:], color=TEAL, alpha=0.85, edgecolor=CHARCOAL, linewidth=0.6,
            label=r"Tail parabolic arch ($j > m^*$)")
    ax1.scatter([m], [0.0], color=VERMILION, s=55, zorder=5,
                label=r"Internal zero hinge ($k^*_{m^*} = 0$)")
    ax1.annotate(
        r"Zero hinge $k^*_3 = 0$",
        xy=(m, 0.005),
        xytext=(1.8, 0.145),
        fontsize=8.2,
        color=VERMILION,
        ha="center",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=1.1, shrinkA=2, shrinkB=4),
    )

    ax1.set_xticks(js)
    ax1.set_xlim(-0.7, N - 0.3)
    ax1.set_ylim(-0.012, 0.245)
    ax1.set_xlabel(r"Joint index $j$")
    ax1.set_ylabel(r"Optimal spring stiffness $k^*_j$")
    ax1.set_title(r"(a) Optimal spring budget ($N=12,\, m^*=3,\, P_*=1/78$)", pad=8)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.4)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # Panel (b): Two exact zero-sum buckling eigenmodes u and v
    links = np.arange(1, N + 1)
    u = np.array([float(i) if i <= m else -t_val for i in links])
    u = u / np.linalg.norm(u)
    v = np.array([0.0 if i <= m else (i - m) - (n + 1) / 2.0 for i in links])
    v = v / np.linalg.norm(v)

    ax2.axhline(0.0, color="#BBBBBB", linewidth=0.9)
    ax2.axvline(m + 0.5, color=VERMILION, linestyle=":", linewidth=1.2)
    ax2.plot(links, u, "o-", color=BLUE, linewidth=1.6, markersize=4.5,
             label=r"Stub mode $\hat{u}$ (constant tail)")
    ax2.plot(links, v, "s--", color=TEAL, linewidth=1.6, markersize=4.5,
             label=r"Tail mode $\hat{v}$ (zero stub, affine tail)")
    ax2.text(3.75, 0.42, "Hinge joint\n$j = 3$", color=VERMILION, fontsize=8.0)

    ax2.set_xticks(links)
    ax2.set_xlim(0.5, N + 0.5)
    ax2.set_ylim(-0.62, 0.96)
    ax2.set_xlabel(r"Bar link index $i$")
    ax2.set_ylabel(r"Normalized bar angle $\theta_i$")
    ax2.set_title(r"(b) Bimodal eigenmodes at $\lambda_1 = \lambda_2 = P_*(12)$", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    for ext in ("pdf", "png"):
        fig.savefig(out_dir / f"fig2_spring_profile_and_modes.{ext}")
    plt.close(fig)


def make_fig3(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))
    fig.subplots_adjust(wspace=0.28, top=0.88, bottom=0.15, left=0.07, right=0.98)

    # Panel (a): Normalized eigenvalues lambda_r / P*(N) for N = 3..25
    Ns = np.arange(3, 26)
    r1, r2, r3 = [], [], []
    for N in Ns:
        m = max(best_ms(int(N))) if N > 3 else 0
        P = float(Fraction(1, 1) / B_frac(int(N), m))
        k = np.array([float(x) for x in opt_k_frac(int(N), m)])
        evs = np.linalg.eigvalsh(reduced_buckling_matrix(k)) / P
        r1.append(evs[0])
        r2.append(evs[1])
        r3.append(evs[2] if len(evs) >= 3 else np.nan)

    ax1.plot(Ns, r1, "o-", color=BLUE, linewidth=1.6, markersize=4.0, label=r"$\lambda_1 / P_*(N)$")
    ax1.plot(Ns, r2, "s--", color=TEAL, linewidth=1.4, markersize=3.8, label=r"$\lambda_2 / P_*(N)$")
    ax1.plot(Ns, r3, "^:", color=VERMILION, linewidth=1.4, markersize=4.2, label=r"$\lambda_3 / P_*(N)$")
    ax1.annotate(
        r"$N=3, m^*=0$:" + "\n" + r"unimodal ($\lambda_2/\lambda_1 = 3$)",
        xy=(3.1, 3.03),
        xytext=(6.2, 3.42),
        fontsize=8.0,
        color=CHARCOAL,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.9, shrinkA=2, shrinkB=4),
    )

    ax1.set_xlim(2.3, 25.8)
    ax1.set_ylim(0.5, 4.4)
    ax1.set_xlabel(r"Number of links $N$ (with $m^*=0$ at $N=3$, $m^* \geq 1$ for $N \geq 4$)")
    ax1.set_ylabel(r"Normalized buckling eigenvalues $\lambda_r / P_*(N)$")
    ax1.set_title("(a) Unimodal-to-bimodal spectral dichotomy", pad=8)
    ax1.grid(True, linestyle=":", alpha=0.4)
    ax1.legend(loc="center right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    # Panel (b): Pell tie convex mixture at N = 20 (m = 5 vs m = 6)
    N_tie = 20
    P20 = 1.0 / 350.0
    k5 = np.array([float(x) for x in opt_k_frac(N_tie, 5)])
    k6 = np.array([float(x) for x in opt_k_frac(N_tie, 6)])
    ss = np.linspace(0.0, 1.0, 81)
    l1, l2, l3 = [], [], []
    for s in ss:
        ks = (1.0 - s) * k5 + s * k6
        evs = np.linalg.eigvalsh(reduced_buckling_matrix(ks)) / P20
        l1.append(evs[0])
        l2.append(evs[1])
        l3.append(evs[2])

    ax2.plot(ss, l1, "-", color=BLUE, linewidth=2.0, label=r"$\lambda_1(s) / P_*(20) \equiv 1$")
    ax2.plot(ss, l2, "--", color=TEAL, linewidth=1.7, label=r"$\lambda_2(s) / P_*(20)$ (hinge-optional)")
    ax2.plot(ss, l3, ":", color=VERMILION, linewidth=1.6, label=r"$\lambda_3(s) / P_*(20)$")
    ax2.scatter([0.0, 1.0], [1.0, 1.0], color=AMBER, edgecolor=CHARCOAL, s=45, zorder=5)

    ax2.set_xlim(-0.04, 1.04)
    ax2.set_ylim(0.75, 4.05)
    ax2.set_xlabel(r"Convex mixture parameter $s$ in $(1-s)k^{(5)} + s k^{(6)}$")
    ax2.set_ylabel(r"Normalized eigenvalues $\lambda_r(s) / P_*(20)$")
    ax2.set_title(r"(b) Pell tie mixture at $N=20$ ($P_*(20) = 1/350$)", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="center right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    for ext in ("pdf", "png"):
        fig.savefig(out_dir / f"fig3_spectrum_and_pell_ties.{ext}")
    plt.close(fig)


def make_intro_fig(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))
    fig.subplots_adjust(wspace=0.28, top=0.88, bottom=0.15, left=0.06, right=0.98)

    # Panel (a): Schematic geometry of the N-link pinned-clamped discrete Euler column (N=5, m*=1)
    thetas = np.array([0.36, -0.22, -0.14, -0.05, 0.05])
    xs = [0.0]
    ys = [0.0]
    for th in thetas:
        xs.append(xs[-1] + math.sin(th))
        ys.append(ys[-1] + math.cos(th))
    xs[-1] = 0.0

    ax1.axvline(0.0, color="#BBBBBB", linestyle="--", linewidth=1.0, zorder=1)
    ax1.plot([-0.38, 0.38], [0.0, 0.0], color=CHARCOAL, linewidth=3.0, zorder=3)
    for hx in np.linspace(-0.34, 0.30, 8):
        ax1.plot([hx, hx - 0.08], [0.0, -0.18], color=SLATE, linewidth=0.9)

    ax1.plot(xs, ys, "-", color=BLUE, linewidth=2.6, zorder=4)
    for j in range(len(xs) - 1):
        if j == 1:
            ax1.scatter([xs[j]], [ys[j]], facecolors="white", edgecolors=VERMILION, s=75, lw=2.0, zorder=6)
        else:
            ax1.scatter([xs[j]], [ys[j]], color=TEAL, edgecolor=CHARCOAL, s=55, lw=0.8, zorder=5)
    ax1.scatter([xs[-1]], [ys[-1]], marker="o", facecolors=AMBER, edgecolors=CHARCOAL, s=65, lw=1.0, zorder=6)
    ax1.annotate(
        r"Load $P$" + "\n(top pin)",
        xy=(0.0, ys[-1]),
        xytext=(0.18, ys[-1] + 0.36),
        fontsize=8.2,
        color=CHARCOAL,
        ha="left",
        arrowprops=dict(arrowstyle="->", color=CHARCOAL, lw=1.4, shrinkA=2, shrinkB=5),
    )
    ax1.annotate(
        r"Zero hinge $k^*_{m^*} = 0$",
        xy=(xs[1], ys[1]),
        xytext=(-0.58, 1.45),
        fontsize=8.2,
        color=VERMILION,
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=1.1, shrinkA=2, shrinkB=5),
    )
    ax1.annotate(
        r"Clamped base $k_0$",
        xy=(0.0, 0.0),
        xytext=(0.18, 0.25),
        fontsize=8.2,
        color=TEAL,
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0, shrinkA=2, shrinkB=5),
    )

    ax1.set_xlim(-0.72, 0.72)
    ax1.set_ylim(-0.35, 5.75)
    ax1.set_xticks([])
    ax1.set_yticks([])
    ax1.set_xlabel("Horizontal deflection (top pin constrained to vertical axis)")
    ax1.set_title(r"(a) Rigid-bar column with optimal internal hinge", pad=8)

    # Panel (b): Step staircase + Pell ties (clean intro overview)
    Ns = np.arange(3, 51)
    m_high = np.array([max(best_ms(int(N))) for N in Ns])
    slope = 1.0 - 1.0 / math.sqrt(2.0)
    ax2.step(Ns, m_high, where="mid", color=BLUE, linewidth=1.8,
             label=r"Optimal hinge index $m^*(N)$")
    ax2.plot(Ns, slope * Ns, "--", color=VERMILION, linewidth=1.4,
             label=r"Asymptote $(1 - 1/\sqrt{2})N$")
    for N_t, m0, m1, tx, ty in [(3, 0, 1, 13, 0.0), (20, 5, 6, 28, 2.0)]:
        ax2.plot([N_t, N_t], [m0, m1], color=TEAL, lw=2.0, zorder=4)
        ax2.scatter([N_t], [m0], facecolors="white", edgecolors=TEAL, s=36, lw=1.5, zorder=5)
        ax2.scatter([N_t], [m1], facecolors=TEAL, edgecolors=TEAL, s=36, lw=1.2, zorder=5)
        ax2.annotate(
            f"Pell tie $N={N_t}$",
            xy=(N_t + 0.4, m0),
            xytext=(tx, ty),
            fontsize=8.0,
            color=TEAL,
            arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0, shrinkA=2, shrinkB=4),
        )

    ax2.set_xlim(1, 52)
    ax2.set_ylim(-1.4, 18.0)
    ax2.set_xlabel(r"Number of rigid links $N$")
    ax2.set_ylabel(r"Optimal hinge index $m^*(N)$")
    ax2.set_title(r"(b) Exact hinge-migration staircase ($N \leq 50$)", pad=8)
    ax2.grid(True, linestyle=":", alpha=0.4)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC")

    for ext in ("pdf", "png"):
        fig.savefig(out_dir / f"fig1_intro_hinge_staircase.{ext}")
    plt.close(fig)


def main():
    root = Path(__file__).resolve().parents[1]
    fig_dir = root / "figures"
    intro_fig_dir = root / "intro" / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    intro_fig_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(fig_dir)
    make_fig2(fig_dir)
    make_fig3(fig_dir)
    make_intro_fig(intro_fig_dir)
    print("Generated all figures in figures/ and intro/figures/.")


if __name__ == "__main__":
    main()
