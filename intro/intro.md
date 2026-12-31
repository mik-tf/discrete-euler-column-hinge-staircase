---
title: "Where a Buckling Column Wants Its Hinge: An Exact Integer Staircase from Euler's Problem"
author: "Michaël Perreault"
description: "A plain-English introduction to the exact rational hinge-migration staircase, Pell-equation ties, and bimodal buckling dichotomy in optimal discrete pinned-clamped Euler columns."
date: "2026-12-31"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Where a buckling column wants its hinge"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Where should a chain of rigid bars carry its strongest springs to delay buckling? We explain why one joint can be left free and why the best location sometimes changes by one joint without changing the load.

**Keywords.** buckling, springs, hinges, Pell equation.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822620](https://doi.org/10.5281/zenodo.25822620). Preprint. CC BY 4.0.*

# A chain of rigid bars and rotational springs {#sec.chain}

Instead of a continuous elastic beam whose bending stiffness varies like the square of cross-sectional area [Kel60, TK62], consider a chain of $N \ge 3$ rigid unit-length bars joined by rotational springs with stiffnesses $k_0, k_1, \dots, k_{N-1} \ge 0$ drawn from a linear total stiffness budget $\sum_{j=0}^{N-1} k_j = 1$. If link $i$ makes a small angle $\theta_i$ with the vertical, keeping the top pin on the vertical axis requires $\sum_{i=1}^N \theta_i = 0$, and the critical buckling load $P_1(k)$ is the smallest Rayleigh quotient of the spring bending energy over all nonzero angle patterns satisfying that constraint.

The clamp fixes the support. A spring connects it to the first bar. Discrete link-spring models also occur in [KR07]. For every $N \ge 3$, one optimal design inserts a completely unstiffened hinge $k_{m^*}^* = 0$ at an integer joint index $m^*$ selected by $2n(n - 1) \le N(N + 1) \le 2n(n + 1)$ ($n = N - m^*$). On the lower stub ($0 \le j < m^*$) the optimal springs taper monotonically down to zero at the hinge, while above the hinge ($j > m^*$) they form a symmetric parabolic arch $k_{m^*+r}^* \propto r(n - r)/2$.

![Geometry of the discrete pinned-clamped column and the exact hinge-migration staircase. Panel (a) shows a chain of rigid links clamped at the base ($k_0$), pinned along the vertical load axis at the top, and split by a zero-stiffness internal hinge $k_{m^*}^* = 0$. Panel (b) plots the optimal hinge index $m^*(N)$ across $N \le 50$ alongside the continuum asymptote $(1 - 1/\sqrt{2})N$ and the Pell ties at $N = 3$ and $N = 20$.](figures/fig1_intro_hinge_staircase.pdf)

Figure 1 shows both the physical mechanism and the resulting integer staircase. As the number of links $N$ grows, the hinge steps upward at exact quadratic thresholds, approaching a constant fraction $1 - 1/\sqrt{2} \approx 29.3\%$ of the column height while the rescaled load $N^3 P_*(N)$ converges to $12 + 9\sqrt{2} \approx 24.728$.

# Pell-equation ties and bimodal buckling {#sec.ties}

Most column lengths $N$ have a unique minimizing hinge index $m^*$, except along an infinite sequence where $N(N+1) = 2n(n-1)$ produces an exact tie between $m$ and $m + 1$. Rewriting that identity gives $(2N+1)^2 - 2(2(N-m-1)+1)^2 = -1$, the classical negative Pell equation, whose first solutions occur at $N = 3, 20, 119, 696, 4059$. Along every tie, any blend assigning positive weight to both endpoint designs stays optimal with strictly positive springs everywhere, making the hinge optional at ties.

Spectrally, the smallest column $N = 3$ with base hinge $m^* = 0$ buckles in a single mode ($\lambda_1 = 1/2 < \lambda_2 = 3/2$). Once $m^* \ge 1$, however, the zero-stiffness internal hinge decouples relative rotation across joint $m^*$ while the top-pin constraint links the stub's tilt to the tail's average angle, forcing exact bimodal multiplicity two ($\lambda_1 = \lambda_2 = P_*(N)$) for these endpoint designs, including the other choice at $N=3$.

# Scope {#sec.scope}

The proof covers small angles and a fixed sum of spring constants. Changing the budget to material volume or allowing large rotations changes the problem.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Iraj Tadjbakhsh and Joseph B. Keller, whose continuum strongest-column formulation in *Strongest Columns and Isoperimetric Inequalities for Eigenvalues*, J. Appl. Mech. **29** [TK62], led us to the discrete linear-budget problem on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

For proofs and exact tables, see *Exact All-N Rational Hinge-Migration Staircase and Pell Tie Sequence in the Optimal Discrete Pinned-Clamped Euler Column*.

# References {#sec.refs .unnumbered}

**[Kel60]** J. B. Keller, *The shape of the strongest column*, Arch. Ration. Mech. Anal. **5** (1960), 275-285, doi:10.1007/BF00252909.

**[KR07]** S. Gopal Krishna and Y. M. Ram, *Discrete model analysis of optimal columns*, Int. J. Solids Struct. **44** (2007), no. 22-23, 7307-7322, doi:10.1016/j.ijsolstr.2007.04.010.

**[TK62]** I. Tadjbakhsh and J. B. Keller, *Strongest Columns and Isoperimetric Inequalities for Eigenvalues*, J. Appl. Mech. **29** (1962), no. 1, 159-164, doi:10.1115/1.3636448.
