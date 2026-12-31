---
title: "Exact All-N Rational Hinge-Migration Staircase and Pell Tie Sequence in the Optimal Discrete Pinned-Clamped Euler Column"
description: "We solve the optimal buckling-load problem for an N-link pinned-clamped discrete Euler column under a linear rotational-stiffness budget, proving an exact all-N rational hinge-migration staircase, a Pell-equation tie sequence, and a unimodal-to-bimodal dichotomy."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Optimal discrete pinned-clamped Euler column"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{theorem}{section}\numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We solve in closed rational form the optimal buckling-load maximization problem for an $N$-link ($N \ge 3$) pinned-clamped discrete rigid-bar Euler column with unit-length links under a unit linear rotational-stiffness budget $\sum_{j=0}^{N-1} k_j = 1$. Whereas classical continuum and discrete strongest-column formulations assume quadratic-area stiffness scaling $k_j \propto A_j^2$ under a total volume constraint $\sum A_j = 1$, the linear stiffness budget yields an exact all-$N$ rational optimum $P_*(N) = 1 / \min_{0 \le m \le N-2} B(N, m)$ governed by the pure integer inequality $2n(n-1) \le N(N+1) \le 2n(n+1)$ ($n = N - m^*$). Each optimum is attained by an explicit rational spring profile carrying a zero-stiffness hinge $k_{m^*}^* = 0$, with exact loads starting at $P_*(3) = 1/2$, $P_*(4) = 3/10$, $P_*(5) = 4/25$, and $P_*(6) = 5/56$. Adjacent hinge indices $m$ and $m+1$ tie if and only if $(2N+1)^2 - 2(2(N-m-1)+1)^2 = -1$, generating the negative Pell sequence $N \in \{3, 20, 119, 696, \dots\}$, along which convex mixtures keep $P_*(N)$ optimal without a zero-stiffness hinge. Buckling is strictly unimodal at $N=3, m^*=0$ and has exact bimodal multiplicity $2$ for every $m^* \ge 1$, converging to $m^*(N)/N \to 1 - 1/\sqrt{2}$ and $N^3 P_*(N) \to 12 + 9\sqrt{2}$. A square-root-free Cauchy-Schwarz proof is formalized without gaps in Lean 4 and cross-checked by an exact rational zero-libm C99 certifier.

**Keywords.** Euler column, strongest column, discrete buckling, eigenvalue optimization, Pell equation, bimodal buckling, hinge migration.

**MSC 2020.** 74K10 (primary); 49R05, 74P10, 11D09 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822620](https://doi.org/10.5281/zenodo.25822620). Preprint. CC BY 4.0.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Classical strongest columns versus linear stiffness budgets {#sec.background}

Keller [Kel60] and Tadjbakhsh and Keller [TK62] studied how a column's shape affects its critical load. For geometrically similar sections, bending stiffness scales as area squared, while volume integrates area itself. Cox and Overton [CO92] analyzed continuum optimization with multiple eigenvalues. Gopal Krishna and Ram [KR07] studied discrete link-spring models with an elastic end support and regular cross sections.

Here the resource is the sum of rotational spring constants. Each displacement gives a linear function of those constants. To bound the best achievable load, we construct one displacement that works for every allocation. Its successive angle changes have magnitude one except possibly at a single joint. Placing no stiffness at that joint makes the bound attainable. The condition that the remaining angle change have magnitude at most one selects the joint.

The searches of arXiv, OpenAlex, Crossref, Zenodo, GitHub and Hexagon on 30 December 2026 did not identify this integer selector or its tie sequence for the stated budget. The search did not cover MathSciNet or zbMATH and does not establish priority.

## Discrete rigid-bar model and main theorems {#sec.model}

Consider a planar column composed of $N \ge 3$ rigid bars of unit length connected in series from a clamped base at $(0,0)$ to a top pin constrained to slide along the vertical axis $x = 0$. Let $\theta = (\theta_1, \dots, \theta_N) \in \mathbb{R}^N$ denote the small deflection angles of the links measured from the vertical, and set $\theta_0 := 0$ as the clamped base reference. The clamp fixes the support angle. The first rod can rotate against the base spring, even freely when $k_0=0$. The horizontal displacement at the top pin is $\sum_{i=1}^N \sin\theta_i \approx \sum_{i=1}^N \theta_i$, so kinematic admissibility restricts $\theta$ to the $(N-1)$-dimensional hyperplane
$$V_N := \left\{\theta \in \mathbb{R}^N : \sum_{i=1}^N \theta_i = 0\right\}. \tag{1}$$
At joint $0$ (base) and internal joints $j \in \{1, \dots, N-1\}$, rotational springs of stiffness $k_j \ge 0$ resist relative rotations $\theta_{j+1} - \theta_j$ (with $\theta_1 - \theta_0 = \theta_1$ at the base). Under unit total stiffness budget
$$\mathcal{K}_N := \left\{k = (k_0, \dots, k_{N-1}) \in \mathbb{R}_{\ge 0}^N : \sum_{j=0}^{N-1} k_j = 1\right\}, \tag{2}$$
the second-order rotational potential energy is $\frac{1}{2} Q_k(\theta)$, where
$$Q_k(\theta) := k_0 \theta_1^2 + \sum_{j=1}^{N-1} k_j (\theta_{j+1} - \theta_j)^2 = \sum_{j=0}^{N-1} k_j (\theta_{j+1} - \theta_j)^2, \tag{3}$$
and the vertical shortening under axial load $P$ is $\frac{1}{2} \|\theta\|_2^2 = \frac{1}{2} \sum_{i=1}^N \theta_i^2$. Hence the critical buckling load of a design $k \in \mathcal{K}_N$ is the minimum Rayleigh quotient on $V_N$:
$$P_1(k) := \min_{\substack{\theta \in V_N \\ \|\theta\|_2 = 1}} Q_k(\theta) = \min_{\substack{\sum_{i=1}^N \theta_i = 0 \\ \|\theta\|_2 = 1}} \left(k_0 \theta_1^2 + \sum_{j=1}^{N-1} k_j (\theta_{j+1} - \theta_j)^2\right). \tag{4}$$

To state the exact solution, set $T := N(N+1)$, and for each integer hinge index $m \in \{0, 1, \dots, N-2\}$ define $n := N - m \ge 2$, the coupling ratio $t := \frac{m(m+1)}{2n}$, and the compliance $B$ by the following formula, valid also for the empty stub.
$$\begin{aligned}
B(N, 0) &:= \frac{N(N^2 - 1)}{12}, \\
B(N, m) &:= \frac{m(m+1)(2m+1)}{6} + \frac{m^2(m+1)^2}{4n} + \frac{n(n^2 - 1)}{12}.
\end{aligned} \tag{5}$$

```{=latex}
\begin{theorem}[Exact all-$N$ optimal buckling load and rational hinge-migration staircase]\label{thm.staircase}
For every integer $N \ge 3$, the optimal critical buckling load over the linear stiffness simplex $\mathcal{K}_N$ is
$$\max_{k \in \mathcal{K}_N} P_1(k) = P_*(N) := \frac{1}{\min_{0 \le m \le N - 2} B(N, m)}.$$
For every $0 \le m \le N - 3$, the forward compliance difference satisfies the exact algebraic identity
$$B(N, m + 1) - B(N, m) = \frac{T\bigl(T - 2n(n - 1)\bigr)}{4n(n - 1)} \qquad (T = N(N + 1),\; n = N - m).$$
Consequently, an index $m^* \in \{0, \dots, N - 2\}$ minimizes $B(N, m)$ if and only if $n = N - m^*$ satisfies the pure integer inequality
$$2n(n - 1) \le N(N + 1) \le 2n(n + 1).$$
For any such $m^*$, the maximum load $P_*(N)$ is attained by the explicit rational stiffness distribution
$$\begin{aligned}
k_j^* &= P_*(N) \sum_{i = j + 1}^{m^*} (i + t) \quad (0 \le j < m^*), \qquad k_{m^*}^* = 0, \\
k_{m^* + r}^* &= P_*(N)\,\frac{r(n - r)}{2} \quad (1 \le r \le n - 1),
\end{aligned}$$
where $t = \frac{m^*(m^* + 1)}{2n}$, carrying a zero-stiffness internal hinge $k_{m^*}^* = 0$ whenever $m^* \ge 1$ (and base hinge $k_0^* = 0$ at $m^* = 0$). In particular, for $N = 3, \dots, 10$, the exact optimal loads are $P_*(3) = 1/2$, $P_*(4) = 3/10$, $P_*(5) = 4/25$, $P_*(6) = 5/56$, $P_*(7) = 5/84$, $P_*(8) = 1/24$, $P_*(9) = 7/240$, and $P_*(10) = 7/330$.
\end{theorem}
```

<!-- statement
id: thm-staircase
label: PROVED
certificate: [results/verify.txt, results/c99_certify.txt]
-->

Notice that Theorem \ref{thm.staircase} exhibits an exact piecewise-constant migration of the optimal hinge index $m^*(N)$, jumping only when $N(N+1)$ crosses $2n(n-1)$. Because $2n(n-1)$ can equal $N(N+1)$ for specific integers $N$, ties occur on a sparse infinite Diophantine sequence. Our second main theorem characterizes these ties, the exact spectral multiplicity dichotomy, and the continuum asymptotics.

```{=latex}
\begin{theorem}[Pell-equation tie sequence, unimodal-to-bimodal dichotomy, and continuum limit]\label{thm.pell}
Let $N \ge 3$ and $k^*$ be an optimal spring distribution from Theorem~\ref{thm.staircase} associated with a minimizing hinge index $m^*$.
\begin{enumerate}[label=(\arabic*)]
\item \textbf{Pell tie sequence and optional hinges.} Adjacent hinge indices $m$ and $m + 1$ ($0 \le m \le N - 3$) tie with $B(N, m) = B(N, m + 1)$ if and only if $(N, n_{\mathrm{low}})$ with $n_{\mathrm{low}} := N - m - 1$ solves the negative Pell equation
$$(2N + 1)^2 - 2(2n_{\mathrm{low}} + 1)^2 = -1.$$
This generates the infinite sequence of tie column lengths $N \in \{3, 20, 119, 696, 4059, \dots\}$ with corresponding hinge pairs $m \in \{(0, 1), (5, 6), (34, 35), (203, 204), (1188, 1189), \dots\}$. At every tie, any convex mixture $k(s) = (1 - s) k^{(m)} + s k^{(m+1)}$ ($s \in [0, 1]$) of the two endpoint optima attains $P_1(k(s)) = P_*(N)$, and for $s \in (0, 1)$ every joint spring $k_j(s)$ is strictly positive, making the zero-stiffness hinge optional at ties.
\item \textbf{Unimodal-to-bimodal spectral dichotomy.} At $N = 3$ with $m^* = 0$ ($k^* = (0, 1/2, 1/2)$), the buckling spectrum on $V_3$ is strictly unimodal with eigenvalues $\lambda_1 = 1/2 < \lambda_2 = 3/2$. For every $N \ge 3$ and every optimal index $m^* \ge 1$ (as occurs for every minimizer when $N \ge 4$, and at the $m^* = 1$ branch of $N = 3$), the zero-stiffness internal hinge $k_{m^*}^* = 0$ splits the column into a stub and an affine tail whose zero-sum constraint couples two linearly independent modes at exact bimodal multiplicity two:
$$\lambda_1(k^*) = \lambda_2(k^*) = P_*(N) < \lambda_3(k^*) \qquad (\text{when } N \ge 4).$$
\item \textbf{Continuum limit.} As $N \to \infty$, the optimal hinge fraction and rescaled buckling load satisfy
$$\left|\frac{m^*(N)}{N} - \left(1 - \frac{1}{\sqrt{2}}\right)\right| \le \frac{2}{N} \xrightarrow[N \to \infty]{} 0, \qquad \lim_{N \to \infty} N^3 P_*(N) = 12 + 9\sqrt{2}.$$
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-pell
label: PROVED
certificate: [results/verify.txt, results/c99_certify.txt]
-->

The limits describe a sequence of discrete problems with unit links. They do not assert convergence of eigenfunctions. Figure 1 illustrates both the integer hinge staircase and the convergence of $N^3 P_*(N)$ to $12 + 9\sqrt{2}$.

![Exact integer hinge-migration staircase and convergence to the continuum limit. Panel (a) shows the upper optimal hinge index $m^*_{\max}(N)$ for $N = 3, \dots, 60$ together with the continuum ray $(1 - 1/\sqrt{2})N$ and the first two Pell-equation ties at $N = 3$ ($m \in \{0, 1\}$) and $N = 20$ ($m \in \{5, 6\}$). Panel (b) plots the rescaled optimal buckling load $N^3 P_*(N)$ for $N = 3, \dots, 120$, approaching $12 + 9\sqrt{2} \approx 24.728$ from below with exact rational markers at $N = 3, 8, 20$.](figures/fig1_staircase_and_load.pdf)

<!-- audio-description
The blue staircase tracks the rising straight line with two highlighted ties. On the right the scaled loads rise rapidly and then flatten below 24.728.
-->

In the remainder of this article, Section \ref{sec.compliance} establishes the discrete difference formula, integer selector inequality, and Pell tie equation; Section \ref{sec.optimality} gives the square-root-free upper and lower Rayleigh proofs; Section \ref{sec.spectrum} proves the unimodal-to-bimodal spectral dichotomy, convex tie mixtures, and continuum asymptotics; and Section \ref{sec.verification} documents the Lean 4 formalization, zero-libm C99 certifier, and Python verification suite.

# Compliance difference algebra and Pell tie sequence {#sec.compliance}

## Exact forward difference and unimodality {#sec.diff}

We begin by deriving the exact algebraic difference between consecutive values of the compliance $B(N, m)$ defined in (5). This single identity drives both the integer selector inequality and the Diophantine Pell classification of ties.

```{=latex}
\begin{lemma}[Exact compliance forward difference]\label{lem.diff}
For all integers $N \ge 3$ and $0 \le m \le N - 3$, put $n := N - m \ge 3$ and $T := N(N + 1)$. Then
$$B(N, m + 1) - B(N, m) = \frac{T\bigl(T - 2n(n - 1)\bigr)}{4n(n - 1)}.$$
\end{lemma}
```

<!-- statement
id: lem-diff
label: PROVED
certificate: [results/verify.txt, results/c99_certify.txt]
-->

*Proof.* Evaluate (5) at $m + 1$ (so $N - (m + 1) = n - 1 \ge 2$) and subtract (5) at $m$ term by term. First, the stub sum of squares increases by
$$\frac{(m+1)(m+2)(2m+3)}{6} - \frac{m(m+1)(2m+1)}{6} = (m + 1)^2.$$
Second, the tail centered-moment sum changes by
$$\frac{(n-1)\bigl((n-1)^2 - 1\bigr)}{12} - \frac{n(n^2 - 1)}{12} = \frac{(n^3 - 3n^2 + 2n) - (n^3 - n)}{12} = -\frac{n(n - 1)}{4}.$$
Third, the coupling fraction changes by
$$\frac{(m+1)^2(m+2)^2}{4(n-1)} - \frac{m^2(m+1)^2}{4n} = \frac{(m+1)^2\bigl(n(m+2)^2 - (n-1)m^2\bigr)}{4n(n-1)} = \frac{(m+1)^2\bigl(4n(m+1) + m^2\bigr)}{4n(n-1)}.$$
Putting all three contributions over the common denominator $4n(n - 1)$, the numerator is
$$\mathcal{N} := (m + 1)^2\bigl[4n(n - 1) + 4n(m + 1) + m^2\bigr] - n^2(n - 1)^2.$$
Since $m + n = N$, we have $4n(n - 1) + 4n(m + 1) = 4nN$ and $m = N - n$, so the bracketed factor simplifies to $4nN + (N - n)^2 = (N + n)^2$. Factoring the difference of squares with $m + 1 = N - n + 1$ gives
$$\mathcal{N} = \bigl[(N - n + 1)(N + n) - n(n - 1)\bigr]\bigl[(N - n + 1)(N + n) + n(n - 1)\bigr].$$
Expanding $(N - n + 1)(N + n) = N^2 + N - n^2 + n = T - n(n - 1)$, we obtain $\mathcal{N} = (T - 2n(n - 1))T$, proving the claimed identity. $\square$

We next deduce the pure integer characterization of all minimizing hinge indices $m^* \in \{0, \dots, N - 2\}$.

```{=latex}
\begin{proposition}[Discrete convexity and integer selector equivalence]\label{prop.selector}
Let $N \ge 3$ and $T = N(N + 1)$. Then $m \mapsto B(N, m)$ is discrete-convex on $\{0, \dots, N - 2\}$, and an index $m^* \in \{0, \dots, N - 2\}$ minimizes $B(N, m)$ if and only if $n = N - m^*$ satisfies
\begin{equation}\tag{6}
2n(n - 1) \le N(N + 1) \le 2n(n + 1).
\end{equation}
At least one such $m^*$ exists for every $N \ge 3$, and at most two consecutive indices $m$ and $m + 1$ can satisfy (6).
\end{proposition}
```

<!-- statement
id: prop-selector
label: PROVED
certificate: [results/verify.txt, results/c99_certify.txt]
-->

*Proof.* Set $f(n) := 2n(n - 1)$ for integers $n \ge 2$, which is strictly increasing since $f(n + 1) - f(n) = 4n > 0$. By Lemma \ref{lem.diff}, the difference $T^2/(4n(n-1))-T/2$ increases strictly as $m$ increases. At a minimum the left difference is nonpositive and the right difference nonnegative whenever defined. The missing endpoint inequalities follow from $T\le 2N(N+1)$ and $T\ge4$. In particular, $B(N, m + 1) - B(N, m)$ has the exact sign of $T - f(N - m)$, which strictly increases as $m$ increases (since $N - m$ decreases). Hence $B(N, m)$ decreases weakly up to the first index where $f(N - m) \le T$ and increases strictly after $f(N - m) < T$.

Because $f(2) = 4 \le 12 \le N(N+1) = T$ for all $N \ge 3$, the set of $m \in \{0, \dots, N - 2\}$ satisfying $f(N - m) \le T$ is nonempty; letting $m_0$ be its smallest element gives $2n(n - 1) \le T$ at $n = N - m_0$. If $m_0 = 0$, then $n = N$ satisfies $T = N(N+1) \le 2N(N+1)$ automatically; if $m_0 \ge 1$, minimality of $m_0$ implies $T < f(N - (m_0 - 1)) = 2(n+1)n$. Conversely, any $m \in \{0, \dots, N - 2\}$ satisfying (6) has $B(N, m) \le B(N, m')$ for all $m' \ge m$ (by $2n(n-1) \le T$) and for all $m' \le m$ (by $T \le 2n(n+1)$). Finally, if $m_1 < m_2$ both satisfy (6) with $n_1 = N - m_1$ and $n_2 = N - m_2 \le n_1 - 1$, then $2n_1(n_1 - 1) \le T \le 2n_2(n_2 + 1) \le 2(n_1 - 1)n_1$, forcing $n_2 = n_1 - 1$, $m_2 = m_1 + 1$, and equality throughout. $\square$

## Exact Pell-equation tie condition {#sec.pell}

From Lemma \ref{lem.diff} and Proposition \ref{prop.selector}, a tie $B(N, m) = B(N, m + 1)$ between two adjacent hinge indices $m$ and $m + 1$ ($0 \le m \le N - 3$) occurs if and only if $N(N+1) = 2n(n-1)$, where $n = N - m$. Writing $n_{\mathrm{low}} := N - m - 1 = n - 1$, we have $2n(n - 1) = 2(n_{\mathrm{low}} + 1)n_{\mathrm{low}}$. Multiplying by $4$ and adding $1$ to both sides yields
$$4N^2 + 4N + 1 = 8n_{\mathrm{low}}^2 + 8n_{\mathrm{low}} + 1 \iff (2N + 1)^2 - 2(2n_{\mathrm{low}} + 1)^2 = -1,$$
which is the negative Pell equation $X^2 - 2Y^2 = -1$ with odd positive solutions $X = 2N + 1$ and $Y = 2n_{\mathrm{low}} + 1$. Because the fundamental solution of $X^2 - 2Y^2 = -1$ is $(X_0, Y_0) = (1, 1)$ and the fundamental unit of $\mathbb{Z}[\sqrt{2}]$ of norm $+1$ is $3 + 2\sqrt{2}$, all solutions with $X > 1$ are generated by $X_r + Y_r\sqrt{2} = (1 + \sqrt{2})(3 + 2\sqrt{2})^r$ ($r \ge 1$), satisfying the linear recurrence $X_{r+1} = 6X_r - X_{r-1}$ and $Y_{r+1} = 6Y_r - Y_{r-1}$.

| $r$ | $X_r = 2N + 1$ | $Y_r = 2n_{\mathrm{low}} + 1$ | $N$ | Tied $(m, m+1)$ | $B(N, m)$ | $P_*(N)$ |
|:---:|:---:|:---:|:---:|:---:|---:|---:|
| $1$ | $7$ | $5$ | $3$ | $(0, 1)$ | $2$ | $1/2$ |
| $2$ | $41$ | $29$ | $20$ | $(5, 6)$ | $350$ | $1/350$ |
| $3$ | $239$ | $169$ | $119$ | $(34, 35)$ | $69020$ | $1/69020$ |
| $4$ | $1393$ | $985$ | $696$ | $(203, 204)$ | $13663988$ | $1/13663988$ |
| $5$ | $8119$ | $5741$ | $4059$ | $(1188, 1189)$ | $2705391150$ | $1/2705391150$ |

: First five terms of the exact Pell-equation tie sequence $(2N+1)^2 - 2(2n_{\mathrm{low}}+1)^2 = -1$, showing the tied adjacent hinge indices $(m, m+1)$, exact integer compliance $B(N, m)$, and optimal buckling load $P_*(N)$.

At a tie, (7) starts from zero at the support and has increments $+1$ or $-1$ throughout, since $d=1$ for the smaller index. Thus its squared norm $B$ is an integer. Table 2 lists the exact rational optimal hinge index, compliance, and critical buckling load for $N = 3, \dots, 12$.

| $N$ | $T$ | $m^*$ | $n$ | Selector bracket | $B(N, m^*)$ | $P_*(N)$ |
|:---:|:---:|:---:|:---:|:---:|---:|---:|
| $3$ | $12$ | $0, 1^*$ | $3, 2$ | $[12, 24]$ / $[4, 12]$ | $2$ | $1/2$ |
| $4$ | $20$ | $1$ | $3$ | $[12, 24]$ | $10/3$ | $3/10$ |
| $5$ | $30$ | $1$ | $4$ | $[24, 40]$ | $25/4$ | $4/25$ |
| $6$ | $42$ | $1$ | $5$ | $[40, 60]$ | $56/5$ | $5/56$ |
| $7$ | $56$ | $2$ | $5$ | $[40, 60]$ | $84/5$ | $5/84$ |
| $8$ | $72$ | $2$ | $6$ | $[60, 84]$ | $24$ | $1/24$ |
| $9$ | $90$ | $2$ | $7$ | $[84, 112]$ | $240/7$ | $7/240$ |
| $10$ | $110$ | $3$ | $7$ | $[84, 112]$ | $330/7$ | $7/330$ |
| $11$ | $132$ | $3$ | $8$ | $[112, 144]$ | $121/2$ | $2/121$ |
| $12$ | $156$ | $3$ | $9$ | $[144, 180]$ | $78$ | $1/78$ |

: Exact rational staircase values for $N = 3, \dots, 12$, giving $T = N(N+1)$, optimal hinge index $m^*$, tail length $n = N - m^*$, selector bracket $[2n(n-1), 2n(n+1)]$, compliance $B(N, m^*)$, and optimal load $P_*(N)$. The asterisk at $N = 3$ marks the first Pell tie, where $m^* = 0$ gives unimodal buckling ($k^* = (0, 1/2, 1/2)$) and $m^* = 1$ gives bimodal buckling ($k^* = (3/4, 0, 1/4)$).

At $N = 8$ ($m^* = 2, n = 6$), we have $2n^2 = 72 = N(N+1)$, which annihilates the hinge jump $d = (2n^2 - T)/(2n) = 0$ in the upper-bound test vector of Section \ref{sec.upper}; this zero-jump family recurs along the positive Pell sequence $(2N+1)^2 - 2(2n)^2 = 1$ at $N \in \{8, 49, 288, 1681, \dots\}$.

# Square-root-free global optimality proof {#sec.optimality}

In this section we prove Theorem \ref{thm.staircase} without taking a single square root, making the entire argument directly compatible with rational arithmetic and Lean 4 formalization.

## Universal upper bound via a rational test vector {#sec.upper}

Let $N \ge 3$, and let $m \in \{0, \dots, N - 2\}$ satisfy the selector inequality (6), with $n = N - m \ge 2$, $T = N(N + 1)$, and $t = \frac{m(m+1)}{2n}$. Define the unnormalized rational vector $\theta^{(m)} = (x_1, \dots, x_m, y_1, \dots, y_n) \in \mathbb{R}^N$ by
$$x_i := i \quad (1 \le i \le m), \qquad y_r := \frac{n + 1}{2} - r - t \quad (1 \le r \le n), \tag{7}$$
where the stub $(x_1, \dots, x_m)$ is empty when $m = 0$.

```{=latex}
\begin{lemma}[Upper-bound Rayleigh certificate]\label{lem.upper}
For any $N \ge 3$ and $m \in \{0, \dots, N - 2\}$ satisfying $2n(n-1) \le T \le 2n(n+1)$ ($n = N - m$), the vector $\theta^{(m)}$ defined by (7) satisfies:
\begin{enumerate}[label=(\arabic*)]
\item $\sum_{i=1}^N \theta_i^{(m)} = 0$ and $\|\theta^{(m)}\|_2^2 = B(N, m) > 0$;
\item $|\theta_1^{(m)}| \le 1$ and $|\theta_{j+1}^{(m)} - \theta_j^{(m)}| \le 1$ for every $1 \le j \le N - 1$, with the exact hinge increment $\theta_{m+1}^{(m)} - \theta_m^{(m)} = d := \frac{2n^2 - T}{2n}$ (interpreted as $\theta_1^{(0)}$ when $m = 0$);
\item Consequently, for every feasible stiffness distribution $k \in \mathcal{K}_N$, $P_1(k) \le \frac{Q_k(\theta^{(m)})}{\|\theta^{(m)}\|_2^2} \le \frac{1}{B(N, m)}$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-upper
label: PROVED
certificate: [results/verify.txt, results/c99_certify.txt]
-->

*Proof.* For (1), summing (7) gives $\sum_{i=1}^m i + \sum_{r=1}^n \bigl(\frac{n+1}{2} - r\bigr) - n t = \frac{m(m+1)}{2} + 0 - \frac{m(m+1)}{2} = 0$. Since $\frac{n+1}{2} - r$ has zero mean on $\{1, \dots, n\}$, its squared norm splits cleanly:
$$\|\theta^{(m)}\|_2^2 = \sum_{i=1}^m i^2 + \sum_{r=1}^n \left(\frac{n + 1}{2} - r\right)^2 + n t^2 = \frac{m(m+1)(2m+1)}{6} + \frac{n(n^2 - 1)}{12} + \frac{m^2(m+1)^2}{4n} = B(N, m),$$
which is strictly positive because $\frac{n(n^2 - 1)}{12} \ge \frac{1}{2}$ for $n \ge 2$.

For (2), every non-hinge increment has magnitude $1$: on the stub ($0 \le j < m$), $x_1 = 1$ and $x_{j+1} - x_j = 1$; on the tail ($1 \le r \le n - 1$), $y_{r+1} - y_r = -1$. At the hinge joint $j = m$ (with $x_0 := 0$ when $m = 0$), using $m = N - n$ we compute
$$y_1 - x_m = \frac{n + 1}{2} - 1 - \frac{m(m+1)}{2n} - m = \frac{n(n - 1) - (N - n)(N - n + 1) - 2n(N - n)}{2n} = \frac{2n^2 - N(N+1)}{2n} = \frac{2n^2 - T}{2n}.$$
Clearing the positive denominator $2n$, the bound $|d| \le 1$ is equivalent to $-2n \le 2n^2 - T \le 2n$, which rearranges identically to $2n(n - 1) \le T \le 2n(n + 1)$, the selector inequality (6).

For (3), since $\theta^{(m)} \in V_N \setminus \{0\}$ and $(\theta_{j+1}^{(m)} - \theta_j^{(m)})^2 \le 1$ for every $0 \le j \le N - 1$ (with $\theta_0^{(m)} := 0$), any $k \in \mathcal{K}_N$ satisfies $Q_k(\theta^{(m)}) \le \sum_{j=0}^{N-1} k_j \cdot 1 = 1$. Hence $P_1(k) \le Q_k(\theta^{(m)}) / \|\theta^{(m)}\|_2^2 \le 1 / B(N, m)$. $\square$

## Finite-sum Cauchy-Schwarz lower bound {#sec.lower}

We now show that the explicit rational spring vector $k^*$ defined in Theorem \ref{thm.staircase} is feasible in $\mathcal{K}_N$ and satisfies $P_1(k^*) \ge 1 / B(N, m^*)$, matching Lemma \ref{lem.upper}. Define the unnormalized weights $w_j := B(N, m) k_j^*$, namely
$$\begin{aligned}
w_j &:= \sum_{i = j + 1}^m (i + t) \quad (0 \le j < m), \qquad w_m := 0, \\
w_{m + r} &:= \frac{r(n - r)}{2} \quad (1 \le r \le n - 1).
\end{aligned} \tag{8}$$

```{=latex}
\begin{lemma}[Feasibility and finite-sum Cauchy-Schwarz lower bound]\label{lem.lower}
For every $N \ge 3$ and every $m \in \{0, \dots, N - 2\}$ (with $n = N - m$ and $t = \frac{m(m+1)}{2n}$):
\begin{enumerate}[label=(\arabic*)]
\item The weights (8) satisfy $w_j \ge 0$ for all $0 \le j \le N - 1$, $w_m = 0$, and $\sum_{j=0}^{N-1} w_j = B(N, m)$; hence $k^* = w / B(N, m) \in \mathcal{K}_N$ with $k_m^* = 0$.
\item For every $\theta \in V_N$,
$$\|\theta\|_2^2 \le \sum_{j=0}^{N-1} w_j (\theta_{j+1} - \theta_j)^2 \qquad (\theta_0 := 0),$$
and therefore $Q_{k^*}(\theta) \ge \frac{1}{B(N, m)} \|\theta\|_2^2$, proving $P_1(k^*) \ge \frac{1}{B(N, m)}$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-lower
label: PROVED
certificate: [results/verify.txt, results/c99_certify.txt]
-->

*Proof.* For (1), nonnegativity is immediate since $i \ge 1$, $t \ge 0$, and $r(n - r) > 0$ for $1 \le r \le n - 1$. Swapping the stub summation order gives
$$\sum_{j=0}^{m-1} w_j = \sum_{j=0}^{m-1} \sum_{i=j+1}^m (i + t) = \sum_{i=1}^m i(i + t) = \frac{m(m+1)(2m+1)}{6} + \frac{m^2(m+1)^2}{4n},$$
while on the tail we obtain
$$\sum_{r=1}^{n-1} \frac{r(n-r)}{2} = \frac{n}{2}\frac{(n-1)n}{2} - \frac{1}{2}\frac{(n-1)n(2n-1)}{6} = \frac{n(n^2 - 1)}{12}.$$
Summing both pieces yields $\sum_{j=0}^{N-1} w_j = B(N, m)$.

For (2), let $\theta = (x_1, \dots, x_m, y_1, \dots, y_n) \in V_N$ with $x_0 := 0$ and $\bar{y} := \frac{1}{n}\sum_{r=1}^n y_r$. Using the zero-sum constraint $\sum_{r=1}^n y_r = -\sum_{i=1}^m x_i$, we decompose the squared norm orthogonally into three nonnegative terms:
$$\|\theta\|_2^2 = \sum_{i=1}^m x_i^2 + n\bar{y}^2 + \sum_{r=1}^n (y_r - \bar{y})^2 = \sum_{i=1}^m x_i^2 + \frac{1}{n}\left(\sum_{i=1}^m x_i\right)^2 + \sum_{r=1}^n (y_r - \bar{y})^2. \tag{9}$$
We bound each of the three terms in (9) by elementary Cauchy-Schwarz inequalities on finite increments:

- *Stub diagonal sum:* Writing $x_i = \sum_{j=0}^{i-1} (x_{j+1} - x_j)$ and applying Cauchy-Schwarz gives $x_i^2 \le i \sum_{j=0}^{i-1} (x_{j+1} - x_j)^2$. Summing over $1 \le i \le m$ and interchanging the sums yields
$$\sum_{i=1}^m x_i^2 \le \sum_{j=0}^{m-1} \left(\sum_{i=j+1}^m i\right)(x_{j+1} - x_j)^2. \tag{10}$$
- *Stub-to-tail mean coupling:* Applying the positive-weight identity $\sum_{i,i'=1}^m \frac{(i' x_i - i x_{i'})^2}{i i'} \ge 0$ gives $\left(\sum_{i=1}^m x_i\right)^2 \le \left(\sum_{i=1}^m i\right)\sum_{i=1}^m \frac{x_i^2}{i} = \frac{m(m+1)}{2} \sum_{i=1}^m \frac{x_i^2}{i}$. Substituting $x_i^2 / i \le \sum_{j=0}^{i-1} (x_{j+1} - x_j)^2$ and dividing by $n$ produces
$$\frac{1}{n}\left(\sum_{i=1}^m x_i\right)^2 \le t \sum_{i=1}^m \sum_{j=0}^{i-1} (x_{j+1} - x_j)^2 = \sum_{j=0}^{m-1} \left(\sum_{i=j+1}^m t\right)(x_{j+1} - x_j)^2. \tag{11}$$
- *Tail variance sum:* By Lagrange's finite identity $\sum_{r=1}^n (y_r - \bar{y})^2 = \frac{1}{n}\sum_{1 \le a < b \le n} (y_b - y_a)^2$, telescoping $y_b - y_a = \sum_{r=a}^{b-1} (y_{r+1} - y_r)$, and applying Cauchy-Schwarz on $b - a$ terms gives
$$\sum_{r=1}^n (y_r - \bar{y})^2 \le \frac{1}{n}\sum_{1 \le a < b \le n} (b - a)\sum_{r=a}^{b-1} (y_{r+1} - y_r)^2 = \sum_{r=1}^{n-1} \left[\frac{1}{n}\sum_{a=1}^r \sum_{b=r+1}^n (b - a)\right] (y_{r+1} - y_r)^2.$$
Evaluating the bracketed inner sum directly gives
$$\frac{1}{n}\sum_{a=1}^r \sum_{b=r+1}^n (b - a) = \frac{r(n - r)}{n}\left(\frac{r + 1 + n}{2} - \frac{1 + r}{2}\right) = \frac{r(n - r)}{2} = w_{m+r}. \tag{12}$$

Adding (10), (11), and (12) yields $\|\theta\|_2^2 \le \sum_{j=0}^{N-1} w_j (\theta_{j+1} - \theta_j)^2$, matching (8) term by term with zero contribution from the hinge weight $w_m = 0$. Dividing by $B(N, m)$ completes the proof. $\square$

*Proof of Theorem \ref{thm.staircase}.* Combining Proposition \ref{prop.selector}, Lemma \ref{lem.upper}, and Lemma \ref{lem.lower} yields $P_*(N) \le P_1(k^*) \le \sup_{k \in \mathcal{K}_N} P_1(k) \le P_*(N)$ for every minimizing $m^*$ satisfying (6), so $P_1(k^*) = P_*(N)$ and the maximum over $\mathcal{K}_N$ is attained. Explicit evaluation of $1 / B(N, m^*)$ at $N = 3, \dots, 10$ produces the stated rational values. $\square$

Figure 2 displays the optimal spring budget $k_j^*$ and the pair of orthogonalized zero-sum eigenmodes at $N = 12, m^* = 3, P_*(12) = 1/78$, showing how the internal zero hinge $k_3^* = 0$ separates the decreasing stub springs from the symmetric parabolic arch $r(n-r)/2$ on the tail.

![Optimal spring stiffness allocation and bimodal eigenmodes for $N = 12$ ($m^* = 3$, $n = 9$, $P_*(12) = 1/78$). Panel (a) displays the monotonically decreasing stub springs ($j = 0, 1, 2$), the zero-stiffness internal hinge $k_3^* = 0$, and the symmetric parabolic tail arch ($j = 4, \dots, 11$). Panel (b) plots the normalized stub buckling mode $\hat{u}$ (linear on $1 \le i \le 3$, constant, with value $-2/3$ before normalization on $4 \le i \le 12$) and the independent affine tail mode $\hat{v}$ (zero on $1 \le i \le 3$, linear with zero mean on $4 \le i \le 12$).](figures/fig2_spring_profile_and_modes.pdf)

<!-- audio-description
Three declining bars precede an empty slot at joint three. Eight bars form a symmetric arch. One mode stays flat on the tail while the other vanishes on the stub.
-->

The two modes in Figure 2 are orthogonal because the second sums to zero on the tail, where the first is constant. We next show that they span the entire lowest eigenspace.

# Spectral multiplicity, tie mixtures, and continuum asymptotics {#sec.spectrum}

*Proof of Theorem \ref{thm.pell}.* The Pell recurrence was derived in Section \ref{sec.pell}. We turn to the equality cases, the mixtures and the limits.

## Unimodal vs. bimodal equality characterization {#sec.multiplicity}

Suppose $\theta = (x_1, \dots, x_m, y_1, \dots, y_n) \in V_N$ attains equality $Q_{k^*}(\theta) = P_*(N) \|\theta\|_2^2$ in Lemma \ref{lem.lower}. Then equality must hold simultaneously in (10), (11), and (12).

- *Case $m^* = 0$ ($N = 3$):* When $m^* = 0$, the stub is empty ($k_0^* = 0$, $k_1^* = k_2^* = 1/2$, $P_*(3) = 1/2$). In (12) for $a = 1, b = 3$, equality in Cauchy-Schwarz forces $y_2 - y_1 = y_3 - y_2$, so $y_r = \alpha + c_2 r$. The zero-sum constraint $y_1 + y_2 + y_3 = 0$ fixes $\alpha = -2c_2$, leaving a one-dimensional eigenspace spanned by $(-1, 0, 1)$. On the orthogonal complement in $V_3$, spanned by $(1, -2, 1)$, direct evaluation gives $Q_{k^*}(1, -2, 1) = \frac{1}{2}((-3)^2 + 3^2) = 9 = \frac{3}{2}\|(1, -2, 1)\|_2^2$, so $\lambda_1 = 1/2 < \lambda_2 = 3/2$. Notice from Table 2 that $2N(N-1) \le N(N+1)$ holds for $m = 0$ only when $N \le 3$, so $m^* = 0$ never occurs for any $N \ge 4$.
- *Case $m^* \ge 1$ ($N = 3$ upper branch, and all $N \ge 4$):* Equality in (10) at $i = m^*$ (or equality in (11) when $m^* \ge 2$) forces $x_{j+1} - x_j$ to be constant for $0 \le j < m^*$, so $x_i = c_1 i$ ($1 \le i \le m^*$) for some $c_1 \in \mathbb{R}$. Equality in (12) for $a = 1, b = n$ forces $y_{r+1} - y_r$ to be constant for $1 \le r \le n - 1$, so $y_r = \alpha + c_2 r$ ($1 \le r \le n$). Imposing the top-pin constraint $\sum_{i=1}^{m^*} c_1 i + \sum_{r=1}^n (\alpha + c_2 r) = 0$ uniquely fixes $\alpha = -c_2 \frac{n+1}{2} - c_1 t$, proving that every zero-sum eigenvector at eigenvalue $P_*(N)$ has the form $\theta = c_1 u + c_2 v$, where
$$u_i := \begin{cases} i, & 1 \le i \le m^*, \\ -t, & m^* < i \le N, \end{cases} \qquad v_i := \begin{cases} 0, & 1 \le i \le m^*, \\ (i - m^*) - \frac{n + 1}{2}, & m^* < i \le N. \end{cases} \tag{13}$$
Conversely, $u$ and $v$ lie in $V_N$, satisfy $Q_{k^*}(u) = P_*(N)\|u\|_2^2$ and $Q_{k^*}(v) = P_*(N)\|v\|_2^2$ (since $u$ has $\Delta u = 1$ on the stub and $0$ on the tail, while $v$ has $\Delta v = 0$ on the stub and $1$ on the tail, with $k_{m^*}^* = 0$), and are linearly independent because $u_1 = 1 \ne 0 = v_1$ while $v_{m^*+1} = (1 - n)/2 \ne 0$ for $n \ge 2$. Thus the eigenspace of $P_*(N)$ on $V_N$ has dimension *exactly* two whenever $m^* \ge 1$. (When $N \ge 4$, $\dim V_N = N - 1 \ge 3$, so $\lambda_1 = \lambda_2 = P_*(N) < \lambda_3$.)

## Convex mixtures at Pell ties and continuum asymptotics {#sec.asymptotics}

For any Pell tie $(N, m, m+1)$ from Section \ref{sec.pell}, both endpoint designs $k^{(m)}$ and $k^{(m+1)}$ belong to $\mathcal{K}_N$ and achieve $P_1(k^{(m)}) = P_1(k^{(m+1)}) = P_*(N)$. Because $P_1(k) = \min_{\theta \in V_N, \|\theta\|_2 = 1} Q_k(\theta)$ is the pointwise infimum of linear functionals of $k$, $P_1$ is concave on $\mathcal{K}_N$. Hence for every $s \in [0, 1]$, the convex mixture $k(s) := (1 - s) k^{(m)} + s k^{(m+1)} \in \mathcal{K}_N$ satisfies $P_1(k(s)) \ge (1 - s) P_1(k^{(m)}) + s P_1(k^{(m+1)}) = P_*(N)$, while Theorem \ref{thm.staircase} gives $P_1(k(s)) \le P_*(N)$. Thus $P_1(k(s)) = P_*(N)$ for all $s \in [0, 1]$. Moreover, at $s \in (0, 1)$, $k_m(s) = s k_m^{(m+1)} > 0$ and $k_{m+1}(s) = (1 - s) k_{m+1}^{(m)} > 0$, while every other joint is already strictly positive in both endpoints; hence $k_j(s) > 0$ for all $0 \le j \le N - 1$, demonstrating that the internal zero-stiffness hinge is optional along the tie segment.

Finally, we derive the exact continuum asymptotics of Theorem \ref{thm.pell}(3). From the selector inequality $2n(n - 1) \le N(N + 1) \le 2n(n + 1)$ ($n = N - m^*$), completing squares gives
$$(2n - 1)^2 = 4n(n - 1) + 1 \le 2N(N + 1) + 1 < 2(N + 1)^2 \implies 2n - 1 < \sqrt{2}(N + 1),$$
and similarly $(2n + 1)^2 = 4n(n + 1) + 1 \ge 2N(N + 1) + 1 > 2N^2$, which gives $2n + 1 > \sqrt{2} N$.
Rearranging $m^* = N - n$ yields $\left|\frac{m^*(N)}{N} - \left(1 - \frac{1}{\sqrt{2}}\right)\right| \le \frac{2}{N} \to 0$ as $N \to \infty$, and $n/N \to 1/\sqrt{2}$. Dividing (5) by $N^3$ and substituting $m^*/N \to \alpha := 1 - 1/\sqrt{2}$ and $n/N \to \beta := 1/\sqrt{2}$ gives
$$\lim_{N \to \infty} \frac{B(N, m^*)}{N^3} = \frac{\alpha^3}{3} + \frac{\alpha^4}{4\beta} + \frac{\beta^3}{12} = \frac{1}{12\beta}\left[4\alpha^3\beta + 3\alpha^4 + \beta^4\right] = \frac{3\sqrt{2} - 4}{6} = \frac{1}{12 + 9\sqrt{2}},$$
after simplifying $(1 - 1/\sqrt{2})^3$ and $(1/\sqrt{2})^4 = 1/4$. Inverting yields $\lim_{N \to \infty} N^3 P_*(N) = 12 + 9\sqrt{2} \approx 24.7279220614$, completing the proof of Theorem \ref{thm.pell}.

The lowest eigenvalue is simple inside the tie segment. Equality for a strict mixture requires equality at both endpoints, since each quadratic form dominates the same lower bound. For $m=0$ the first endpoint already has a one-dimensional equality space. Otherwise write the common vector as $a u+b v$ for the smaller index. The longer stub requires $\theta_{m+1}=(m+1)a$, so $-ta+(1-n)b/2=(m+1)a$. This fixes $b$ given $a$. Existence follows from optimality. Figure 3 illustrates this distinction.

![Spectral multiplicity and Pell-tie convex mixtures. Panel (a) shows the first three normalized buckling eigenvalues $\lambda_r / P_*(N)$ for $N = 3, \dots, 25$, contrasting unimodality at $N = 3, m^* = 0$ ($\lambda_2 / \lambda_1 = 3$) against exact bimodal multiplicity two ($\lambda_1 = \lambda_2 = P_*(N)$) and $\lambda_3 = 3 P_*(N)$ to plotting precision for $4\le N\le25$ on the larger-index branch. Panel (b) plots $\lambda_r(s) / P_*(20)$ along the convex mixture $k(s) = (1 - s) k^{(5)} + s k^{(6)}$ at the Pell tie $N = 20$, where $\lambda_1(s) \equiv P_*(20)$ stays constant across $[0, 1]$ while $\lambda_2(s) > \lambda_1(s)$ on the open hinge-free interior $(0, 1)$.](figures/fig3_spectrum_and_pell_ties.pdf)

<!-- audio-description
The first two curves coincide from four links onward. At twenty links the first normalized load remains at one across the mixture, while the second rises above it and returns to one.
-->

Figure 3 separates two questions. The best load stays fixed along the segment, but the number of independent modes attaining it changes at the endpoints.

# Formal verification and numerical certificates {#sec.verification}

The formal argument proves the variational bounds. The converse selector implication, Pell enumeration, exact upper bound on eigenspace dimension for positive $m$, mixture analysis and load limit are proved above in prose. The numerical checks cover finite samples.

First, the standalone Lean 4 project in `lean/` builds on Mathlib v4.36.0 with no proof gaps in the library, zero `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `lean/AxiomAudit.lean`, `lake env leanchecker` across all five proof modules, and the separate statement template (with twelve placeholders outside the proof library) `lean/Challenge.lean`. It formalizes the compliance difference identity, the Pell tie equivalence, selector existence and global compliance minimization, the exact small-$N$ values, the upper-bound Rayleigh test vector, feasibility of $k^*$, the Cauchy-Schwarz lower bound, global optimality for all $N \ge 3$, unimodality at $N=3, m^*=0$, bimodal eigenmode attainment for $m^* \ge 1$, and the continuum hinge-ratio bound.

Second, the zero-libm ISO C99 certifier in `code/certify_euler_column.c` uses checked 64-bit integer and reduced-fraction arithmetic with 128-bit unsigned cross-multiplication (no floating-point arithmetic, no `libm`, and zero FMA instructions), running cleanly under `-O0`, `-O2`, and `-fsanitize=undefined,address` with byte-identical outputs across $N = 3, \dots, 50$ and Pell ties $N \in \{3, 20, 119, 696\}$, plus a `--selftest` suite rejecting four sabotaged mutants.

Third, `code/verify.py` and `code/verify_boundary_scan.py` run exact `fractions.Fraction`, 40-digit `mpmath`, and `numpy.linalg.eigvalsh` checks across $N = 3, \dots, 250$, verifying $3000$ random feasible designs in $\mathcal{K}_N$ with zero violations, confirming bimodal multiplicity $2$ for $N = 4, \dots, 60$, and scanning the $N = 2$ boundary, transition jumps up to $N = 1000$, Pell ties up to $N = 4059$, and zero-jump cases $N \in \{8, 49, 288, 1681\}$.

# Concluding remarks {#sec.concluding}

The linear rotational-stiffness budget $\sum_{j=0}^{N-1} k_j = 1$ converts the discrete pinned-clamped strongest-column problem into an exact rational variational law valid for every finite link count $N \ge 3$. The compliance $B(N, m)$ is minimized precisely when $n = N - m^*$ satisfies the integer bracket $2n(n-1) \le N(N+1) \le 2n(n+1)$, yielding rational spring allocations with an internal zero-stiffness hinge for all $m^* \ge 1$, exact bimodal buckling multiplicity two, and an infinite Pell-equation sequence of hinge-optional ties. Nonlinear area-squared stiffness laws $k_j \propto A_j^2$, non-pinned boundary conditions, and large-deflection post-buckling equilibria lie outside the scope of this work.

# Code and data {#sec.code}

The proofs, certifier, verification scripts, figure generators and outputs accompany this manuscript. The code and data are archived at https://github.com/mik-tf/discrete-euler-column-hinge-staircase (DOI: 10.5281/zenodo.25822620).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Iraj Tadjbakhsh and Joseph B. Keller, whose continuum strongest-column formulation in *Strongest Columns and Isoperimetric Inequalities for Eigenvalues*, J. Appl. Mech. **29** [TK62], led us to the discrete linear-budget problem on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google), ChatGPT (OpenAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[CO92]** S. J. Cox and M. L. Overton, *On the Optimal Design of Columns Against Buckling*, SIAM J. Math. Anal. **23** (1992), no. 2, 287-325, doi:10.1137/0523015.

- **[Kel60]** J. B. Keller, *The shape of the strongest column*, Arch. Ration. Mech. Anal. **5** (1960), 275-285, doi:10.1007/BF00252909.

- **[KR07]** S. Gopal Krishna and Y. M. Ram, *Discrete model analysis of optimal columns*, Int. J. Solids Struct. **44** (2007), no. 22-23, 7307-7322, doi:10.1016/j.ijsolstr.2007.04.010.

- **[TK62]** I. Tadjbakhsh and J. B. Keller, *Strongest Columns and Isoperimetric Inequalities for Eigenvalues*, J. Appl. Mech. **29** (1962), no. 1, 159-164, doi:10.1115/1.3636448.
