---
title: "Exact Resistance Diameter Minimax and Phase Transition for Even Parallel Paths (Theta Graphs) Under a Unit Conductance Budget"
description: "We determine the exact minimum resistance diameter of any generalized Theta graph with even branch lengths under a unit conductance budget. The solution exhibits a continuous first-derivative phase transition with a second-derivative jump across the Pythagorean hypersurface between balanced and dominant-branch regimes, and fails strictly for odd lengths."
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
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Resistance diameter minimax for Theta graphs"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $G = \Theta(L_1, \dots, L_k)$ ($k \ge 3$) be a generalized Theta graph consisting of $k$ internally disjoint paths of even positive edge lengths $L_1 \ge L_2 \ge \dots \ge L_k \ge 2$ joining two common poles $s$ and $t$. Set $A := L_1$, $B := (\sum_{i=2}^k L_i^2)^{1/2}$, and $S := A^2 + B^2$. Over all positive edge-conductance allocations $c : E \to (0,\infty)$ satisfying $\sum_{e \in E} c_e = 1$, we determine the exact minimax resistance diameter $\min_c \max_{u,v \in V} R_{\mathrm{eff}}(u, v; c)$. When $A \le B$, the minimum is $S/2$; when $A \ge B$, the minimum is $(A+B)^2/4$. At the Pythagorean hypersurface $A = B$, the two regimes meet with continuous value and continuous first derivative in $A$, while the second derivative jumps from $1$ to $1/2$. In both regimes the optimal branch conductance budgets $(b_1, \dots, b_k)$ are strictly unique, and every minimizer belongs to a one-parameter half-uniform pole-tilt family sharing those budgets, with uniform conductance along every branch as the unique pole-symmetric minimizer and unique minimizer of pole-to-pole resistance among optimal allocations. The proof pairs a Rayleigh-Dirichlet lower bound via hop-linear test tents with an exact Kirchhoff effective-resistance identity and strict concavity analysis for uniform branches. An explicit calculation on $\Theta(3,3,3)$ shows that evenness is necessary: without branch midpoints, uniform conductance achieves $13 < 27/2 = S/2$ and non-uniform weights lower the diameter further to $5170/399$.

**Keywords.** Effective resistance, resistance diameter, minimax network design, Theta graphs, phase transition, Dirichlet principle.

**MSC 2020.** 05C50 (primary); 05C12, 90C47, 94C15 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837463](https://doi.org/10.5281/zenodo.25837463). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The resistance-diameter minimization problem {#sec.problem}

For a finite connected undirected graph $G = (V, E)$ equipped with positive edge conductances $c : E \to (0, \infty)$, the effective resistance $R_{\mathrm{eff}}(u, u; c) := 0$ and for distinct vertices $u \ne v$, $R_{\mathrm{eff}}(u, v; c)$ is the potential difference between $u$ and $v$ when a unit current is injected at $u$ and extracted at $v$ [DS84; KR93; Tet91]. Equivalently, by the Dirichlet variational principle, for distinct $u \ne v$,
$$R_{\mathrm{eff}}(u, v; c) = \sup_{\substack{\phi : V \to \mathbb{R} \\ \phi(u) \ne \phi(v)}} \frac{(\phi(u) - \phi(v))^2}{\mathcal{E}_c(\phi)}, \qquad \mathcal{E}_c(\phi) := \sum_{\{x, y\} \in E} c_{xy} (\phi(x) - \phi(y))^2. \tag{1}$$
Much of the network optimization literature focuses on minimizing the total effective resistance (the Kirchhoff index) $\sum_{u < v} R_{\mathrm{eff}}(u, v; c)$ under a linear conductance budget $\sum_{e \in E} c_e = 1$ [GBS08; ESVK11]. Ghosh, Boyd, and Saberi [GBS08, p. 65] explicitly formulate the worst-case minimax counterpart, minimizing the resistance diameter
$$\mathrm{diam}_R(G, c) := \max_{u, v \in V} R_{\mathrm{eff}}(u, v; c) \tag{2}$$
subject to $\sum_{e \in E} c_e = 1$ and $c_e > 0$, as a convex semidefinite program; explicit closed-form solutions across general graph families are unavailable in that SDP treatment [GBS08], and here we obtain the exact closed-form solution for all even Theta graphs.

In this paper we solve (2) completely in closed form for all generalized Theta graphs $G = \Theta(L_1, \dots, L_k)$ ($k \ge 3$) whose branch lengths $L_1 \ge L_2 \ge \dots \ge L_k \ge 2$ are even positive integers. Theta graphs are the simplest multi-path two-terminal networks beyond single paths and single cycles, and they already exhibit a sharp two-regime phase transition governed by the Euclidean norm of the shorter branches.

## Notation and main results {#sec.results}

Let $G = \Theta(L_1, \dots, L_k)$ have poles $s$ and $t$ joined by $k \ge 3$ internally disjoint paths (branches) $B_1, \dots, B_k$, where $B_i$ has $L_i$ edges and $L_i - 1$ internal vertices $v_{i,1}, \dots, v_{i, L_i - 1}$, with $v_{i,0} = s$ and $v_{i, L_i} = t$. We assume each $L_i$ is even and write $M_i := L_i / 2 \ge 1$, so every branch $B_i$ possesses a midpoint vertex $m_i := v_{i, M_i}$. Edge $e_{i,r} := \{v_{i,r-1}, v_{i,r}\}$ ($1 \le r \le L_i$) carries conductance $c_{i,r} > 0$, and the branch budget is $b_i := \sum_{r=1}^{L_i} c_{i,r} > 0$, so $\sum_{i=1}^k b_i = 1$.

Define the longest branch length $A$, the root-sum-square length $B$ of the remaining branches, and the total squared length $S$ by
$$A := L_1, \qquad B := \left(\sum_{i=2}^k L_i^2\right)^{1/2}, \qquad S := A^2 + B^2 = \sum_{i=1}^k L_i^2. \tag{3}$$
The sign of $A - B$ partitions all even Theta graphs into a balanced regime ($A \le B$, equivalently $L_1^2 \le \sum_{i=2}^k L_i^2$) and a dominant-branch regime ($A \ge B$, equivalently $L_1^2 \ge \sum_{i=2}^k L_i^2$).

```{=latex}
\begin{theorem}[Minimax resistance diameter and phase transition]\label{thm:main}
```

Let $G = \Theta(L_1, \dots, L_k)$ with $k \ge 3$ and even integers $L_1 \ge L_2 \ge \dots \ge L_k \ge 2$. Let $D(G) := \inf \{\mathrm{diam}_R(G, c) : c \in (0, \infty)^E,\, \sum_{e \in E} c_e = 1\}$.

1. **(Balanced regime, $A \le B$.)** One has $D(G) = S / 2$, uniquely achieved at the branch budgets
   $$b_i^* = \frac{L_i^2}{S} \qquad (i = 1, \dots, k).$$
2. **(Dominant-branch regime, $A \ge B$.)** One has $D(G) = (A + B)^2 / 4$, uniquely achieved at the branch budgets
   $$b_1^* = \frac{A}{A + B}, \qquad b_i^* = \frac{L_i^2}{B(A + B)} \qquad (i = 2, \dots, k).$$
3. **(Classification of optimal allocations.)** In both regimes, the minimum $D(G)$ is attained. An allocation $c$ with $\sum_{e \in E} c_e = 1$ attains $\mathrm{diam}_R(G, c) = D(G)$ if and only if it has branch budgets $b_i = b_i^*$ for every $i = 1, \dots, k$ and is half-uniform with a single common pole tilt $\eta \in [-\eta_{\max}, \eta_{\max}]$:
   $$c_{i, r} = \begin{cases} (1 + \eta)\,\dfrac{b_i^*}{L_i}, & 1 \le r \le L_i / 2, \\[8pt] (1 - \eta)\,\dfrac{b_i^*}{L_i}, & L_i / 2 < r \le L_i, \end{cases}$$
   for a graph-dependent threshold $\eta_{\max}(L_1, \dots, L_k) \in (0, 1)$. In particular, the uniform-per-branch allocation ($\eta = 0$, $c_{i,r} = b_i^* / L_i$) is the unique pole-symmetric ($s \leftrightarrow t$ invariant) minimizer and the unique minimizer of $R_{\mathrm{eff}}(s, t; c)$ among all diameter minimizers.
4. **(Phase transition.)** Across the Pythagorean hypersurface $A = B$, the two formulas agree ($S/2 = A^2 = (A+B)^2/4$) and the two budget recipes coincide ($L_1^2/S = 1/2 = A/(A+B)$). Treating $A$ as a continuous variable at fixed $B > 0$, the minimax curve $D(A, B)$ is $C^1$ at $A = B$ with $\partial_A D(B^-, B) = \partial_A D(B^+, B) = B$, while $\partial_A^2 D$ jumps from $1$ on $A < B$ to $1/2$ on $A > B$, and $\partial_A b_1^*$ jumps from $1/(2B)$ to $1/(4B)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
-->

Figure 1 displays both the continuous $C^1$ minimax curve (with the naive continuation of the balanced formula overshooting $(A+B)^2/4$ for $A > B$) and the accompanying slope kink in the optimal branch-1 budget $b_1^*$.

![Two-regime resistance diameter minimax and phase transition across the Pythagorean boundary $A = B$. Left: normalized minimax diameter $D(A, B)/B^2$ versus $A/B$, with discrete even Theta graphs on the curve and the Pythagorean triple $(10, 8, 6)$ at $A/B = 1$. Right: optimal branch-1 budget $b_1^*$ and complementary budget $1 - b_1^*$ versus $A/B$, showing the slope kink from $1/2$ to $1/4$ in $A/B$ (corresponding to $\partial_A b_1^*$ jumping from $1/(2B)$ to $1/(4B)$ at fixed $B$).](figures/fig1_phase_transition.png){width=98%}

<!-- audio-description
Figure 1 has two panels. Panel (a) plots normalized minimax diameter D(A,B)/B^2 against A/B from 0.25 to 2.2. For A/B <= 1, the solid blue balanced curve (A^2+B^2)/(2B^2) increases smoothly to 1.0 at the black diamond labeled (10,8,6) boundary; for A/B > 1, the solid orange dominant curve (A+B)^2/(4B^2) lies strictly below the dashed blue naive continuation of the balanced formula. Panel (b) plots optimal conductance budgets b_1 and 1 - b_1 against A/B, crossing at (1.0, 0.5) with a visible slope kink in b_1 from 1/2 to 1/4 in A/B (1/(2B) to 1/(4B) in A).
-->

The proof of Theorem \ref{thm:main} rests on two complementary mechanisms: a hop-linear Dirichlet test tent linking branch midpoints (Theorem \ref{thm:mechanism}, part 1) and an exact Kirchhoff formula for uniform-branch effective resistances (Theorem \ref{thm:mechanism}, part 2).

```{=latex}
\begin{theorem}[Tent lower bound and uniform-branch resistance identity]\label{thm:mechanism}
```

Let $G = \Theta(L_1, \dots, L_k)$ ($k \ge 3$) have even branch lengths $L_i \ge 2$ and positive conductances $c_{i,r} > 0$ with branch budgets $b_i = \sum_{r=1}^{L_i} c_{i,r}$ and effective branch-resistance parameters $T_i := L_i^2 / b_i$.

1. **(Dirichlet tent lower bound and rigidity.)** For any pair of distinct branches $i \ne j$, the midpoint vertices $m_i$ and $m_j$ satisfy
   $$R_{\mathrm{eff}}(m_i, m_j; c) \ge \frac{T_i + T_j}{4}.$$
   Equality holds if and only if branches $i$ and $j$ are both half-uniform with a shared pole tilt $\eta_{ij} \in (-1, 1)$, namely $c_{\ell, r} = (1 + \eta_{ij}) b_\ell / L_\ell$ for $1 \le r \le L_\ell / 2$ and $c_{\ell, r} = (1 - \eta_{ij}) b_\ell / L_\ell$ for $L_\ell / 2 < r \le L_\ell$, for both $\ell \in \{i, j\}$.
2. **(Uniform-branch resistance formula.)** Suppose $c_{i,r} = b_i / L_i$ is uniform on every branch $i$, so branch $i$ has total resistance $T_i$ and total parallel resistance $H := (\sum_{\ell=1}^k 1/T_\ell)^{-1}$. For vertices at fractional positions $x = r_1 / L_i \in [0, 1]$ and $y = r_2 / L_j \in [0, 1]$,
   $$R_{\mathrm{eff}}((i, x), (j, y); c) = \begin{cases} T_i x(1 - x) + T_j y(1 - y) + H(x - y)^2, & i \ne j, \\[4pt] T_i d(1 - d) + H d^2, & i = j,\ d = |x - y|. \end{cases}$$
   Consequently, $R_{\mathrm{eff}}((i, x), (j, y); c) \le (T_i + T_j)/4$ for $i \ne j$ with equality if and only if $x = y = 1/2$, while for $i = j$ one has $R_{\mathrm{eff}}((i, x), (i, y); c) \le (T_i + Q_i)/4 < \max_{\ell \ne i} (T_i + T_\ell)/4$, where $Q_i := (\sum_{\ell \ne i} 1/T_\ell)^{-1}$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.mechanism
label: PROVED
-->

To see why evenness of every branch length is essential, consider the simplest odd Theta graph $\Theta(3, 3, 3)$, where $S = 27$ gives $S/2 = 13.5$ despite the absence of midpoint vertices.

```{=latex}
\begin{proposition}[Strict drop below $S/2$ for odd branch lengths]\label{prop:odd}
```

On $G = \Theta(3, 3, 3)$, one has $S / 2 = 27 / 2 = 13.5$, whereas the uniform conductance allocation $c_e = 1/9$ attains $\mathrm{diam}_R(\Theta(3, 3, 3), 1/9) = 13 < S/2$. Moreover, uniform conductance is not optimal: assigning conductance $7/60$ to each edge incident to $s$ or $t$ and $1/10$ to each middle edge yields $\mathrm{diam}_R(\Theta(3, 3, 3), c) = 5170 / 399 \approx 12.9574 < 13$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.odd
label: PROVED
-->

On $\Theta(3, 3, 3)$, internal vertices sit at coordinates $1/3$ and $2/3$ rather than $1/2$, creating a gap between same-side pairs and opposite-side pairs that non-uniform weights can exploit; this single counterexample shows that the even-length hypothesis in Theorem \ref{thm:main} cannot be dropped for arbitrary branch lengths.

# Proof of the lower and upper mechanism {#sec.mechanism}

## Hop-linear Dirichlet tents and rigidity {#sec.tent}

We first prove part 1 of Theorem \ref{thm:mechanism}. Fix distinct branches $i \ne j$ and any positive allocation $c : E \to (0, \infty)$ with branch budgets $b_\ell = \sum_{r=1}^{L_\ell} c_{\ell, r}$ and $T_\ell = L_\ell^2 / b_\ell$. Because $L_i = 2 M_i$ and $L_j = 2 M_j$ are even, we define the hop-linear test potential $\phi : V \to \mathbb{R}$ by $\phi(s) = \phi(t) = 0$, $\phi(v_{\ell, r}) = 0$ on all branches $\ell \notin \{i, j\}$, and
$$\phi(v_{i, r}) = \begin{cases} T_i \dfrac{r}{M_i}, & 0 \le r \le M_i, \\[6pt] T_i \dfrac{L_i - r}{M_i}, & M_i \le r \le L_i, \end{cases} \qquad \phi(v_{j, r}) = \begin{cases} -T_j \dfrac{r}{M_j}, & 0 \le r \le M_j, \\[6pt] -T_j \dfrac{L_j - r}{M_j}, & M_j \le r \le L_j. \end{cases} \tag{4}$$
On branch $i$, every edge difference has magnitude $|\phi(v_{i, r}) - \phi(v_{i, r-1})| = T_i / M_i = 2 T_i / L_i$. Summing over $r = 1, \dots, L_i$ gives branch-$i$ Dirichlet energy $\sum_{r=1}^{L_i} c_{i,r} (2 T_i / L_i)^2 = b_i (4 L_i^2 / b_i^2) = 4 T_i$. The same calculation on branch $j$ gives $4 T_j$, while every edge on branches $\ell \notin \{i, j\}$ has zero potential difference. Hence
$$\mathcal{E}_c(\phi) = 4(T_i + T_j), \qquad \phi(m_i) - \phi(m_j) = T_i + T_j. \tag{5}$$
Substituting (4) and (5) into the Dirichlet variational formula (1) yields
$$R_{\mathrm{eff}}(m_i, m_j; c) \ge \frac{(\phi(m_i) - \phi(m_j))^2}{\mathcal{E}_c(\phi)} = \frac{(T_i + T_j)^2}{4(T_i + T_j)} = \frac{T_i + T_j}{4}. \tag{6}$$
Figure 2 illustrates the network geometry and the opposite triangular test tents on $\Theta(4, 2, 2)$.

![Network layout and hop-linear test tent on $\Theta(4, 2, 2)$. Left: poles $s, t$, branch midpoints $m_1, m_2, m_3$, and optimal conductances in the dominant regime. Right: normalized hop-linear test potential $\phi / (T_1 + T_2)$ vanishing at $s$ ($x=0$) and $t$ ($x=1$) and attaining $+T_1 / (T_1 + T_2)$ at $m_1$ and $-T_2 / (T_1 + T_2)$ at $m_2$.](figures/fig2_theta_geometry_and_tent.png){width=98%}

<!-- audio-description
Figure 2 has two panels. Panel (a) shows the Theta(4,2,2) graph between square poles s and t: branch B_1 (orange, 4 edges) curves above with midpoint m_1 and two non-midpoint internal vertices; branch B_2 (blue, 2 edges) runs horizontally through m_2; branch B_3 (blue, 2 edges) runs below through m_3. Panel (b) plots the normalized tent potential on B_1 (solid orange triangle peaking above 0.5 at x = 0.5) and on B_2 (dashed blue inverted triangle reaching below -0.4 at x = 0.5), separated by a dotted vertical segment labeled jump = 1.
-->

To establish the rigidity characterization in part 1, note that on a finite connected network with positive conductances, the minimizer of $\mathcal{E}_c(\psi)$ subject to $\psi(m_i) = T_i$ and $\psi(m_j) = -T_j$ is unique and is characterized by Kirchhoff's current law at every vertex in $V \setminus \{m_i, m_j\}$ [DS84]. Therefore equality holds in (6) if and only if $\phi$ satisfies Kirchhoff's law at every vertex $v \notin \{m_i, m_j\}$:

1. At every internal vertex $v_{i, r}$ with $1 \le r < M_i$, the potential jumps $\phi(v_{i,r}) - \phi(v_{i,r-1})$ and $\phi(v_{i,r+1}) - \phi(v_{i,r})$ are both equal to $2 T_i / L_i > 0$, so current balance forces $c_{i, r} = c_{i, r+1}$. Thus $c_{i, r} = c_{i, -}$ is constant on $1 \le r \le M_i$, and similarly $c_{i, r} = c_{i, +}$ is constant on $M_i < r \le L_i$, and the same holds for $c_{j, -}$ and $c_{j, +}$ on branch $j$.
2. At pole $s$, $\phi(s) = 0$ and $\phi(v_{\ell, 1}) = 0$ for every $\ell \notin \{i, j\}$. Kirchhoff balance at $s$ therefore reads $c_{i, -} (2 T_i / L_i) - c_{j, -} (2 T_j / L_j) = 0$, while balance at $t$ reads $c_{i, +} (2 T_i / L_i) - c_{j, +} (2 T_j / L_j) = 0$.

Since $b_\ell = M_\ell (c_{\ell, -} + c_{\ell, +}) = (L_\ell / 2)(c_{\ell, -} + c_{\ell, +})$, we have $T_\ell / L_\ell = L_\ell / b_\ell = 2 / (c_{\ell, -} + c_{\ell, +})$ for $\ell \in \{i, j\}$. Substituting this into the pole-balance equations gives
$$\frac{c_{i, -}}{c_{i, -} + c_{i, +}} = \frac{c_{j, -}}{c_{j, -} + c_{j, +}} =: \frac{1 + \eta_{ij}}{2}.$$
Because $c_{\ell, -}, c_{\ell, +} > 0$, we have $\eta_{ij} \in (-1, 1)$, and $c_{\ell, \pm} = (1 \mp \eta_{ij}) b_\ell / L_\ell$ for $\ell \in \{i, j\}$. Conversely, any allocation satisfying these two conditions makes $\phi$ harmonic on $V \setminus \{m_i, m_j\}$ and attains $R_{\mathrm{eff}}(m_i, m_j; c) = (T_i + T_j)/4$. Notice that if $k \ge 3$, the conductances on branches $\ell \notin \{i, j\}$ do not enter $\mathcal{E}_c(\phi)$ or the Kirchhoff equations for $\phi$ because $\phi$ vanishes identically on those branches.

## Exact uniform-branch effective resistance formula {#sec.uniform}

We now prove part 2 of Theorem \ref{thm:mechanism}. Assume $c_{i, r} = b_i / L_i$ is uniform on every branch $i \in \{1, \dots, k\}$, so branch $B_i$ has total series resistance $T_i = L_i^2 / b_i$ and each edge on $B_i$ has resistance $T_i / L_i$.

For distinct branches $i \ne j$ and vertices $u = v_{i, r_1}$, $v = v_{j, r_2}$ at fractional coordinates $x = r_1 / L_i \in [0, 1]$ and $y = r_2 / L_j \in [0, 1]$, inject $1$ unit of current at $u$ and extract $1$ unit at $v$. Fix the potential gauge $\psi(s) = 0$ and write $V_{st} := \psi(t)$. First suppose $0 < x < 1$. The sub-paths of $B_i$ from $s$ to $u$ and from $u$ to $t$ have resistances $x T_i$ and $(1 - x) T_i$, carrying currents $\psi(u)/(x T_i)$ toward $s$ and $(\psi(u) - V_{st})/((1 - x) T_i)$ toward $t$. Since their sum is $1$,
$$\frac{\psi(u)}{x T_i} + \frac{\psi(u) - V_{st}}{(1 - x) T_i} = 1 \implies \psi(u) = x V_{st} + T_i x(1 - x), \tag{7}$$
which also holds at the poles $x = 0$ ($\psi(s) = 0$) and $x = 1$ ($\psi(t) = V_{st}$). By symmetry on branch $j$ where $1$ unit of current is extracted at $v$, $\psi(v) = y V_{st} - T_j y(1 - y)$ for all $y \in [0, 1]$. For $0 \le x < 1$ the current arriving at $t$ from branch $i$ is $(\psi(u) - V_{st})/((1-x)T_i) = x - V_{st}/T_i$, and for $x = 1$ the full unit injection enters $t$ directly minus $V_{st}/T_i$, giving the same expression $x - V_{st}/T_i$. Likewise branch $j$ delivers $-y - V_{st}/T_j$ to $t$, and each spectator branch $\ell \notin \{i, j\}$ delivers $-V_{st}/T_\ell$. Kirchhoff balance at $t$ therefore gives
$$x - y - V_{st} \sum_{\ell=1}^k \frac{1}{T_\ell} = 0 \implies V_{st} = H(x - y), \qquad H := \left(\sum_{\ell=1}^k \frac{1}{T_\ell}\right)^{-1}. \tag{8}$$
Substituting (7) and (8) into $R_{\mathrm{eff}}(u, v; c) = \psi(u) - \psi(v) = T_i x(1 - x) + T_j y(1 - y) + (x - y) V_{st}$ gives
$$R_{\mathrm{eff}}(u, v; c) = T_i x(1 - x) + T_j y(1 - y) + H(x - y)^2. \tag{9}$$
To bound (9), subtract it from $(T_i + T_j)/4$. Setting $u_0 = x - 1/2$ and $v_0 = y - 1/2$, an exact algebraic factorization gives
$$\frac{T_i + T_j}{4} - \bigl(T_i x(1 - x) + T_j y(1 - y) + H(x - y)^2\bigr) = \frac{(T_i u_0 + T_j v_0)^2}{T_i + T_j} + \left(\frac{T_i T_j}{T_i + T_j} - H\right)(x - y)^2. \tag{10}$$
Because $k \ge 3$, there exists at least one branch $\ell \notin \{i, j\}$ with $1 / T_\ell > 0$, so $1/H > 1/T_i + 1/T_j$ and hence $H < T_i T_j / (T_i + T_j)$ strictly. Both terms on the right-hand side of (10) are therefore nonnegative, and their sum vanishes if and only if $x - y = 0$ and $T_i u_0 + T_j v_0 = 0$, which holds if and only if $x = y = 1/2$.

When $u$ and $v$ lie on the same branch $i$ at coordinates $0 \le y \le x \le 1$ with separation $d := x - y \in [0, 1]$, reducing the parallel branches $\ell \ne i$ between $s$ and $t$ yields a single return resistance $Q_i := (\sum_{\ell \ne i} 1/T_\ell)^{-1}$ satisfying $H = T_i Q_i / (T_i + Q_i)$. In the resulting two-path cycle between $u$ and $v$, one path has resistance $d T_i$ and the other has resistance $(1 - d) T_i + Q_i$, so parallel combination gives
$$R_{\mathrm{eff}}(u, v; c) = \frac{d T_i \bigl((1 - d) T_i + Q_i\bigr)}{T_i + Q_i} = T_i d(1 - d) + H d^2.$$
Completing the square in $d$ gives the exact identity
$$\frac{T_i + Q_i}{4} - \bigl(T_i d(1 - d) + H d^2\bigr) = \frac{T_i^2}{T_i + Q_i}\left(d - \frac{T_i + Q_i}{2 T_i}\right)^2 \ge 0. \tag{11}$$
Because $k \ge 3$, the parallel resistance $Q_i$ of at least two branches satisfies $Q_i < \min_{\ell \ne i} T_\ell \le \max_{\ell \ne i} T_\ell$ strictly, so $(T_i + Q_i)/4 < \max_{\ell \ne i} (T_i + T_\ell)/4$.

Moreover, the same Kirchhoff derivation extends verbatim to arbitrary (not necessarily uniform) positive edge conductances by replacing the hop fraction $r / L_\ell$ with the normalized cumulative-resistance coordinate $x_\ell(v_{\ell, r}) := U_\ell^{-1} \sum_{m=1}^r c_{\ell, m}^{-1} \in [0, 1]$, where $U_\ell := \sum_{m=1}^{L_\ell} c_{\ell, m}^{-1}$ is the total series resistance of branch $\ell$ and $H = (\sum_{\ell=1}^k U_\ell^{-1})^{-1}$. Specifically, for vertices on distinct branches $i \ne j$ at cumulative-resistance coordinates $x, y \in [0, 1]$,
$$R_{\mathrm{eff}}((i, x), (j, y); c) = U_i x(1 - x) + U_j y(1 - y) + H(x - y)^2, \tag{12a}$$
and on the same branch $i$ at coordinates $0 \le y \le x \le 1$ with $d = x - y$, $R_{\mathrm{eff}}((i, x), (i, y); c) = U_i d(1 - d) + H d^2$. This completes the proof of Theorem \ref{thm:mechanism}.

# Budget minimax, classification, and phase transition {#sec.minimax}

## Sub-half coupling and Cauchy minimax bounds {#sec.cauchy}

To pass from the pairwise midpoint bound $(T_i + T_j)/4$ to the global minimax over branch budgets $(b_1, \dots, b_k)$, we need an elementary inequality for weighted averages with no dominant weight.

```{=latex}
\begin{lemma}[Sub-half pair-maximum coupling]\label{lem:subhalf}
```

Let $k \ge 2$, let $p_1, \dots, p_k \ge 0$ satisfy $\sum_{i=1}^k p_i = 1$ and $\max_{1 \le i \le k} p_i \le 1/2$, and let $T_1, \dots, T_k \in \mathbb{R}$. Then
$$\max_{i \ne j} (T_i + T_j) \ge 2 \sum_{i=1}^k p_i T_i.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.subhalf
label: PROVED
-->

*Proof of Lemma \ref{lem:subhalf}.* Choose $i_* \in \{1, \dots, k\}$ maximizing $T_i$, and choose $j_* \ne i_*$ maximizing $T_j$ over $j \ne i_*$, so $T_{i_*} \ge T_{j_*}$ and $T_l \le T_{j_*}$ for all $l \ne i_*$. Because $p_l \ge 0$ and $\sum_{l \ne i_*} p_l = 1 - p_{i_*}$, we obtain
$$\sum_{l=1}^k p_l T_l = p_{i_*} T_{i_*} + \sum_{l \ne i_*} p_l T_l \le p_{i_*} T_{i_*} + (1 - p_{i_*}) T_{j_*} = \frac{T_{i_*} + T_{j_*}}{2} - \left(\frac{1}{2} - p_{i_*}\right)(T_{i_*} - T_{j_*}) \le \frac{T_{i_*} + T_{j_*}}{2},$$
where the final step uses $p_{i_*} \le 1/2$ and $T_{i_*} - T_{j_*} \ge 0$. Multiplying by $2$ finishes the proof. $\square$

We now prove Theorem \ref{thm:main} in four steps.

**Step 1: Minimax lower bounds and budget uniqueness.** Let $c : E \to (0, \infty)$ be any allocation with $\sum_{e \in E} c_e = 1$, branch budgets $b_i = \sum_{e \in B_i} c_e > 0$, and $T_i = L_i^2 / b_i$.

In the balanced regime ($A \le B$), set $p_i := L_i^2 / S > 0$. Since $A^2 \le B^2 = S - A^2$ and $L_1 \ge L_i$, we have $p_i \le p_1 = A^2 / S \le 1/2$ for every $i$, and $\sum_{i=1}^k p_i = 1$. Combining Theorem \ref{thm:mechanism} (part 1) with Lemma \ref{lem:subhalf} and the algebraic square-sum identity
$$\sum_{i=1}^k \frac{L_i^4}{b_i} - S^2 = \sum_{i=1}^k b_i \left(\frac{L_i^2}{b_i} - S\right)^2 \ge 0 \tag{12}$$
gives
$$\mathrm{diam}_R(G, c) \ge \max_{i \ne j} R_{\mathrm{eff}}(m_i, m_j; c) \ge \max_{i \ne j} \frac{T_i + T_j}{4} \ge \frac{1}{2} \sum_{i=1}^k p_i T_i = \frac{1}{2S} \sum_{i=1}^k \frac{L_i^4}{b_i} \ge \frac{S}{2}. \tag{13}$$
Because every $b_i > 0$, the right-hand side of (12) vanishes if and only if $L_i^2 / b_i = S$, i.e. $b_i = b_i^* = L_i^2 / S$ for all $i = 1, \dots, k$.

In the dominant-branch regime ($A \ge B$), Theorem \ref{thm:mechanism} (part 1) applied to pairs $(1, j)$ with $j \in \{2, \dots, k\}$ gives
$$\mathrm{diam}_R(G, c) \ge \max_{2 \le j \le k} \frac{T_1 + T_j}{4} = \frac{1}{4}\left(\frac{A^2}{b_1} + \max_{2 \le j \le k} \frac{L_j^2}{b_j}\right). \tag{14}$$
Since $\sum_{j=2}^k b_j = 1 - b_1$ and $\sum_{j=2}^k L_j^2 = B^2$, we have
$$B^2 = \sum_{j=2}^k b_j \frac{L_j^2}{b_j} \le (1 - b_1) \max_{2 \le j \le k} \frac{L_j^2}{b_j} \implies \max_{2 \le j \le k} \frac{L_j^2}{b_j} \ge \frac{B^2}{1 - b_1}, \tag{15}$$
with equality if and only if $L_j^2 / b_j = B^2 / (1 - b_1)$ for every $j \in \{2, \dots, k\}$. Moreover,
$$\frac{A^2}{b_1} + \frac{B^2}{1 - b_1} - (A + B)^2 = \frac{(A(1 - b_1) - B b_1)^2}{b_1(1 - b_1)} \ge 0, \tag{16}$$
with equality if and only if $b_1 = A / (A + B) = b_1^*$, which forces $1 - b_1^* = B / (A + B)$ and $b_j = L_j^2 / (B(A + B)) = b_j^*$ for all $j \ge 2$. Combining (14), (15), and (16) gives $\mathrm{diam}_R(G, c) \ge (A + B)^2 / 4$, with strict inequality unless $b_i = b_i^*$ for every $i = 1, \dots, k$.

**Step 2: Attainment by uniform-per-branch conductances.** Take $c_{i, r}^* = b_i^* / L_i$ on every branch. In the balanced regime ($A \le B$), $T_i = L_i^2 / b_i^* = S$ for all $i$, so $(T_i + T_j)/4 = S/2$ for all $i \ne j$. By Theorem \ref{thm:mechanism} (part 2), every distinct-branch pair satisfies $R_{\mathrm{eff}}(u, v; c^*) \le S/2$ with equality only at $(m_i, m_j)$, while every same-branch pair satisfies $R_{\mathrm{eff}}(u, v; c^*) \le (S + Q_i)/4 < S/2$. Hence $\mathrm{diam}_R(G, c^*) = S/2$.

In the dominant-branch regime ($A \ge B$), $T_1 = A(A + B)$ and $T_j = B(A + B)$ for $j \ge 2$. Since $B \le A$, we have $(T_1 + T_j)/4 = (A + B)^2 / 4$ for every $j \ge 2$, while $(T_i + T_j)/4 = B(A + B)/2 \le (A + B)^2/4$ for $2 \le i \ne j \le k$. By Theorem \ref{thm:mechanism} (part 2), every distinct-branch pair has resistance at most $(A + B)^2 / 4$ and every same-branch pair has resistance strictly below $\max_{\ell \ne i} (T_i + T_\ell)/4 \le (A + B)^2 / 4$. Thus $\mathrm{diam}_R(G, c^*) = (A + B)^2 / 4$.

**Step 3: Full classification of minimizers.** Let $c$ be any allocation attaining $\mathrm{diam}_R(G, c) = D(G)$. By Step 1, $b_i = b_i^*$ for every $i = 1, \dots, k$. When $A \le B$, $(T_i + T_j)/4 = S/2 = D(G)$ for every $i \ne j$, so every pair $(m_i, m_j)$ attains equality in Theorem \ref{thm:mechanism} (part 1). When $A > B$, $(T_1 + T_j)/4 = (A + B)^2 / 4 = D(G)$ for every $j \in \{2, \dots, k\}$, so every pair $(m_1, m_j)$ ($j \ge 2$) attains equality in Theorem \ref{thm:mechanism} (part 1). In either case, every branch $i \in \{1, \dots, k\}$ is coupled to branch $1$ (or directly to all other branches), forcing half-uniform conductances $c_{i, -} = (1 + \eta) b_i^* / L_i$ and $c_{i, +} = (1 - \eta) b_i^* / L_i$ with a single common tilt $\eta \in (-1, 1)$ shared by all $k$ branches.

Fix the unique optimal budgets $b_i^*$ and consider the one-parameter family $c(\eta)$ for $\eta \in (-1, 1)$. On branch $i$, the two halves carry series resistances $\frac{1}{2} T_i / (1 + \eta)$ and $\frac{1}{2} T_i / (1 - \eta)$, giving total branch resistance $U_i(\eta) = T_i / (1 - \eta^2)$ and normalized cumulative-resistance coordinate $x_i(m_i) = (1 - \eta)/2$, independent of $i$. By the general cumulative-resistance identity (12a), for every $i \ne j$,
$$R_{\mathrm{eff}}(m_i, m_j; c(\eta)) = \frac{T_i + T_j}{1 - \eta^2}\cdot\frac{1 - \eta}{2}\cdot\frac{1 + \eta}{2} + H(\eta)\left(\frac{1 - \eta}{2} - \frac{1 - \eta}{2}\right)^2 = \frac{T_i + T_j}{4},$$
which is invariant in $\eta$. Meanwhile, define the maximizing midpoint set $\mathcal{M} := \{(m_i, m_j) : i \ne j,\ (T_i + T_j)/4 = D(G)\}$. By Theorem \ref{thm:mechanism} (part 2), every pair $(u, v) \notin \mathcal{M}$ satisfies $R_{\mathrm{eff}}(u, v; c(0)) < D(G)$ strictly (because $k \ge 3$ ensures strictly positive coefficient $T_i T_j / (T_i + T_j) - H > 0$ in (10) so the sum vanishes only at $x = y = 1/2$, and strict inequality $Q_i < \max_{\ell \ne i} T_\ell$ in (11)). Since each allocation $c(\eta)$ is affine in $\eta$ on $(-1, 1)$ and $R_{\mathrm{eff}}(u, v; c)$ is convex and continuous on $(0, \infty)^E$ [GBS08], the pointwise maximum $\eta \mapsto \mathrm{diam}_R(G, c(\eta))$ is continuous and convex on $(-1, 1)$. Furthermore, swapping $s \leftrightarrow t$ negates $\eta$ while leaving $\mathrm{diam}_R$ unchanged, so $\mathrm{diam}_R(G, c(-\eta)) = \mathrm{diam}_R(G, c(\eta))$. Because the sublevel set $\{\eta \in (-1, 1) : \mathrm{diam}_R(G, c(\eta)) \le D(G)\}$ contains $0$ in its interior (by strict slack for $(u, v) \notin \mathcal{M}$ and invariance on $\mathcal{M}$) and is bounded away from $\pm 1$ since the pole-to-pole effective resistance
$$R_{\mathrm{eff}}(s, t; c(\eta)) = \left(\sum_{i=1}^k \frac{1 - \eta^2}{T_i}\right)^{-1} = \frac{H}{1 - \eta^2} \tag{17}$$
diverges as $|\eta| \to 1^-$ (forcing $1 - \eta^2 \ge H / D(G)$), the optimal tilt set is a closed symmetric interval $[-\eta_{\max}, \eta_{\max}]$ with $0 < \eta_{\max} \le \sqrt{1 - H/D(G)} < 1$. From (17), $R_{\mathrm{eff}}(s, t; c(\eta))$ is strictly minimized at $\eta = 0$, and $\eta = 0$ is likewise the unique parameter satisfying $c_{i, r} = c_{i, L_i + 1 - r}$ ($s \leftrightarrow t$ symmetry).

**Step 4: Phase transition across $A = B$.** At $A = B$, $S/2 = (A^2 + A^2)/2 = A^2 = (2A)^2/4 = (A+B)^2/4$, and $L_1^2/S = 1/2 = A/(A+B)$, while $L_i^2/S = L_i^2/(2 B^2) = L_i^2/(B(A+B))$ for $i \ge 2$. Differentiating $D_-(A, B) := (A^2 + B^2)/2$ and $D_+(A, B) := (A + B)^2/4$ with respect to $A$ at fixed $B > 0$ yields $\partial_A D_-(B, B) = B = \partial_A D_+(B, B)$, whereas $\partial_A^2 D_- \equiv 1$ and $\partial_A^2 D_+ \equiv 1/2$. Similarly, $\partial_A (A^2/(A^2+B^2))\big|_{A=B} = 1/(2B)$ while $\partial_A (A/(A+B))\big|_{A=B} = 1/(4B)$. This proves Theorem \ref{thm:main}. $\square$

## Odd-length breakdown on $\Theta(3, 3, 3)$ {#sec.odd}

*Proof of Proposition \ref{prop:odd}.* On $G = \Theta(3, 3, 3)$, $S = 3^2 + 3^2 + 3^2 = 27$, so $S/2 = 13.5$. For uniform conductances $c_e = 1/9$, each branch has total resistance $T_i = 27$, parallel pole resistance $H = 9$, and internal vertices at coordinates $1/3$ and $2/3$. By (9), distinct-branch pairs take values $R_{\mathrm{eff}}((i, 1/3), (j, 1/3)) = 12$ and $R_{\mathrm{eff}}((i, 1/3), (j, 2/3)) = 27(2/9) + 27(2/9) + 9(1/9) = 13$, while same-branch pairs have resistance at most $(T_i + Q_i)/4 = (27 + 27/2)/4 = 10.125$. Thus $\mathrm{diam}_R(\Theta(3, 3, 3), 1/9) = 13 < 13.5$.

Now assign conductance $c_{\mathrm{out}} = 7/60$ to the six edges incident to $s$ or $t$ and $c_{\mathrm{mid}} = 1/10$ to the three middle edges, so $6(7/60) + 3(1/10) = 1$. Each branch has total series resistance $U = 2(60/7) + 10 = 190/7$, parallel resistance $H = U/3 = 190/21$, and normalized cumulative-resistance coordinates $s_1 = (60/7)/U = 6/19$ and $s_2 = 1 - s_1 = 13/19$. Applying identity (12a) gives:

- Opposite distinct-branch pairs: $R_{\mathrm{eff}}((i, s_1), (j, s_2)) = U s_1(1 - s_1) + U s_2(1 - s_2) + H(s_1 - s_2)^2 = \frac{190}{7}\left(\frac{156}{361} + \frac{49}{1083}\right) = \frac{5170}{399} \approx 12.9574$.
- Same-side distinct-branch pairs: $R_{\mathrm{eff}}((i, s_1), (j, s_1)) = 2 U s_1(1 - s_1) = \frac{190}{7}\cdot\frac{156}{361} = \frac{1560}{133} \approx 11.7293$.
- Same-branch pairs and near-pole distances: $R_{\mathrm{eff}}(s, v_{i,2}) = R_{\mathrm{eff}}(t, v_{i,1}) = U s_2(1 - s_2) + H s_2^2 = \frac{4030}{399} \approx 10.1003$, $R_{\mathrm{eff}}(s, v_{i,1}) = R_{\mathrm{eff}}(t, v_{i,2}) = U s_1(1 - s_1) + H s_1^2 = \frac{900}{133} \approx 6.7669$, $R_{\mathrm{eff}}(v_{i,1}, v_{i,2}) = \frac{3010}{399} \approx 7.5439$, and $R_{\mathrm{eff}}(s, t) = H = \frac{190}{21} \approx 9.0476$.

Taking the maximum across all pairs proves $\mathrm{diam}_R(\Theta(3, 3, 3), c) = 5170/399 < 13 < S/2$. Figure 3 shows both the pole-tilt optimal plateau of Theorem \ref{thm:main} (part 3) and the odd-length curve of Proposition \ref{prop:odd}.

![Optimal pole-tilt plateau on $\Theta(4, 2, 2)$ and odd-length breakdown on $\Theta(3, 3, 3)$. Left: $\mathrm{diam}_R(\eta)/\mathrm{diam}_R^*$ stays flat at $1$ across $[-\eta_{\max}, \eta_{\max}]$, whereas $R_{\mathrm{eff}}(s, t; \eta)/R_{\mathrm{eff}}(s, t; 0) = 1/(1-\eta^2)$ increases strictly away from $\eta = 0$. Right: symmetric allocations on $\Theta(3, 3, 3)$ versus $\alpha = 3 c_{\mathrm{mid}}$, dipping below both $S/2 = 13.5$ and uniform $13$ to $5170/399$ at $\alpha = 3/10$.](figures/fig3_simplex_and_tilt_odd.png){width=98%}

<!-- audio-description
Figure 3 has two panels. Panel (a) plots diam_R(eta)/diam_R* (solid blue) and R_eff(s,t;eta)/R_eff(s,t;0) (dashed orange) on Theta(4,2,2) for eta in [-0.55, 0.55]: the blue curve has a flat plateau at 1.0 near eta = 0 while the orange rational curve 1/(1-eta^2) touches 1.0 uniquely at the black dot at eta = 0. Panel (b) plots diam_R(Theta(3,3,3), c) along the symmetric family versus alpha = 3 c_mid from 0.18 to 0.44, lying below the dashed gray line S/2 = 13.5 across the trough, passing through the blue dot at (1/3, 13) and the orange diamond at (0.3, 5170/399).
-->

These numerical evaluations confirm both the finite plateau of half-uniform minimizers on even Theta graphs and the strict failure of the midpoint lower bound on odd-length paths.

# Formalization and computational verification {#sec.verification}

We verified the algebraic proofs in Lean 4 (v4.36.0 with Mathlib) and checked the full theorem across benchmark networks using both an exact zero-libm C99 grounded-Laplacian solver and high-precision Python arithmetic.

## Lean 4 formalization {#sec.lean}

The 13 algebraic, coupling, Cauchy-Schwarz, resistance-bound, and attainment components of Sections \ref{sec.mechanism} and \ref{sec.minimax} are formalized in Lean 4 (v4.36.0 with Mathlib) for arbitrary branch counts without gaps or custom axioms, depending solely on standard foundational axioms (propositional extensionality, choice, and quotients). Table 1 summarizes the formalized components and their mathematical counterparts; file paths and build commands appear in Section \ref{sec.code}.

| Formalized component | Paper result | Scope |
|:-----------------------------------------------|:-------------------|:--------------------|
| Sub-half pair-maximum coupling | Lemma \ref{lem:subhalf} | $k \ge 2$, $\max p_i \le 1/2$ |
| Balanced Cauchy lower bound and uniqueness | Bounds (12)-(13) | $k \ge 2$, budget uniqueness |
| Dominant Cauchy lower bound and uniqueness | Bound (16) | Exact $A/(A+B)$ optimum |
| Dominant tail-maximum lower bound | Bounds (14)-(15) | $k + 1 \ge 3$ branches |
| Distinct-branch resistance bound and equality | Identity (10) | Strict $(1/2, 1/2)$ peak |
| Same-branch resistance bound | Identity (11) | Arbitrary $T_i, Q_i > 0$ |
| Hop-linear Dirichlet tent energy | Identity (5) | Even length $2M \ge 2$ |
| Balanced and dominant attainment | Step 2 attainment | Positivity, sum $1$, pair values |
| Phase-transition value agreement | Step 4 boundary | Agreement at $A = B$ |

: Lean 4 formalized components and their correspondence to Sections \ref{sec.mechanism} and \ref{sec.minimax}.

The graph-level definitions, resistive-network bridges, and classification steps are proved on paper rather than derived inside Mathlib: specifically, the Dirichlet variational formula (1), uniqueness of harmonic potentials [DS84], tent rigidity, half-uniform tilt propagation across branches, the Kirchhoff derivation of (7)-(9) and cumulative-resistance extension (12a), attainment of the maximum across all graph vertex pairs, continuity/convexity of the tilt plateau $[-\eta_{\max}, \eta_{\max}]$, and the phase-transition derivatives in Step 4.

## Exact quadratic-field and numerical verification {#sec.c99}

To check Theorem \ref{thm:main} end-to-end directly from the graph Laplacian without assuming the branch-reduction formulas, our exact solver computes in the quadratic number field $\mathbb{Q}(\sqrt{D_0})$ (where $B^2 = s^2 D_0$ with $D_0 \ge 1$ squarefree) using checked 64-bit integer coefficients and 128-bit Euclidean GCD normalization, with zero floating-point operations. Grounding pole $s$, the solver inverts $L_g X = I$ by exact Gauss-Jordan elimination over $\mathbb{Q}(\sqrt{D_0})$ and checks every vertex pair $(u, v)$. Table 2 summarizes the eight certified even-length networks and paired sabotage controls.

| Graph | Branches $k$ | Vertices $|V|$ | Regime | Exact $D(G)$ | Numeric value |
|:---|:---:|:---:|:---|---:|---:|
| $\Theta(2,2,2)$ | 3 | 5 | Balanced | $6$ | $6.000000000000$ |
| $\Theta(4,4,4)$ | 3 | 11 | Balanced | $24$ | $24.000000000000$ |
| $\Theta(10,8,6)$ | 3 | 23 | Boundary | $100$ | $100.000000000000$ |
| $\Theta(6,4,4,2)$ | 4 | 14 | Boundary | $36$ | $36.000000000000$ |
| $\Theta(4,2,2)$ | 3 | 7 | Dominant | $6 + 4\sqrt{2}$ | $11.656854249492$ |
| $\Theta(6,2,2)$ | 3 | 9 | Dominant | $11 + 6\sqrt{2}$ | $19.485281374239$ |
| $\Theta(8,2,2)$ | 3 | 11 | Dominant | $18 + 8\sqrt{2}$ | $29.313708498985$ |
| $\Theta(8,2,2,2)$ | 4 | 12 | Dominant | $19 + 8\sqrt{3}$ | $32.856406460551$ |

: Exact $\mathbb{Q}(\sqrt{D_0})$ grounded-Laplacian certificates across balanced, boundary, and dominant even Theta graphs.

The paired self-test verifies the unsabotaged control $\Theta(6, 4, 4, 2)$ and rejects three adversarial mutants: a budget shift on $\Theta(2, 2, 2)$ (giving $7362/1195 > 6$), a symmetric half-branch perturbation on $\Theta(4, 4, 4)$ (giving $3723/154 > 24$), and the odd-length graph $\Theta(3, 3, 3)$ (while certifying $\mathrm{diam}_R(\Theta(3, 3, 3), 1/9) = 13 < 27/2$). Complementing the exact solver, high-precision numerical verification checks 50-digit and double-precision grounded Laplacians across ten even networks (maximum 50-digit error $1.71 \times 10^{-49}$), tests 300 Dirichlet-random simplex trials on each of five networks with zero violations of the lower bound, and confirms the pole-tilt plateau of Theorem \ref{thm:main} (part 3); see Section \ref{sec.code} for the verification scripts and commands.

# Concluding remarks {#sec.concluding}

For any generalized Theta graph with even branch lengths, the minimax resistance diameter reduces to an exact two-regime formula governed by comparing the longest branch $A$ against the Euclidean norm $B$ of the remaining branches. Every branch possesses an exact midpoint vertex, and opposite hop-linear Dirichlet tents between midpoint pairs capture the worst-case pair resistance whenever the branch budgets are balanced ($A \le B$) or shifted onto the dominant branch ($A \ge B$). While equality at the maximizing midpoint pairs fixes the half-uniform tilt form, non-midpoint pairs remain strictly below $D(G)$ at $\eta = 0$ and limit the tilt amplitude, so a one-parameter family of common pole tilts $\eta \in [-\eta_{\max}, \eta_{\max}]$ shares the optimal diameter while keeping the branch budgets unique; requiring pole symmetry or minimizing $R_{\mathrm{eff}}(s, t)$ isolates uniform-per-branch conductances.

This resolves the resistance-diameter minimization objective of Ghosh, Boyd, and Saberi [GBS08, p. 65] in closed form for all even Theta graphs. The theorem relies strictly on the existence of branch midpoints (Proposition \ref{prop:odd}), and odd-length or general multi-terminal series-parallel networks lie outside its scope.

# Code and data {#sec.code}

The Lean 4 formalization (`lean/ThetaMinimax.lean`, audit interface `lean/Challenge.lean`, axiom check `lean/AxiomsCheck.lean`), exact zero-libm C99 solver (`code/certify_theta_minimax.c`, `code/run_c99_cert.sh`; GCC 15.2.0 and 13.3.0, `-std=c99`, `FMA=0`, `-O0 == -O2 == sanitized`), high-precision Python script (`code/verify.py`), and figure script (`code/make_figures.py`) reproduce `results/` and `figures/`. Run `make check`, `make c99`, `make lean` (`lake build` and `lake env leanchecker`), `make figures`, and `make pdf` from the repository root.

The code and data are archived at https://github.com/mik-tf/theta-graph-resistance-diameter-minimax (DOI: 10.5281/zenodo.25837463).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Arpita Ghosh, Stephen Boyd, and Amin Saberi, whose convex-optimization formulation of effective-resistance minimization in *SIAM Review*, vol. 50 [GBS08], led us to the minimax resistance-diameter problem for generalized Theta networks.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[DS84]** P. G. Doyle, J. L. Snell, *Random Walks and Electric Networks*, Carus Math. Monogr. **22**, Math. Assoc. America, Washington, DC, 1984, arXiv:math/0001057.
- **[ESVK11]** W. Ellens, F. M. Spieksma, P. Van Mieghem, A. Jamakovic, R. E. Kooij, *Effective graph resistance*, Linear Algebra Appl. **435** (2011), no. 10, 2491-2506, doi:10.1016/j.laa.2011.02.024.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
- **[KR93]** D. J. Klein, M. Randić, *Resistance distance*, J. Math. Chem. **12** (1993), no. 1, 81-95, doi:10.1007/BF01164627.
- **[Tet91]** P. Tetali, *Random walks and the effective resistance of networks*, J. Theoret. Probab. **4** (1991), no. 1, 101-109, doi:10.1007/BF01046996.
