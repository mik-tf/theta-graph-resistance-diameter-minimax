---
title: "When does one long road dominate a network? An introduction to resistance diameter minimax on even Theta graphs under a unit budget"
description: "A plain-language introduction to the paper: how to distribute wire conductance across parallel paths joining two hubs so that the worst-case electrical resistance between any two corners is as small as possible."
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
header_title: "When does one long road dominate a network?"
---

**Abstract.** Picture two towns linked by several parallel roads of even numbers of blocks, with a fixed budget of copper wire to lay along the blocks. If you want to keep the electrical resistance between the two hardest-to-reach street corners as small as possible, how should you share the copper? The answer splits into two regimes separated by a Pythagorean rule: when the longest road is shorter than the square-root sum of squares of the others, every road gets wire in proportion to the square of its length; once one road passes that threshold, it enters a different rule where its share grows much more gently. This text explains the geometry behind both formulas and why odd numbers of blocks behave differently. It accompanies the research paper containing the full proofs.

**Keywords.** Effective resistance; network design; Theta graphs; minimax optimization; phase transition.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837463](https://doi.org/10.5281/zenodo.25837463). This text is licensed under CC BY 4.0.*

# Two towns and a budget of copper {#sec.copper}

Imagine two main hubs, $s$ and $t$, connected by $k$ separate roads (a *Theta graph*). Each road is divided into city blocks of unit length, and we are given one unit of total wire *conductance* to distribute across all blocks in the network. Putting more conductance on a block makes it thicker, lowering its electrical resistance $1/c$; putting less makes it thinner, raising its resistance.

In classical network design, one often minimizes the average resistance across all pairs of street corners [GBS08]. Here we ask a minimax question instead: how should we assign conductances to every single block so as to minimize the *resistance diameter*, meaning the largest effective resistance between any two corners in the whole network?

# Why midpoints control the worst pair {#sec.midpoints}

Suppose every road has an even number of blocks, $L_1 \ge L_2 \ge \dots \ge L_k \ge 2$. Then every road has a genuine middle corner $m_i$ exactly halfway between $s$ and $t$.

Two midpoints $m_i$ and $m_j$ on different roads sit as far from the hubs as possible. To pass one unit of current from $m_i$ to $m_j$, the current must travel out from $m_i$ toward both hubs $s$ and $t$, and then converge back to $m_j$. A short calculation using electrical potentials from classical resistive-network theory [DS84] shows that no matter how cunningly you vary block thicknesses along each road, the effective resistance between $m_i$ and $m_j$ is at least $(T_i + T_j)/4$, where $T_i = L_i^2 / b_i$ is the resistance road $i$ would have if its total wire budget $b_i$ were spread evenly along all $L_i$ of its blocks.

![Optimal $\Theta(4, 2, 2)$ network and its hop-linear test tent. Left: hubs $s$ and $t$ joined by one four-block road and two two-block roads. Right: opposite triangular test potentials peaking at the midpoints $m_1$ and $m_2$.](../figures/fig2_theta_geometry_and_tent.png){width=96%}

<!-- audio-description
Figure 1 reproduces the two-panel Theta(4,2,2) geometry and test-tent diagram: panel (a) displays the three parallel branches between hubs s and t with midpoints m_1, m_2, m_3, and panel (b) plots the normalized triangular test potentials peaking at +T_1/(T_1+T_2) and -T_2/(T_1+T_2) at x = 0.5.
-->

Meanwhile, if you *do* spread each road's budget uniformly along its blocks, an exact formula shows that no corner-to-corner resistance anywhere in the network can beat the worst midpoint pair. So the whole minimax problem collapses to balancing the branch budgets $b_1, \dots, b_k$.

# A Pythagorean tipping point {#sec.tipping}

Write $A = L_1$ for the longest road, $B = \sqrt{L_2^2 + \dots + L_k^2}$ for the Euclidean length of all shorter roads combined, and $S := A^2 + B^2$. Comparing $A$ with $B$ produces two clean regimes:

- **Balanced regime ($A \le B$).** Every road receives budget $b_i = L_i^2 / (A^2 + B^2)$, making $T_i = A^2 + B^2$ equal on all roads. Every pair of midpoints ties at the minimum resistance diameter $(A^2 + B^2)/2$.
- **Dominant-branch regime ($A \ge B$).** If the balanced recipe were kept when $A > B$, the longest road would take more than half the entire copper supply ($A^2 / S > 1/2$). Instead, the optimum lowers its share to $b_1 = A / (A + B)$ (which still exceeds $1/2$ for $A > B$, though strictly less than $A^2/S$) and splits the remainder proportionally to $L_i^2$ across the shorter roads, achieving the strictly smaller diameter $(A + B)^2 / 4$ whenever $A > B$.

At the Pythagorean boundary $A = B$, such as the three-road network $\Theta(10, 8, 6)$ where $10^2 = 8^2 + 6^2$, both formulas give $100$ and the same copper split $b_1 = 1/2$. Crossing $A = B$, the diameter curve and its first slope match smoothly, while the second derivative jumps from $1$ to $1/2$.

# Odd roads and slight tilts {#sec.odd}

Notice two subtleties proved in the paper. First, although the total copper budget $b_i$ on each road is uniquely forced, one can tilt the wire slightly toward one hub across all roads without raising the worst midpoint resistance; either requiring symmetry between $s$ and $t$ or minimizing hub-to-hub resistance $R_{\mathrm{eff}}(s, t)$ among optimal layouts singles out uniform wires. Second, odd-length roads lack midpoints. On $\Theta(3, 3, 3)$ we have $S = 27$, so the even formula $S/2$ would predict $13.5$, yet uniform wires already score $13$, and thickening the end blocks relative to the middle blocks lowers the resistance diameter further to $5170/399 \approx 12.957$.

# Scope {#sec.scope}

The exact closed-form theorem covers generalized Theta networks with at least three parallel branches of even positive integer lengths under a unit sum constraint on positive edge conductances. Odd-length branches and general series-parallel graphs lie outside its scope.

# Concluding remarks {#sec.concluding}

On even parallel paths, worst-case effective resistance reduces to a two-regime Euclidean law: balanced quadratic scaling below the Pythagorean threshold $A = B$, and linear-plus-root budget sharing above it. The midpoint vertices act as exact anchors, locking the branch budgets uniquely and turning a high-dimensional network optimization problem into two elementary inequalities.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Arpita Ghosh, Stephen Boyd, and Amin Saberi, whose convex-optimization formulation of effective-resistance minimization in *SIAM Review*, vol. 50 [GBS08], led us to the minimax resistance-diameter problem for generalized Theta networks.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Exact Resistance Diameter Minimax and Phase Transition for Even Parallel Paths (Theta Graphs) Under a Unit Conductance Budget*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the full proofs, Lean 4 formalization, and verification code.

# References {#sec.refs .unnumbered}

- **[DS84]** P. G. Doyle, J. L. Snell, *Random Walks and Electric Networks*, Carus Math. Monogr. **22**, Math. Assoc. America, Washington, DC, 1984, arXiv:math/0001057.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
