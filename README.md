# Exact Resistance Diameter Minimax and Phase Transition for Even Parallel Paths (Theta Graphs) Under a Unit Conductance Budget

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25837463](https://doi.org/10.5281/zenodo.25837463))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837463.svg)](https://doi.org/10.5281/zenodo.25837463)

For any generalized Theta graph $G = \Theta(L_1, \dots, L_k)$ ($k \ge 3$) with even branch lengths $L_1 \ge L_2 \ge \dots \ge L_k \ge 2$, the paper determines in closed form the minimum resistance diameter $\min \max_{u, v \in V} R_{\mathrm{eff}}(u, v; c)$ over all positive edge conductances summing to $1$.

## Main results

- **Balanced regime ($A \le B$).** Setting $A = L_1$, $B = (\sum_{i=2}^k L_i^2)^{1/2}$, and $S = A^2 + B^2$, the minimax resistance diameter is $S/2$, uniquely achieved at branch budgets $b_i^* = L_i^2 / S$.
- **Dominant-branch regime ($A \ge B$).** The minimax resistance diameter is $(A+B)^2/4$, uniquely achieved at branch budgets $b_1^* = A/(A+B)$ and $b_i^* = L_i^2 / (B(A+B))$ for $i \ge 2$.
- **Classification of minimizers.** Every optimal conductance allocation has the unique branch budgets $b_i^*$ and belongs to a one-parameter half-uniform pole-tilt family sharing those budgets; uniform conductance per branch is the unique pole-symmetric minimizer and the unique minimizer of $R_{\mathrm{eff}}(s, t)$ among optimal allocations.
- **Pythagorean phase transition and odd-length contrast.** At $A = B$, the diameter is $C^1$ with a second-derivative jump from $1$ to $1/2$. When branch lengths are odd, midpoints are absent: on $\Theta(3, 3, 3)$, uniform conductance achieves $13 < 27/2 = S/2$ and $(c_{\mathrm{out}}, c_{\mathrm{mid}}) = (7/60, 1/10)$ achieves $5170/399$.

## Contents

| Path | What it is |
|:---|:---|
| `paper.md`, `theta-graph-resistance-diameter-minimax.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`Challenge.lean`, `ThetaMinimax.lean`, `AxiomsCheck.lean`) |
| `code/` | zero-libm C99 certifier, high-precision Python verification, and figure generator |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of C99, Python, and Lean checks, boundary scan, and checksums |
| `PROVENANCE.md` | provenance, unformalized-prose inventory, and priority audit record |

## Verification

```
pip install -r code/requirements.txt
make check      # pure NumPy/mpmath verification
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan+ASan, FMA=0)
make figures    # redraws the figures
make pdf        # needs pandoc and xelatex
make lean       # needs elan; fetches Mathlib cache and builds Lean 4 proofs
```

The Lean 4 formalization in `lean/ThetaMinimax.lean` proves the 13 algebraic, coupling, Cauchy-Schwarz, resistance-bound, and attainment theorems for arbitrary branch counts with zero `sorry` and only standard Lean axioms (`lean/Challenge.lean` is the companion signature audit interface). The C99 certifier checks exact $\mathbb{Q}(\sqrt{D_0})$ grounded-Laplacian solutions across all vertex pairs on eight benchmark networks and paired sabotage mutants.

## Cite as

Michaël Perreault, *Exact Resistance Diameter Minimax and Phase Transition for Even Parallel Paths (Theta Graphs) Under a Unit Conductance Budget*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
