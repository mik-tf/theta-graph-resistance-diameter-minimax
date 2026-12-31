# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date (UTC) | Step |
|:---|:---|
| December 2026 | Theorem formulation, hop-linear tent lower bound, uniform-branch Kirchhoff formula, and uniqueness classification. |
| 30 December 2026 | Lean 4 formalization (`Challenge.lean`, `ThetaMinimax.lean`, `AxiomsCheck.lean`), zero-libm C99 exact quadratic-field certifier, Python `mpmath` verification, figures, manuscript, and companion introduction (version 1.0). |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`ChatGPT (OpenAI)`, `Gemini (Google)`).

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|:---|:---|:---|:---|
| Dirichlet variational characterization (1) and uniqueness of harmonic potential on finite connected resistive networks | cited | standard resistive-network theorem [DS84] outside the Mathlib scope imported here | ChatGPT (OpenAI) |
| Tent rigidity and half-uniform tilt propagation across branches | new | finite-graph Kirchhoff balance at non-midpoint vertices and poles proved in Section 2.1 (all-pair rigidity tested by C99 mutants) | ChatGPT (OpenAI) |
| Kirchhoff current-law derivation of uniform-branch effective resistance identities (7)-(9) and cumulative-resistance extension (12a) | new | graph-Laplacian potential derivation proved in prose (verified independently across all vertex pairs in exact C99 grounded-Laplacian solver) | ChatGPT (OpenAI) |
| Graph-level attainment of $\max_{u,v} R_{\mathrm{eff}}$ in Step 2 and derivative computations in Step 4 | new | direct specialization of algebraic Lean bounds and calculus of $D_\pm$ and $b_1^*$ proved in Section 3.1 (Steps 2 and 4) | ChatGPT (OpenAI) |
| Pole-tilt $\eta_{\max} \in (0, \sqrt{1 - H/D(G)}] \subset (0, 1)$ existence by continuity, convexity, and $R_{\mathrm{eff}}(s,t;\eta) = H/(1-\eta^2)$ | new | finite-pair continuity / convexity argument on $(-1, 1)$ proved in prose (checked numerically across tilt grids) | ChatGPT (OpenAI) |
| Odd-length $\Theta(3,3,3)$ non-uniform $5170/399$ all-pair reduction | new | elementary rational arithmetic checked in `code/verify.py` (`fractions.Fraction` and 50-digit `mpmath`) and verified by hand | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited (proof bodies and intermediate estimates checked): Ghosh-Boyd-Saberi [GBS08] (`doi:10.1137/050645452`, p. 65 and SDP dual formulation), Ellens-Spieksma-Van Mieghem-Jamakovic-Kooij [ESVK11] (`doi:10.1016/j.laa.2011.02.024`), Klein-Randić [KR93] (`doi:10.1007/BF01164627`), Tetali [Tet91] (`doi:10.1007/BF01046996`), Doyle-Snell [DS84], and `arXiv:2612.14559`.
- Scope note: Inspected full proof bodies and intermediate estimates of the cited literature, not merely title/abstract keyword searches. Note that secondary Crossref/Zenodo API checks in the dated literature search had partial network coverage (one of two queries failed on each), while arXiv, OpenAlex, GitHub, and Hexagon completed cleanly.
- Verdict: CLEAR within the inspected sources. No prior closed-form minimax resistance-diameter theorem or Pythagorean two-regime phase transition for generalized even Theta graphs was found in [GBS08], the other five inspected works, or the dated literature and news checks.

## Not done

- No human referee has examined the proof.
- `lean/Challenge.lean` is an intentionally `sorry`-stubbed compact audit interface whose declaration types are matched automatically against `lean/ThetaMinimax.lean`, where all 13 proofs are completed without `sorry`.
- The Lean 4 development formalizes the algebraic, coupling, Cauchy-Schwarz, resistance-bound, and attainment steps rather than deriving Kirchhoff's laws, graph minimax definitions, equality classification, or phase-transition derivatives from a Mathlib graph-Laplacian library.
- The numerical and C99 checks verify finite benchmark families and do not constitute a general proof by themselves.
