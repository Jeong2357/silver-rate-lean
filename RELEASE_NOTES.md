# v1.0.0

- `SilverAudit.Release.silver_rate_lower_bound` states the bound
  `R_n(h) ≥ c n^(-p)` for `n ≥ 1` and predetermined real schedules, where
  `p = log₂(1 + √2)` and `c > 0` is independent of `n` and `h`.
- `SilverAudit.Problem.optimal_silver_rate` gives two-sided bounds for the
  infimum over schedules at each horizon.
- The performance measure is the normalized final-iterate error for convex
  objectives with a 1-Lipschitz gradient and a minimizer, with a supremum over
  positive finite Euclidean dimensions.
- Lean and dependency versions are pinned. The package includes commands for
  building the final module and inspecting declaration types and axioms.
- The original Lean code and audit script are licensed under `GPL-3.0-only`.
  Dependency notices are recorded in `THIRD_PARTY_NOTICES.md`.

The audit checks transitive axiom dependencies against `propext`,
`Classical.choice`, and `Quot.sound`.

Authors: Yechan Jeong; Youngjoon Hong.
Affiliation: Department of Mathematical Sciences, Seoul National University.
Contact: Yechan Jeong <yechan@snu.ac.kr>; Youngjoon Hong <hongyj@snu.ac.kr>.

A paper presenting the mathematical proof of the result will be written and
submitted to arXiv. A reference will be added when available.
