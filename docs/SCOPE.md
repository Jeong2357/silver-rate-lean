# Formal statement and definitions for v1.0.0

The core theorem is `SilverAudit.Problem.sharp_lower_bound` in
`SilverAudit/SharpLowerBound.lean`. It proves `Problem.SharpLowerBound`, a
closed existential statement with one positive constant before the universal
quantifier over all real lists.

The declaration `SilverAudit.Release.silver_rate_lower_bound` is in
`SilverAudit/ReleaseTheorem.lean`. Its quantifier order is one `c > 0`, then
every `n : ℕ`, `1 ≤ n`, then every `h : Fin n → ℝ`. It derives the requested
`n^(-p)` rate from the `(n+1)^(-p)` rate with `c = c₀ * 2^(-p)`.

| Mathematical item | Exact code | Meaning |
| --- | --- | --- |
| Exponent | `Problem.silverExponent`, `Release.p` | Natural logarithm ratio `log (1 + sqrt 2) / log 2` |
| Schedule | `List ℝ`; release interface `Fin n → ℝ` | All real entries, including negative and zero; chosen before objective/trajectory |
| Objective class | `Problem.Admissible` | Globally convex, differentiable, actual gradient `g`, gradient globally 1-Lipschitz |
| Minimizer | `realizedErrors` condition `∀ x, f xstar ≤ f x` | A global minimizer |
| Dimension | `Space m = EuclideanSpace ℝ (Fin (m+1))` | Supremum over positive finite Euclidean dimensions |
| Starting point | `x₀ ≠ xstar` | Positive normalization denominator |
| GD update | `Problem.iterate` | Left fold `x - a • g x`; exactly n updates in schedule order |
| Performance | `Problem.realizedErrors` | `2 * (f x_n - f xstar) / ‖x₀ - xstar‖^2`; smoothness normalized to 1 |
| Worst case | `Problem.worstCase` | Supremum of `ENNReal.ofReal` of all realized errors; allows infinity |
| Observation time | Full fold result | Last iterate |
| Uniformity | `∃ c, 0 < c ∧ ∀ h` and release theorem | A constant independent of horizon and schedule |

Every realized error is nonnegative because `xstar` minimizes `f`, so the use
of `ENNReal.ofReal` does not discard any negative values relevant to the
performance measure. A lower bound on the supremum does not assert that the
supremum is attained or that every objective has that error.

`Problem.realizedErrors` and `Problem.worstCase` quantify over functions,
gradients, minimizers, and iterates. `Bands.counterexample_of_not_sharp`
constructs schedules from failure of the worst-case inequality.
`Bands.no_counterexample_ranks` rules out the resulting actual rank data, and
`Problem.sharp_lower_bound` closes the contradiction. Function construction
and realization bridges are in the imported Lean dependency closure.

The theorem concerns finite-horizon gradient descent with predetermined real
steps. The dimension varies in the worst-case supremum. The constant is
existential, and its numerical value is not extracted.

The release also includes `Problem.optimal_silver_rate`, whose infimum ranges
over real schedules of a given length. The upper schedule is implemented in
`SilverAudit.SilverSchedule` and its bound is proved in `SilverAudit.SilverUpperBound`.
