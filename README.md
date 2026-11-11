# Silver-rate lower bound for gradient descent

**Theorem.** There exists a constant $`c>0`$ such that, for every integer
$`n\geq 1`$ and every predetermined real stepsize schedule $`h\in\mathbb R^n`$,

```math
R_n(h)\geq c n^{-p},\qquad p=\log_2(1+\sqrt{2}).
```

The final Lean declaration is
[`SilverAudit.Release.silver_rate_lower_bound`](SilverAudit/ReleaseTheorem.lean).
Here $`x_t=x_{t-1}-h_t\nabla f(x_{t-1})`$ for $`1\leq t\leq n`$, and

```math
R_n(h)=\sup_{d\geq 1}\ \sup_{\substack{f:\mathbb R^d\to\mathbb R\text{ convex},\\
\lVert\nabla f(x)-\nabla f(y)\rVert\leq\lVert x-y\rVert\ \forall x,y}}
\ \sup_{x_\star\in\mathrm{argmin}f}\ \sup_{x_0\ne x_\star}
\frac{2\bigl(f(x_n)-f(x_\star)\bigr)}{\lVert x_0-x_\star\rVert^2}.
```

The supremum ranges over all positive finite Euclidean dimensions, objectives
with a minimizer, and distinct starting/minimizing points. It is represented in
`ENNReal`, so it may be infinite. The error is evaluated at the last iterate $`x_n`$.
The stepsizes may depend on the horizon, may be negative or zero, and are fixed
before the objective and trajectory are chosen. The constant $`c`$ is independent
of the horizon and schedule. See the [definitions](SilverAudit/Problem.lean).

Version: 1.0.0.

Repository: [https://github.com/Jeong2357/silver-rate-lean](https://github.com/Jeong2357/silver-rate-lean).

Authors:

- Yechan Jeong — [yechan@snu.ac.kr](mailto:yechan@snu.ac.kr) · [ORCID](https://orcid.org/0009-0000-1476-0666)
- Youngjoon Hong — [hongyj@snu.ac.kr](mailto:hongyj@snu.ac.kr) · [ORCID](https://orcid.org/0000-0003-4956-8660)

Affiliation: Department of Mathematical Sciences, Seoul National University.

The project's original Lean code and audit script are licensed under
`GPL-3.0-only`; see [LICENSE](LICENSE).

A paper presenting the mathematical proof of the result will be written and
submitted to arXiv. A reference will be added here when it becomes
available.

## Formal statements

The core theorem
[`SilverAudit.Problem.sharp_lower_bound`](SilverAudit/SharpLowerBound.lean)
has type `SilverAudit.Problem.SharpLowerBound`. Unfolding that definition gives:

```lean
∃ c : ℝ, 0 < c ∧ ∀ h : List ℝ,
  ENNReal.ofReal
    (c * ((h.length : ℝ) + 1) ^ (-SilverAudit.Problem.silverExponent))
    ≤ SilverAudit.Problem.worstCase h
```

The [release theorem](SilverAudit/ReleaseTheorem.lean) has type:

```lean
∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
  ENNReal.ofReal (c * (n : ℝ) ^ (-SilverAudit.Release.p))
    ≤ SilverAudit.Release.R n h
```

`Release.p` abbreviates `Problem.silverExponent`, and
`Release.R n h = Problem.worstCase (List.ofFn h)`. The release proof takes the
core constant $`c_0`$ and sets $`c=c_0 2^{-p}`$, using $`n+1\leq 2n`$ for $`n\geq1`$.
The core statement also covers the empty schedule. No explicit numerical
value of $`c`$ is extracted.

`Problem.Admissible` requires global convexity, an actual gradient at every
point, and a globally 1-Lipschitz gradient. A minimizer and $`x_0\ne x_\star`$ enter
`Problem.realizedErrors`. `Space m` is Euclidean space on `Fin (m+1)`, so varying
`m : ℕ` covers precisely dimensions $`1,2,\ldots`$. `Problem.iterate` is a left
fold of the GD update over the full list. These definitions specify the
objective class and performance measure used in the theorem.

The included
[`SilverAudit.Problem.optimal_silver_rate`](SilverAudit/OptimalRate.lean)
gives two-sided bounds for the infimum over real schedules at each horizon.
The upper bound uses a recursive silver energy certificate and zero padding.

## References

- Jason M. Altschuler and Pablo A. Parrilo,
  *Acceleration by stepsize hedging: Silver Stepsize Schedule for smooth convex
  optimization*, Mathematical Programming 213, 1105–1118 (2025),
  [doi:10.1007/s10107-024-02164-2](https://doi.org/10.1007/s10107-024-02164-2),
  Theorem 1, establishes the silver-schedule $`O(n^{-p})`$ final-iterate upper
  rate for smooth convex optimization.
- Yuhan Ye and Kaizhao Liu, *Silver Rate Is (Almost) Optimal for Gradient
  Descent*, [arXiv:2609.09152v2](https://arxiv.org/abs/2609.09152v2),
  Theorem 1.1, gives a lower bound
  $`n^{-p-O(\sqrt{\log\log n/\log n})}`$ for sufficiently large horizons and
  nonnegative predetermined schedules.

## Reproduce the verification

Prerequisites: Git, Python 3.10 or newer (standard library only), and
[elan](https://github.com/leanprover/elan) on `PATH`. Start in the root of a
fresh checkout or extracted source archive. The first dependency setup needs
network access and several GB of disk space.

```sh
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build +SilverAudit.ReleaseTheorem
lake env lean ReleaseAudit.lean
python3 scripts/audit_release.py
```

The leading `+` explicitly selects the final Lean module. The audit command
assumes that build has completed. It verifies the release file hashes and
module closure, scans every local Lean file for proof escapes, and invokes
`#print axioms` on every local theorem. It also records the complete final
declaration types and relevant definitions from `ReleaseAudit.lean`.
Results go to ignored `verification/` files, including `status.json`,
`all-axioms.log`, and `declarations-and-axioms.log`. Any missing declaration,
unexpected axiom, changed packaged input, or failed Lean invocation makes the
audit exit nonzero.

Lean is pinned by [lean-toolchain](lean-toolchain) to `v4.33.1`. The
[manifest](lake-manifest.json) pins mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474` and records the transitive dependency
commits. Preserve this manifest when reproducing this version.

## Trust basis and package contents

The allowed transitive axioms are exactly `propext`, `Classical.choice`, and
`Quot.sound`. The release audit separately reports proof-hole axioms
(`sorryAx`), native-computation axioms (such as `Lean.ofReduceBool`), and other
unexpected axioms. Exact calculation certificates are checked by the kernel.
Lean, its kernel, and the pinned library dependencies form the trust basis.

The source snapshot contains the transitive local dependency closure of the
final results, checked-in exact Lean data, a small release wrapper, dependency
pins, and verification documentation. It excludes the manuscript, extracted
TeX, original PDF and ZIP, old Git history, solver credentials, build outputs,
dependency checkouts, and private work logs. Data-generation scripts that read
the manuscript are not included; Lean checks the packaged exact data directly.
See [release notes](RELEASE_NOTES.md) and [formal definitions](docs/SCOPE.md).

## Citation and license

[CITATION.cff](CITATION.cff) contains the software title, version, author
metadata, and `GPL-3.0-only` license identifier. The same identifier is
recorded in [.zenodo.json](.zenodo.json), and each original Lean source has an
SPDX header. [LICENSE](LICENSE) contains the complete GNU GPL version 3 text;
the original code is licensed under version 3 only.

External code retains its existing copyrights and licenses. The dependency
source trees are unchanged and obtained separately by Lake. Their root license
notices are preserved byte for byte in [third-party notices](THIRD_PARTY_NOTICES.md);
they are not covered by the original-code GPL designation.
