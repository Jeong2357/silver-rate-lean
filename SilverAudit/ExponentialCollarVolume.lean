-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ForestDegreeBound

namespace SilverAudit.Transport
open SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

theorem exponential_hop_factor (ν ell τ : ℝ) (hν : 0 ≤ ν) (hell : 0<ell) (hτ : 0 ≤ τ) :
    Real.exp (ν*τ)*(4:ℝ)^⌈1+τ/ell⌉₊ ≤
      16*Real.exp ((ν+Real.log 4/ell)*τ) := by
  have hlog : 0<Real.log 4 := Real.log_pos (by norm_num)
  have hn := (Nat.ceil_lt_add_one (show 0 ≤ 1+τ/ell by positivity)).le
  have hp : (4:ℝ)^⌈1+τ/ell⌉₊ ≤ Real.exp (Real.log 4*(2+τ/ell)) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4)]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hn hlog.le]
  have hh := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg (ν*τ))
  have heq : Real.exp (ν*τ)*Real.exp (Real.log 4*(2+τ/ell))=
      16*Real.exp ((ν+Real.log 4/ell)*τ) := by
    rw [← Real.exp_add]
    have hexp : ν*τ+Real.log 4*(2+τ/ell)=2*Real.log 4+(ν+Real.log 4/ell)*τ := by ring
    rw [hexp,Real.exp_add,show 2*Real.log (4:ℝ)=Real.log 4+Real.log 4 by ring,Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ)<4)]
    ring
  rwa [heq] at hh

/-- The source exponential collar-volume bound, proved from actual finite
shortest routes and the degree bound, with an explicit fixed prefactor. -/
theorem graph_collar_volume_exponential {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (ν ell τ : ℝ)
    (hν : 0 ≤ ν) (hell : 0<ell) (hτ : 0 ≤ τ)
    (hdegree : ∀ v : α,(Finset.univ.filter (fun w => G.Adj v w)).card ≤ 3)
    (hgood : ∀ v t : α,G.Adj v t → v ∉ Bad → t ∉ Bad → ell ≤ |z v-z t|)
    (hreach : ∀ v : α,∃ b ∈ Bad,G.Reachable v b) :
    (∑ v ∈ Finset.univ.filter (fun v => graphBadDistance G Bad z v ≤ τ),Real.exp (ν*z v)) ≤
      16*Real.exp ((ν+Real.log 4/ell)*τ)*(∑ b ∈ Bad,Real.exp (ν*z b)) := by
  have hh := graph_collar_volume G Bad z ν ell τ 3 hν hell hdegree hgood hreach
  norm_num only [Nat.cast_ofNat] at hh
  have hp := mul_le_mul_of_nonneg_right (exponential_hop_factor ν ell τ hν hell hτ)
    (Finset.sum_nonneg (s := Bad) (fun b hb => Real.exp_nonneg (ν*z b)))
  exact hh.trans hp

end
end SilverAudit.Transport
