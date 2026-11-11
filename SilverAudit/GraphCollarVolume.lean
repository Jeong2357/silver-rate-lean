-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HopBallCounting

namespace SilverAudit.Transport
open SimpleGraph
noncomputable section
set_option maxHeartbeats 7500000

/-- Finite weighted charging through bounded neighborhoods. Multiple
nearby targets cause only the stated neighborhood-cardinality loss. -/
theorem finite_neighborhood_weight_charge {α : Type*} [DecidableEq α]
    (U Bad : Finset α) (neighborhood : α → Finset α) (w : α → ℝ) (F : ℝ) (N : ℕ)
    (hw : ∀ v : α,0 ≤ w v) (hF : 0 ≤ F)
    (hcard : ∀ b ∈ Bad,(neighborhood b).card ≤ N)
    (hcover : ∀ v ∈ U,∃ b ∈ Bad,v ∈ neighborhood b ∧ w v ≤ F*w b) :
    (∑ v ∈ U,w v) ≤ F*N*(∑ b ∈ Bad,w b) := by
  classical
  have hpoint : ∀ v ∈ U,w v ≤ F*(∑ b ∈ Bad,if v ∈ neighborhood b then w b else 0) := by
    intro v hv
    obtain ⟨b,hb,hvb,hweight⟩ := hcover v hv
    have hh : w b ≤ ∑ t ∈ Bad,if v ∈ neighborhood t then w t else 0 := by
      have hs := Finset.single_le_sum (f := fun t => if v ∈ neighborhood t then w t else 0)
        (fun t ht => by split_ifs <;> first | exact hw t | exact le_rfl) hb
      simpa only [if_pos hvb] using hs
    exact hweight.trans (mul_le_mul_of_nonneg_left hh hF)
  have hdouble : (∑ v ∈ U,∑ b ∈ Bad,if v ∈ neighborhood b then w b else 0) ≤ N*(∑ b ∈ Bad,w b) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    rw [← Finset.sum_filter]
    have hsub : U.filter (fun v => v ∈ neighborhood b) ⊆ neighborhood b :=
      fun v hv => (Finset.mem_filter.mp hv).2
    have hc : ((U.filter (fun v => v ∈ neighborhood b)).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_card hsub).trans (hcard b hb)
    simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc (hw b)
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum] at hs
  have hh := mul_le_mul_of_nonneg_left hdouble hF
  nlinarith only [hs,hh]

theorem graph_collar_volume {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (Bad : Finset α) (z : α → ℝ) (ν ell τ : ℝ) (K : ℕ)
    (hν : 0 ≤ ν) (hell : 0<ell)
    (hdegree : ∀ v : α,(Finset.univ.filter (fun w => G.Adj v w)).card ≤ K)
    (hgood : ∀ v t : α,G.Adj v t → v ∉ Bad → t ∉ Bad → ell ≤ |z v-z t|)
    (hreach : ∀ v : α,∃ b ∈ Bad,G.Reachable v b) :
    (∑ v ∈ Finset.univ.filter (fun v => graphBadDistance G Bad z v ≤ τ),Real.exp (ν*z v)) ≤
      Real.exp (ν*τ)*(K+1)^⌈1+τ/ell⌉₊*(∑ b ∈ Bad,Real.exp (ν*z b)) := by
  classical
  let N := ⌈1+τ/ell⌉₊
  have hcover : ∀ v ∈ Finset.univ.filter (fun v => graphBadDistance G Bad z v ≤ τ),
      ∃ b ∈ Bad,v ∈ graphHopBall G N b ∧ Real.exp (ν*z v) ≤ Real.exp (ν*τ)*Real.exp (ν*z b) := by
    intro v hv
    obtain ⟨b,hb,hball,hz⟩ := near_bad_hopBall G Bad z ell τ hell hgood v (hreach v) (Finset.mem_filter.mp hv).2
    refine ⟨b,hb,hball,?_⟩
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hν)
    calc
      _ = Real.exp (ν*(z v-z b))*Real.exp (ν*z b) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
  have hh := finite_neighborhood_weight_charge _ Bad (graphHopBall G N) (fun v => Real.exp (ν*z v))
    (Real.exp (ν*τ)) ((K+1)^N) (fun v => Real.exp_nonneg _) (Real.exp_nonneg _)
    (fun b hb => graphHopBall_card G K hdegree N b) hcover
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hh

end
end SilverAudit.Transport
