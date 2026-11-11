-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveExcessBudgets

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3800000

/-- The first structural-weight bound, for the intersection of the actual
signed and positive-mass good sets and eta=u^(-a). -/
theorem joint_bad_weight_lemma (D : CounterexampleRanks) (α β c1 θ a : ℝ)
    (hc1 : 0<c1) (hcα : c1<α) (hαβ : α ≤ β) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let T := cartesianTree xs
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp (β*u)-B) →
        (∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ (u^(-a)),T.effectiveWeight B p) ≤
          C*rankW D k*u^(2*a) := by
  obtain ⟨c,hc,hbad⟩ := cartesian_joint_bad_weight
  obtain ⟨P,hP,u1,hu1,hpoint⟩ := pointwise_lemma D α β c1 θ hc1 hcα hαβ hθ hθ1
  let C := 2*P/c
  have hC : 0<C := div_pos (by positivity) hc
  refine ⟨C,hC,max u1 (Real.log 2/c1),hu1.trans (le_max_left _ _),?_⟩
  filter_upwards [hpoint] with k hp
  intro u hu hmargin
  have hu1' : u1 ≤ u := (le_max_left _ _).trans hu
  have huone : 1 ≤ u := hu1.trans hu1'
  have hup : 0<u := by linarith
  have hpad : Real.log 2/c1 ≤ u := (le_max_right _ _).trans hu
  have hB : 2 ≤ Real.exp (c1*u) := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0:ℝ)<2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by have ht := (div_le_iff₀ hc1).mp hpad; linarith)
  have hpt := hp u hu1' hmargin
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  have hT : T.Cartesian := cartesianTree_valid xs
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hBL : B<Real.exp (α*u) := Real.exp_lt_exp.mpr (by nlinarith)
  have hLH : α*u ≤ β*u := mul_le_mul_of_nonneg_right hαβ hup.le
  have hη : 0<u^(-a) := Real.rpow_pos_of_pos hup _
  have hη1 : u^(-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos huone (by linarith)
  dsimp only
  intro l r hl hlr hr
  have hE := effective_excess_budgets xs (α*u) (β*u) B Λ W u P l r hB hΛ hLH hBL hl hr hpt.2.1
  have hEsum : (∑ p ∈ T.effectiveVertexBand B l r,(T.splitExcess p B Λ+T.positivePart.splitExcess p B Λ)) ≤ 2*P*W := by
    rw [Finset.sum_add_distrib]
    linarith only [hE.1,hE.2]
  have hweight := hbad T (T.effectiveVertexBand B l r) B Λ (u^(-a)) (2*P*W) hT hB hΛ hη hη1
    (fun p hp' => (Finset.mem_filter.mp hp').2.1) hEsum
  rw [tolerance_square_inverse u a c (2*P*W) hup] at hweight
  change _ ≤ C*W*u^(2*a)
  convert hweight using 1 <;> dsimp only [C] <;> ring

end
end SilverAudit.Bands
