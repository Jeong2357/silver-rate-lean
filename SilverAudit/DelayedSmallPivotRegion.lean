-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DelayedSplitCoercivity

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 3600000

theorem good_parent_mass_upper : ∃ δ : ℝ,0<δ ∧ ∀ η : ℝ,0 ≤ η → η ≤ δ →
    ∀ P : GoodPivot η,P.z ≤ (rho^2+1)*P.t := by
  let δ := min 1 (1/goodMassConstant)
  have hδ : 0<δ := lt_min (by norm_num) (div_pos (by norm_num) goodMassConstant_positive)
  refine ⟨δ,hδ,fun η hη hηδ P => ?_⟩
  have hη1 : η ≤ 1 := hηδ.trans (min_le_left _ _)
  have hηK : goodMassConstant*η ≤ 1 := by
    have ht := (le_div_iff₀ goodMassConstant_positive).mp (hηδ.trans (min_le_right _ _))
    nlinarith
  have hh := (good_parent_mass P.a P.b P.t P.z P.ell η P.a_positive P.b_positive P.scale_positive
    hη hη1 P.log_bound ⟨P.deficit_nonnegative,P.deficit_small⟩ P.parent_identity).2.2
  have hratio : P.z/P.t ≤ rho^2+1 := by linarith [(abs_le.mp hh).2]
  exact (div_le_iff₀ P.scale_positive).mp hratio

/-- Along a delayed descent, every selected interval still above half its
initial mass is nongood, and its actual excess pays its positive mass drop.
Both constants are universal and are proved from literal split masses. -/
theorem small_pivot_region : ∃ ε δ c : ℝ,0<ε ∧ ε ≤ 1/4 ∧ 0<δ ∧ 0<c ∧
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η S : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0<S → B<T.vertexValue p →
      S/2 ≤ T.paddedMass p B Λ → T.vertexValue p-B ≤ ε*S →
      ¬T.IsGood p B Λ η ∧
      c*max ((T.paddedMass p B Λ)^nu-
        (max (T.paddedMass (p++[false]) B Λ) (T.paddedMass (p++[true]) B Λ))^nu) 0 ≤
        T.splitExcess p B Λ := by
  obtain ⟨M,c,hM,hc,hcoercive⟩ := small_pivot_descent
  obtain ⟨δ,hδ,hgood⟩ := good_parent_mass_upper
  let ε := min (1/4) (min (1/(8*M)) (1/(8*(rho^2+1))))
  have hρ : 0<rho^2+1 := by positivity
  have hε : 0<ε := lt_min (by norm_num) (lt_min (div_pos (by norm_num) (by positivity))
    (div_pos (by norm_num) (by positivity)))
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hMε : M*ε ≤ 1/8 := by
    have hle : ε ≤ 1/(8*M) := (min_le_right _ _).trans (min_le_left _ _)
    have ht := (le_div_iff₀ (by positivity : 0<8*M)).mp hle
    nlinarith
  have hρε : (rho^2+1)*ε ≤ 1/8 := by
    have hle : ε ≤ 1/(8*(rho^2+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have ht := (le_div_iff₀ (by positivity : 0<8*(rho^2+1))).mp hle
    nlinarith
  refine ⟨ε,δ,c,hε,hε1,hδ,hc,fun T p B Λ η S hB hΛ hη hηδ hS hstep hzhalf htε => ?_⟩
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hstep
  let a := T.paddedMass (p++[false]) B Λ
  let b := T.paddedMass (p++[true]) B Λ
  let t := T.vertexValue p-B
  let z := T.paddedMass p B Λ
  have hmax : S/8 ≤ max a b := by
    have hm1 := le_max_left a b
    have hm2 := le_max_right a b
    change z ≤ a+b+t at hz
    change S/2 ≤ z at hzhalf
    change t ≤ ε*S at htε
    nlinarith only [hm1,hm2,hz,hzhalf,htε,mul_le_mul_of_nonneg_right hε1 hS.le]
  have hMt : M*t ≤ max a b := by
    have h1 := mul_le_mul_of_nonneg_left htε hM.le
    have h2 := mul_le_mul_of_nonneg_right hMε hS.le
    nlinarith only [h1,h2,hmax]
  refine ⟨?_,hcoercive a b t z ha hb ht haz hz hMt⟩
  intro hg
  have hupper := hgood η hη hηδ (T.goodPivot p B Λ η hB hΛ hg)
  change z ≤ (rho^2+1)*t at hupper
  have hsmall := mul_le_mul_of_nonneg_left htε hρ.le
  have hsmall' := mul_le_mul_of_nonneg_right hρε hS.le
  nlinarith only [hS,hzhalf,hupper,hsmall,hsmall']

end
end SilverAudit.Bands
