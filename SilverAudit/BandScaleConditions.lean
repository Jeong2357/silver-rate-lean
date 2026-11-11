-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ProportionalRankMargin

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- The phi padding comparison and small-pad threshold inequalities hold
uniformly at every sufficiently large band scale. -/
theorem band_scale_conditions (α c1 : ℝ) (hc1 : 0 < c1) (hc1α : c1 < α) :
    ∃ F : ℝ,0 < F ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ u : ℝ,u0 ≤ u →
      2 ≤ Real.exp (c1*u) ∧ 2*Real.exp (c1*u) ≤ Real.exp (α*u) ∧
      (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+F/u)*(s+Real.exp (c1*u))) := by
  obtain ⟨C,hC,X0,hX0,hphi⟩ := ArcCost.phi_padded_upper
  let F := C/(2*c1)
  have hF : 0 < F := div_pos hC (by linarith)
  have hB := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc1)
  have hX : Tendsto (fun u : ℝ => 2*c1*u) atTop atTop := tendsto_id.const_mul_atTop (by linarith : 0 < 2*c1)
  have hratio : Tendsto (fun u : ℝ => 2*Real.exp ((c1-α)*u)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hc1α))
    have hh' := hh.const_mul (2 : ℝ)
    simp only [mul_zero] at hh'
    apply hh'.congr'
    apply Eventually.of_forall
    intro u
    change 2*Real.exp (-((α-c1)*u))=2*Real.exp ((c1-α)*u)
    rw [show -((α-c1)*u)=(c1-α)*u by ring]
  have hevent := ((hB.eventually_ge_atTop 2).and (hX.eventually_ge_atTop X0)).and
    ((hratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨u0,hu0⟩ := eventually_atTop.mp hevent
  refine ⟨F,hF,max u0 1,le_max_right _ _,fun u hu => ?_⟩
  have hs := hu0 u ((le_max_left _ _).trans hu)
  have hu1 : 1 ≤ u := (le_max_right u0 1).trans hu
  have hup : 0 < u := by linarith
  refine ⟨hs.1.1,?_,?_⟩
  · have hh := mul_lt_mul_of_pos_right hs.2.1 (Real.exp_pos (α*u))
    have he : Real.exp ((c1-α)*u)*Real.exp (α*u)=Real.exp (c1*u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc,he] at hh
    linarith
  · intro s hs0
    have hh := hphi (2*c1*u) hs.1.2 s hs0
    have hp : (2*c1*u)/2=c1*u := by ring
    have hf : C/(2*c1*u)=F/u := by dsimp only [F]; ring
    rw [hp,hf] at hh
    exact hh

/-- The effective log threshold differs from the raw log threshold by at
most log 2 whenever the band pad is at most half the threshold. -/
theorem effective_log_threshold_bounds (x B : ℝ) (hB : 0 ≤ B) (hhalf : 2*B ≤ Real.exp x) :
    x-Real.log 2 ≤ Real.log (Real.exp x-B) ∧ Real.log (Real.exp x-B) ≤ x := by
  have he := Real.exp_pos x
  have hdiff : 0 < Real.exp x-B := by linarith
  have hlow := Real.log_le_log (div_pos he (by norm_num : (0 : ℝ) < 2))
    (show Real.exp x/2 ≤ Real.exp x-B by linarith)
  rw [Real.log_div he.ne' (by norm_num : (2 : ℝ) ≠ 0),Real.log_exp] at hlow
  have hhigh := Real.log_le_log hdiff (show Real.exp x-B ≤ Real.exp x by linarith)
  rw [Real.log_exp] at hhigh
  exact ⟨hlow,hhigh⟩

end
end SilverAudit.Bands
