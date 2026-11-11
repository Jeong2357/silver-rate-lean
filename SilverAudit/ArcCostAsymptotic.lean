-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostEstimates
import SilverAudit.ArcCostDenominator

namespace SilverAudit.ArcCost
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem scaled_exponential_limit :
    Tendsto (fun u : ℝ => (16/Real.pi^2)*u^3*Real.exp (-u/2)) atTop (nhds 0) := by
  have hhalf : Tendsto (fun u : ℝ => u/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hhalf
  have hh := h.const_mul (8*(16/Real.pi^2))
  convert! hh using 1
  · ext u
    simp only [Function.comp_apply]
    have he : -(u/2)=-u/2 := by ring
    rw [he]
    ring
  · ring

theorem padding_exponential_choice (u : ℝ) (hu : 0 < u) (k : Curvature) (hk : k.val=Real.pi/u) :
    padding k ≤ (16/Real.pi^2)*u^2*Real.exp (u/2) := by
  have h := padding_upper k
  have hpi := Real.pi_pos.ne'
  rw [hk] at h
  have he : Real.pi/(2*(Real.pi/u))=u/2 := by field_simp <;> ring
  rw [he] at h
  calc
    padding k ≤ 16*(Real.pi/u)⁻¹^2*Real.exp (u/2) := h
    _ = _ := by field_simp <;> ring

theorem phi_exponential_eventually :
    ∀ᶠ u : ℝ in atTop, phi (Real.exp u) ≤ Real.exp u*(1+(6*Real.pi+1)/u) := by
  have hev : ∀ᶠ u : ℝ in atTop, (16/Real.pi^2)*u^3*Real.exp (-u/2) ≤ 1 :=
    (scaled_exponential_limit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  filter_upwards [hev,eventually_ge_atTop (max 1 (16*Real.pi))] with u hsmall hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hupi : 16*Real.pi ≤ u := (le_max_right _ _).trans hu
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let k : Curvature := ⟨Real.pi/u,div_pos Real.pi_pos hup,
    (div_le_iff₀ hup).mpr (by linarith)⟩
  have hpad := padding_exponential_choice u hup k rfl
  have hprod := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos u).le
  have he : ((16/Real.pi^2)*u^3*Real.exp (-u/2))*Real.exp u=
      ((16/Real.pi^2)*u^2*Real.exp (u/2))*u := by
    rw [mul_assoc ((16/Real.pi^2)*u^3) (Real.exp (-u/2)) (Real.exp u),← Real.exp_add]
    have hh : -u/2+u=u/2 := by ring
    rw [hh]
    ring
  rw [he,one_mul] at hprod
  have hpad' : padding k ≤ Real.exp u/u := by
    apply (le_div_iff₀ hup).mpr
    exact (mul_le_mul_of_nonneg_right hpad hup.le).trans hprod
  have hc := c_upper k
  have hc' : c k ≤ 1+3*Real.pi/u := by
    change c k ≤ 1+3*Real.pi/u
    convert hc using 1 <;> ring
  have hφ := phi_le (Real.exp u) (Real.exp_pos u).le k
  have hbound : affineCost k (Real.exp u) ≤ (1+3*Real.pi/u)*(Real.exp u+Real.exp u/u) := by
    apply mul_le_mul hc' (add_le_add le_rfl hpad') _ (by positivity)
    have hp := padding_ge_two k
    linarith [Real.exp_pos u]
  have hlast : (1+3*Real.pi/u)*(Real.exp u+Real.exp u/u) ≤
      Real.exp u*(1+(6*Real.pi+1)/u) := by
    have hh : Real.exp u*(1+(6*Real.pi+1)/u)-(1+3*Real.pi/u)*(Real.exp u+Real.exp u/u)=
        Real.exp u*(3*Real.pi*(u-1)/u^2) := by field_simp <;> ring
    have hn : 0 ≤ Real.exp u*(3*Real.pi*(u-1)/u^2) := by positivity
    linarith
  exact hφ.trans (hbound.trans hlast)

/-- The logarithmic overhead bound is uniform for every sufficiently large
positive mass, and is obtained from actual admissible curvature choices. -/
theorem phi_asymptotic_upper : ∃ C > 0, ∃ s₀ > 0, ∀ s : ℝ, s₀ ≤ s →
    phi s ≤ s*(1+C/Real.log s) := by
  obtain ⟨u₀,hu₀⟩ := eventually_atTop.mp phi_exponential_eventually
  refine ⟨6*Real.pi+1,by positivity,Real.exp (max u₀ 1),Real.exp_pos _,fun s hs => ?_⟩
  have hsp : 0 < s := (Real.exp_pos _).trans_le hs
  have hlog : max u₀ 1 ≤ Real.log s := (Real.le_log_iff_exp_le hsp).mpr hs
  have h := hu₀ (Real.log s) ((le_max_left _ _).trans hlog)
  simpa only [Real.exp_log hsp] using h

end
end SilverAudit.ArcCost
