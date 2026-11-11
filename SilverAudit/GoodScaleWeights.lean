-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodScaleRatio

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 1000000

/-- Converting a small ratio error into the logarithmic scale and nu-weight
errors, using the actual exponential and the actual silver identity q^nu=1/2. -/
theorem scale_log_weight (γ : ℝ) (hγ : 0 < γ) : ∃ D > 0, ∃ δ > 0,
    ∀ tp tc η : ℝ, 0 < tp → 0 < tc → 0 ≤ η → η ≤ δ →
      |tc/tp-rho⁻¹| ≤ γ*η →
      |Real.log tp-Real.log tc-Real.log rho| ≤ D*η ∧
      |tc^nu/tp^nu-1/2| ≤ D*η := by
  let q := rho⁻¹
  let D := 2*rho*γ
  have hq : 0 < q := inv_pos.mpr rho_positive
  have hD : 0 < D := mul_pos (by linarith [rho_positive]) hγ
  let δ := min (q/(2*γ)) (1/D)
  have hδ : 0 < δ := lt_min (div_pos hq (by linarith)) (one_div_pos.mpr hD)
  refine ⟨D,hD,δ,hδ,fun tp tc η htp htc hη hηδ hclose => ?_⟩
  let r := tc/tp
  have hr : 0 < r := div_pos htc htp
  have hηq : γ*η ≤ q/2 := by
    have h := (le_div_iff₀ (show 0 < 2*γ by linarith)).mp (hηδ.trans (min_le_left _ _))
    nlinarith
  have hηD : D*η ≤ 1 := by
    have h := (le_div_iff₀ hD).mp (hηδ.trans (min_le_right _ _))
    nlinarith
  have hrq : q/2 ≤ r := by
    have h := (abs_le.mp hclose).1
    change -(γ*η) ≤ r-q at h
    linarith
  have hlog : |Real.log (r/q)| ≤ D*η := by
    have h := Calculus.log_ratio_bound r q hq hrq
    have hscale := mul_le_mul_of_nonneg_left hclose (show 0 ≤ 2/q by positivity)
    have hcoef : (2/q)*γ=D := by dsimp [q,D]; field_simp <;> ring
    have hscale' : (2/q)*|r-q| ≤ D*η := by
      rw [← hcoef]
      nlinarith [hscale]
    exact h.trans hscale'
  have hy : Real.log tp-Real.log tc-Real.log rho= -Real.log (r/q) := by
    change Real.log tp-Real.log tc-Real.log rho= -Real.log ((tc/tp)/(rho⁻¹))
    rw [Real.log_div (div_pos htc htp).ne' (inv_pos.mpr rho_positive).ne',
      Real.log_div htc.ne' htp.ne',Real.log_inv]
    ring
  refine ⟨?_,?_⟩
  · rw [hy,abs_neg]
    exact hlog
  · have hu : |nu*Real.log (r/q)| ≤ D*η := by
      rw [abs_mul,abs_of_pos nu_positive]
      nlinarith [mul_nonneg (show 0 ≤ 1-nu by linarith [nu_lt_one]) (abs_nonneg (Real.log (r/q)))]
    have hexp := Real.abs_exp_sub_one_le (hu.trans hηD)
    have hrEq : r=q*(r/q) := by field_simp
    have hpow : r^nu=(1/2)*Real.exp (nu*Real.log (r/q)) := by
      calc
        _ = (q*(r/q))^nu := congrArg (fun s : ℝ => s^nu) hrEq
        _ = q^nu*(r/q)^nu := Real.mul_rpow hq.le (div_pos hr hq).le
        _ = _ := by
          rw [show q^nu=1/2 from inverse_rho_rpow_nu,Real.rpow_def_of_pos (div_pos hr hq)]
          rw [mul_comm (Real.log (r/q)) nu]
    have hweight : tc^nu/tp^nu=r^nu := (Real.div_rpow htc.le htp.le nu).symm
    rw [hweight,hpow]
    have he : (1/2 : ℝ)*Real.exp (nu*Real.log (r/q))-1/2=
        (1/2)*(Real.exp (nu*Real.log (r/q))-1) := by ring
    rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    nlinarith

/-- The quantitative parent/child conclusions of the good-edges lemma. -/
theorem good_edge_scales : ∃ C > 0, ∃ δ > 0,
    ∀ Z tp tc η : ℝ, 0 < Z → 0 < tp → 0 < tc → 0 ≤ η → η ≤ δ →
      |Z/tp-rho| ≤ 2*rho*η → |Z/tc-rho^2| ≤ goodMassConstant*η →
      |tc/tp-rho⁻¹| ≤ C*η ∧
      |Real.log tp-Real.log tc-Real.log rho| ≤ C*η ∧
      |tc^nu/tp^nu-1/2| ≤ C*η := by
  obtain ⟨δR,hδR,hR⟩ := good_scale_ratio
  obtain ⟨D,hD,δW,hδW,hW⟩ := scale_log_weight edgeRatioConstant edgeRatioConstant_positive
  let C := max edgeRatioConstant D
  let δ := min δR δW
  refine ⟨C,lt_of_lt_of_le edgeRatioConstant_positive (le_max_left _ _),δ,lt_min hδR hδW,
    fun Z tp tc η hZ htp htc hη hηδ hparent hchild => ?_⟩
  have hratio := hR Z tp tc η hZ htp htc hη (hηδ.trans (min_le_left _ _)) hparent hchild
  obtain ⟨hlog,hweight⟩ := hW tp tc η htp htc hη (hηδ.trans (min_le_right _ _)) hratio
  have hC1 := mul_le_mul_of_nonneg_right (le_max_left edgeRatioConstant D) hη
  have hC2 := mul_le_mul_of_nonneg_right (le_max_right edgeRatioConstant D) hη
  exact ⟨hratio.trans hC1,hlog.trans hC2,hweight.trans hC2⟩

end
end SilverAudit.Bands
