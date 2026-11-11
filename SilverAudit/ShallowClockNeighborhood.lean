-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowReference

namespace SilverAudit.Shallow
open Silver Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

/-- A fixed numerical neighborhood of the actual silver clocks supplies
every compactness, strict height-margin, and frozen-arc coefficient
condition used in the shallow two-plane construction. -/
theorem shallow_clock_neighborhood (c : ℝ) (hc : 0 ≤ c) :
    ∃ K σ δ : ℝ,1 ≤ K ∧ c ≤ K ∧ 0<σ ∧ 0<δ ∧
      ∀ θ : ClockParam,(∀ i,|θ i-reference i| ≤ δ) →
        (∀ i,0<θ i) ∧ 0<clockHeight θ ∧ 0<clockRatio θ ∧ 0<clockD θ ∧
        0 ≤ normOffsetRatio θ ∧ normOffsetRatio θ ≤ K ∧
        0 ≤ normHeightRatio θ ∧ normHeightRatio θ ≤ K ∧ normHeightRatio θ ≤ 4/7-σ ∧
        0 ≤ normSlopeRatio θ ∧ normSlopeRatio θ ≤ K ∧
        ∀ e : ℝ,0 ≤ e → e ≤ 1/4 → clockRatio θ*(1+e)*θ 4 ≤ clockHeight θ := by
  have hρ := rho_positive
  have hq : 0<rho⁻¹ := inv_pos.mpr hρ
  have hqhalf : rho⁻¹<1/2 := by
    have hm : rho⁻¹*rho=1 := inv_mul_cancel₀ hρ.ne'
    have hp := mul_pos hq (sub_pos.mpr rho_bounds.1)
    nlinarith only [hm,hp]
  let K := c+2
  let σ := (4/7-rho⁻¹)/2
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hcK : c ≤ K := by dsimp [K]; linarith
  have h1K : 1<K := by dsimp [K]; linarith
  have hσ : 0<σ := by dsimp [σ]; linarith
  have hreference : ∀ i : Fin 6,0<reference i := by
    intro i
    fin_cases i
    · change (0:ℝ)<1; norm_num
    · exact hq
    · change (0:ℝ)<1; norm_num
    · change (0:ℝ)<1; norm_num
    · change (0:ℝ)<1; norm_num
    · exact sq_pos_of_pos hρ
  obtain ⟨hcH,hca,hcD,hcr,hcs,hcz,hcf,hcfb⟩ := continuousAt_clock_functions
  have hrr : normOffsetRatio reference<1 := by
    rw [norm_ratios_reference.1]
    exact (div_lt_one (sq_pos_of_pos hρ)).mpr (by nlinarith only [rho_square,hρ])
  have hsr : normHeightRatio reference<4/7-σ := by
    rw [norm_ratios_reference.2.1]
    dsimp only [σ]
    linarith only [hqhalf]
  have hsK : normHeightRatio reference<K := by rw [norm_ratios_reference.2.1]; linarith only [hqhalf,h1K]
  have hzK : normSlopeRatio reference<K := by
    rw [norm_ratios_reference.2.2]
    have hh : 1/rho^2<1 := (div_lt_one (sq_pos_of_pos hρ)).mpr (by nlinarith [rho_bounds.1])
    exact hh.trans h1K
  have hfsmall : frozenRatio reference<3/4 := by
    rw [frozenRatio_reference]
    apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have hcoords : ∀ᶠ θ in nhds reference,∀ i : Fin 6,0<θ i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds (hreference i))
  have hall : ∀ᶠ θ in nhds reference,
      (∀ i,0<θ i) ∧ normOffsetRatio θ<K ∧ normHeightRatio θ<K ∧
        normHeightRatio θ<4/7-σ ∧ normSlopeRatio θ<K ∧ frozenRatio θ<3/4 := by
    filter_upwards [hcoords,hcr.tendsto.eventually (gt_mem_nhds (hrr.trans h1K)),hcs.tendsto.eventually (gt_mem_nhds hsK),
      hcs.tendsto.eventually (gt_mem_nhds hsr),hcz.tendsto.eventually (gt_mem_nhds hzK),hcf.tendsto.eventually (gt_mem_nhds hfsmall)]
      with θ hp hr hs hσ hz hf
    exact ⟨hp,hr,hs,hσ,hz,hf⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨K,σ,δ/2,hK,hcK,hσ,by positivity,fun θ hθ => ?_⟩
  have hd : dist θ reference<δ := (dist_pi_lt_iff hδ).mpr (fun i => by rw [Real.dist_eq]; exact (hθ i).trans_lt (by linarith))
  obtain ⟨hp,hr,hs,hσθ,hz,hf⟩ := hball hd
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have hH : 0<clockHeight θ := add_pos h0 h1
  have ha : 0<clockRatio θ := div_pos h2 h3
  have hD : 0<clockD θ := div_pos (mul_pos h0 (add_pos hH h2)) (mul_pos h1 h2)
  refine ⟨hp,hH,ha,hD,?_,hr.le,?_,hs.le,hσθ.le,?_,hz.le,fun e he heq => ?_⟩
  · exact (div_pos hH (mul_pos (mul_pos h1 ha) hD)).le
  · exact (div_pos h0 (mul_pos h1 hD)).le
  · exact (div_pos (by norm_num) (mul_pos ha hD)).le
  · have hfr : 0 ≤ frozenRatio θ := (div_pos (mul_pos ha h4) hH).le
    have hm := mul_le_mul heq hf.le hfr (by norm_num : (0:ℝ) ≤ 1/4)
    have hsum : (1+e)*frozenRatio θ ≤ 1 := by nlinarith only [hm,hf.le]
    have hmul := (div_le_one hH).mp (show (clockRatio θ*(1+e)*θ 4)/clockHeight θ ≤ 1 by
      have hid : (clockRatio θ*(1+e)*θ 4)/clockHeight θ=(1+e)*frozenRatio θ := by unfold frozenRatio; ring
      rwa [hid])
    exact hmul

end
end SilverAudit.Shallow
