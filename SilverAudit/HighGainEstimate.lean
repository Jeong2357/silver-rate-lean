-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighScoreLocal

namespace SilverAudit.HighClockMap
open HighParameters HighAffine HighVariation HighNeighborhood Filter
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 0

def withoutGains (c : Coord) : Coord := fun i => if 1 ≤ i.val ∧ i.val < 8 then 0 else c i
def gainSize (c : Coord) : ℝ := ∑ i : Fin 7, |gain c i|
def baseScore (c : Coord) : ℝ :=
  ∑ i : Fin 7, (publishedVariation (gammaRow i)).real/D.real*gain c i

theorem withoutGains_zero (c : Coord) (i : Fin 7) : gain (withoutGains c) i=0 := by
  simp [gain,withoutGains,gammaRow,show i.val+1 < 8 by omega]

theorem withoutGains_norm (c : Coord) : ‖withoutGains c‖ ≤ ‖c‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr
  intro i
  unfold withoutGains
  split_ifs
  · simpa using norm_nonneg c
  · exact norm_le_pi_norm c i

theorem gain_difference (c : Coord) :
    c-withoutGains c=∑ i : Fin 7, gain c i • axis (gammaRow i) 1 := by
  ext j
  fin_cases j <;> simp [withoutGains,gain,axis,gammaRow,Fin.sum_univ_succ]

theorem axis_norm_le (a : Fin 16) : ‖axis a 1‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  simp only [axis]
  split_ifs <;> norm_num

theorem gain_difference_norm (c : Coord) : ‖c-withoutGains c‖ ≤ gainSize c := by
  rw [gain_difference]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (axis_norm_le _) (abs_nonneg _)).trans_eq (mul_one _)

theorem selected_derivative (κ : ℝ) (c : Coord) :
    (fderiv ℝ (score (signSeed κ (selectSign (gain c)))) 0) (c-withoutGains c) =
      baseScore c+(κ/D.real)*gainSize c := by
  rw [gain_difference,map_sum]
  simp only [map_smul,score_axis_derivative,smul_eq_mul]
  unfold baseScore gainSize
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := selected_sign_matches_absolute (gain c) i
  calc
    _ = (publishedVariation (gammaRow i)).real/D.real*gain c i+
        (κ/D.real)*(signValue (selectSign (gain c)) i*gain c i) := by ring
    _ = _ := by rw [h]

/-- A common neighborhood for every sign branch, including an actual positive
gain margin. All finite feasibility conditions are retained in this neighborhood. -/
theorem uniform_gain_score_family : ∃ κ > 0, ∃ δ > 0, ∀ c : Coord, ‖c‖ < δ →
    let σ := selectSign (gain c)
    (∀ τ : Sign, ParametersPositive (parameters c) ∧
      FiniteConditions (parameters c) (solution (signSeed κ τ) (parameters c))) ∧
    baseScore c+(κ/(2*D.real))*gainSize c ≤ score (signSeed κ σ) c := by
  obtain ⟨κ,hκ,r,hr,hfam⟩ := uniform_positive_finite_family
  let ε := κ/(2*D.real)
  have hε : 0 < ε := div_pos hκ (mul_pos (by norm_num) D_positive)
  choose radius hrad hinc using fun σ : Sign => score_uniform_increment κ σ hε
  have hb : ∀ᶠ c : Coord in nhds 0, ∀ σ : Sign, ‖c‖ < radius σ := by
    apply Filter.eventually_all.mpr
    intro σ
    exact Metric.eventually_nhds_iff.mpr ⟨radius σ,hrad σ,fun _ hx => by simpa using hx⟩
  have hc : ∀ᶠ c : Coord in nhds 0, dist (parameters c) HighParameters.reference < r := by
    have h : ContinuousAt parameters 0 := parameters_contDiff.continuous.continuousAt
    have ht := h.tendsto
    rw [parameters_zero] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hbox⟩ := Metric.eventually_nhds_iff.mp (hb.and hc)
  refine ⟨κ,hκ,δ,hδ,fun c hcn => ?_⟩
  let σ := selectSign (gain c)
  have hcn' : dist c 0 < δ := by simpa using hcn
  have hbn : ‖withoutGains c‖ < δ := (withoutGains_norm c).trans_lt hcn
  have hbn' : dist (withoutGains c) 0 < δ := by simpa using hbn
  have hbf := (hfam σ).2 (parameters (withoutGains c)) (hbox hbn').2
  refine ⟨fun τ => ⟨((hfam τ).2 (parameters c) (hbox hcn').2).1,
    ((hfam τ).2 (parameters c) (hbox hcn').2).2.1⟩,?_⟩
  have hz : score (signSeed κ σ) (withoutGains c)=0 :=
    gainfree_logScore _ _ hbf.1 hbf.2.1
      (parameters_gainfree _ (withoutGains_zero c))
  have h := hinc σ (withoutGains c) c ((hbox hbn').1 σ) ((hbox hcn').1 σ)
  have he : |score (signSeed κ σ) c-(baseScore c+(κ/D.real)*gainSize c)| ≤ ε*gainSize c := by
    rw [hz,sub_zero,selected_derivative] at h
    exact h.trans (mul_le_mul_of_nonneg_left (gain_difference_norm c) hε.le)
  have hh := (abs_le.mp he).1
  have hk : κ/D.real=2*ε := by dsimp [ε]; ring
  rw [hk] at hh
  change baseScore c+ε*gainSize c ≤ _
  linarith

theorem uniform_gain_score : ∃ κ > 0, ∃ δ > 0, ∀ c : Coord, ‖c‖ < δ →
    let σ := selectSign (gain c)
    ParametersPositive (parameters c) ∧
    FiniteConditions (parameters c) (solution (signSeed κ σ) (parameters c)) ∧
    baseScore c+(κ/(2*D.real))*gainSize c ≤ score (signSeed κ σ) c := by
  obtain ⟨κ,hκ,δ,hδ,hf⟩ := uniform_gain_score_family
  refine ⟨κ,hκ,δ,hδ,fun c hc => ?_⟩
  have h := hf c hc
  exact ⟨(h.1 (selectSign (gain c))).1,(h.1 (selectSign (gain c))).2,h.2⟩

end
end SilverAudit.HighClockMap
