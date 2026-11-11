-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodShallowClocks

namespace SilverAudit.Shallow
open Silver Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

def ClockConditions (θ : ClockParam) (K σ : ℝ) : Prop :=
  (∀ i,0<θ i) ∧ 0<clockHeight θ ∧ 0<clockRatio θ ∧ 0<clockD θ ∧
    0 ≤ normOffsetRatio θ ∧ normOffsetRatio θ ≤ K ∧
    0 ≤ normHeightRatio θ ∧ normHeightRatio θ ≤ K ∧ normHeightRatio θ ≤ 4/7-σ ∧
    0 ≤ normSlopeRatio θ ∧ normSlopeRatio θ ≤ K ∧
    ∀ e : ℝ,0 ≤ e → e ≤ 1/4 → clockRatio θ*(1+e)*θ 4 ≤ clockHeight θ

theorem actual_good_shallow_neighborhood (c : ℝ) (hc : 0 ≤ c) :
    ∃ K σ δ : ℝ,1 ≤ K ∧ c ≤ K ∧ 0<σ ∧ 0<δ ∧ δ ≤ 1/2 ∧
      ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
        2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
        T.IsGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
        terminalPathPadding p Λ=0 →
        B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
        B/(T.vertexValue (p++[true])-B) ≤ η → ClockConditions (actualClocks T p B) K σ := by
  obtain ⟨K,σ,ε,hK,hcK,hσ,hε,hbox⟩ := shallow_clock_neighborhood c hc
  obtain ⟨C,δ0,hC,hδ0,hδhalf,hclocks⟩ := actual_good_shallow_clocks
  let δ := min δ0 (ε/C)
  refine ⟨K,σ,δ,hK,hcK,hσ,lt_min hδ0 (div_pos hε hC),(min_le_left _ _).trans hδhalf,
    fun T p B Λ η hB hΛ hη hηδ hp hL hR hterm hpad hpadL hpadR => ?_⟩
  have hsmall := hclocks T p B Λ η hB hΛ hη (hηδ.trans (min_le_left _ _)) hp hL hR hterm hpad hpadL hpadR
  have hηε : C*η ≤ ε := by
    have hh := (le_div_iff₀ hC).mp (hηδ.trans (min_le_right _ _))
    nlinarith only [hh]
  exact hbox _ (fun i => (hsmall i).trans hηε)

/-- The literal source interface height has the exact asymptotic constant
sqrt(2)*q² relative to the original interval mass. -/
theorem actual_fallback_height_ratio (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
      terminalPathPadding p Λ=0 →
      B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
      B/(T.vertexValue (p++[true])-B) ≤ η →
      |(T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false]))/T.intervalMass p-
        Real.sqrt 2*rho⁻¹^2|<ε := by
  obtain ⟨C,δ0,hC,hδ0,hδhalf,hclocks⟩ := actual_good_shallow_clocks
  have hcont := continuousAt_clock_functions.2.2.2.2.2.2.2
  have hev : ∀ᶠ θ in nhds reference,
      |fallbackHeightRatio θ-Real.sqrt 2*rho⁻¹^2|<ε := by
    have hh := hcont.tendsto.eventually (Metric.ball_mem_nhds (fallbackHeightRatio reference) hε)
    simpa only [Metric.mem_ball,Real.dist_eq,fallbackHeightRatio_reference] using hh
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ := min δ0 (r/(2*C))
  refine ⟨δ,lt_min hδ0 (div_pos hr (by positivity)),fun T p B Λ η hB hΛ hη hηδ hp hL hR hterm hpad hpadL hpadR => ?_⟩
  have hsmall := hclocks T p B Λ η hB hΛ hη (hηδ.trans (min_le_left _ _)) hp hL hR hterm hpad hpadL hpadR
  have hηr : C*η<r := by
    have hh := (le_div_iff₀ (by positivity : 0<2*C)).mp (hηδ.trans (min_le_right _ _))
    nlinarith only [hh,hr]
  have hd : dist (actualClocks T p B) reference<r :=
    (dist_pi_lt_iff hr).mpr (fun i => by rw [Real.dist_eq]; exact (hsmall i).trans_lt hηr)
  have hh := hball hd
  have ht : T.vertexValue p-B ≠ 0 := (sub_pos.mpr hp.1).ne'
  have hM : T.intervalMass p ≠ 0 := by
    unfold ScheduleTree.intervalMass
    have hh := SignedIntervals.prefixMax_nonneg (T.descend p).schedule
    linarith only [hh]
  have hid : fallbackHeightRatio (actualClocks T p B)=
      (T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false]))/T.intervalMass p := by
    change (T.intervalMass ((p++[false])++[false])/(T.vertexValue p-B)+
      T.virtualPivot (p++[false])/(T.vertexValue p-B))/(T.intervalMass p/(T.vertexValue p-B))=_
    field_simp
    <;> ring
  rwa [hid] at hh

end
end SilverAudit.Shallow
