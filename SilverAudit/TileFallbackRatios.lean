-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileExteriorMass

namespace SilverAudit.Tiles
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 5600000

theorem sourceReference_formula : sourceReference=Real.sqrt 2*rho⁻¹^2 := by
  have heq : 1+rho⁻¹=Real.sqrt 2 := by rw [Shallow.inverse_rho_identity]; unfold rho; ring
  unfold sourceReference
  rw [heq]

/-- The already proved shallow asymptotic supplies both sides of the
literal retained-source height ratio using just its three good pivots. -/
theorem actual_fallback_source_bounds (t : ℝ) (ht : 0<t) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (r : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsGood r B Λ η → T.IsGood (r++[false]) B Λ η → T.IsGood (r++[true]) B Λ η →
      terminalPathPadding r Λ=0 →
      B/(T.vertexValue r-B) ≤ η → B/(T.vertexValue (r++[false])-B) ≤ η →
      B/(T.vertexValue (r++[true])-B) ≤ η →
      sourceReference/2 ≤ tileSourceHeight T r/T.intervalMass r ∧
        tileSourceHeight T r/T.intervalMass r ≤ sourceReference+t := by
  have hs := shape_reference_positive.2.1
  let ε := min (sourceReference/2) t
  have hε : 0<ε := lt_min (by linarith) ht
  obtain ⟨δ0,hδ0,hheight⟩ := Shallow.actual_fallback_height_ratio ε hε
  let δ := min δ0 (1/2)
  refine ⟨δ,lt_min hδ0 (by norm_num),min_le_right _ _,?_⟩
  intro T r B Λ η hB hΛ hη hηδ hr hL hR hterm hpad hpadL hpadR
  have hh := hheight T r B Λ η hB hΛ hη (hηδ.trans (min_le_left _ _)) hr hL hR hterm hpad hpadL hpadR
  simp only [List.append_assoc,List.singleton_append] at hh
  change |tileSourceHeight T r/T.intervalMass r-Real.sqrt 2*rho⁻¹^2|<ε at hh
  rw [← sourceReference_formula] at hh
  have he1 : ε ≤ sourceReference/2 := min_le_left _ _
  have he2 : ε ≤ t := min_le_right _ _
  exact ⟨by linarith only [(abs_lt.mp hh).1,he1],by linarith only [(abs_lt.mp hh).2,he2]⟩

theorem good_mass_ge_half_scale (T : ScheduleTree) (r : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hηhalf : η ≤ 1/2) (hg : T.IsGood r B Λ η) :
    (T.vertexValue r-B)/2 ≤ T.intervalMass r := by
  have ht : 0<T.vertexValue r-B := sub_pos.mpr hg.1
  have hd := T.record_good_debt_small r B Λ η hB hΛ (by linarith) hg
  have hdh := hd.trans (mul_le_mul_of_nonneg_right hηhalf ht.le)
  have hk : (T.vertexValue r-B)/2 ≤ T.virtualPivot r := by
    unfold ScheduleTree.virtualPivot
    linarith only [hdh,hB]
  have hs := (T.record_virtual_split r B Λ η hB hΛ (by linarith) hg).2.1
  have hM : T.virtualPivot r ≤ T.intervalMass r := by
    linarith only [hs,(Shallow.intervalMass_positive T (r++[false])).le,(Shallow.intervalMass_positive T (r++[true])).le]
  exact hk.trans hM

def nearbySourceConstant (L : ℝ) : ℝ := sourceReference*Real.exp (-L)/8

theorem nearbySourceConstant_positive (L : ℝ) : 0<nearbySourceConstant L :=
  div_pos (mul_pos shape_reference_positive.2.1 (Real.exp_pos _)) (by norm_num)

/-- A following good gap at bounded logarithmic distance has a retained
shallow source of a fixed positive size relative to the original step. -/
theorem nearby_fallback_height_lower (T : ScheduleTree) (v r : List Bool) (B Λ η H L : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hηhalf : η ≤ 1/2)
    (hv : T.IsGood v B Λ η) (hr : T.IsGood r B Λ η)
    (hpad : B/(T.vertexValue v-B) ≤ η)
    (hlog : Real.log (T.vertexValue v-B)-L ≤ Real.log (T.vertexValue r-B))
    (hsource : sourceReference/2 ≤ H/T.intervalMass r) :
    nearbySourceConstant L*T.vertexValue v ≤ H := by
  have htv : 0<T.vertexValue v-B := sub_pos.mpr hv.1
  have htr : 0<T.vertexValue r-B := sub_pos.mpr hr.1
  have hBtv := (div_le_iff₀ htv).mp (hpad.trans (show η ≤ 1 by linarith))
  have hvscale : T.vertexValue v ≤ 2*(T.vertexValue v-B) := by linarith only [hBtv]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub,Real.exp_log htv,Real.exp_log htr] at he
  have hsc : Real.exp (-L)*(T.vertexValue v-B) ≤ T.vertexValue r-B := by
    calc
      _ = (T.vertexValue v-B)/Real.exp L := by rw [Real.exp_neg]; ring
      _ ≤ _ := he
  have hMr := good_mass_ge_half_scale T r B Λ η hB hΛ hηhalf hr
  have hs := shape_reference_positive.2.1
  calc
    nearbySourceConstant L*T.vertexValue v ≤ nearbySourceConstant L*(2*(T.vertexValue v-B)) :=
      mul_le_mul_of_nonneg_left hvscale (nearbySourceConstant_positive L).le
    _ = (sourceReference/4)*(Real.exp (-L)*(T.vertexValue v-B)) := by unfold nearbySourceConstant; ring
    _ ≤ (sourceReference/4)*(T.vertexValue r-B) := mul_le_mul_of_nonneg_left hsc (by positivity)
    _ = (sourceReference/2)*((T.vertexValue r-B)/2) := by ring
    _ ≤ (sourceReference/2)*T.intervalMass r := mul_le_mul_of_nonneg_left hMr (by positivity)
    _ ≤ H := (le_div_iff₀ (Shallow.intervalMass_positive T r)).mp hsource

end
end SilverAudit.Tiles
