-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileChainInterfaces

namespace SilverAudit.Tiles
open Bands Silver Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5400000

def phaseReference : ℝ := (1+rho⁻¹)⁻¹
def sourceReference : ℝ := (1+rho⁻¹)*rho⁻¹^2
def pivotReference : ℝ := rho⁻¹^2
def rawPhaseRatio (x : RawClocks) : ℝ := x.1 6/(x.1 5+x.2.1 2)
def rawSourceRatio (x : RawClocks) : ℝ := (x.1 3+x.2.1 1)/x.1 0
def rawPivotRatio (x : RawClocks) : ℝ := x.2.1 0/x.1 0
def tilePhaseRatio (T : ScheduleTree) (v : List Bool) : ℝ := clockMass T v 6/(clockMass T v 5+clockPivot T v 2)

theorem shape_reference_positive : 0<phaseReference ∧ 0<sourceReference ∧ 0<pivotReference := by
  have hq := inv_pos.mpr rho_positive
  exact ⟨inv_pos.mpr (by linarith),mul_pos (by linarith) (sq_pos_of_pos hq),sq_pos_of_pos hq⟩

theorem shape_reference_product : phaseReference*sourceReference/pivotReference=1 := by
  unfold phaseReference sourceReference pivotReference
  field_simp [rho_positive.ne',show 1+rho⁻¹ ≠ 0 by have hq := inv_pos.mpr rho_positive; linarith]
  exact div_self (by linarith [rho_positive])

theorem raw_shape_reference : rawPhaseRatio rawReference=phaseReference ∧
    rawSourceRatio rawReference=sourceReference ∧ rawPivotRatio rawReference=pivotReference := by
  constructor
  · change 1/(1+rho⁻¹)=(1+rho⁻¹)⁻¹
    exact one_div _
  constructor
  · change (1+rho⁻¹)/rho^2=(1+rho⁻¹)*rho⁻¹^2
    field_simp [rho_positive.ne']
  · change 1/rho^2=rho⁻¹^2
    field_simp [rho_positive.ne']

theorem raw_shape_continuousAt : ContinuousAt rawPhaseRatio rawReference ∧
    ContinuousAt rawSourceRatio rawReference ∧ ContinuousAt rawPivotRatio rawReference := by
  have hm (i : Fin 15) : ContinuousAt (fun x : RawClocks => x.1 i) rawReference :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hk (i : Fin 7) : ContinuousAt (fun x : RawClocks => x.2.1 i) rawReference :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt
  have hsum : rawReference.1 5+rawReference.2.1 2 ≠ 0 := by
    change 1+rho⁻¹ ≠ 0
    have hq := inv_pos.mpr rho_positive
    linarith
  have hmass : rawReference.1 0 ≠ 0 := (sq_pos_of_pos rho_positive).ne'
  exact ⟨(hm 6).div ((hm 5).add (hk 2)) hsum,((hm 3).add (hk 1)).div (hm 0) hmass,(hk 0).div (hm 0) hmass⟩

theorem rawPhaseRatio_actual (T : ScheduleTree) (v : List Bool) (B : ℝ) (ht : T.vertexValue v-B ≠ 0) :
    rawPhaseRatio (actualRaw T v B)=tilePhaseRatio T v := by
  change (clockMass T v 6/(T.vertexValue v-B))/
    (clockMass T v 5/(T.vertexValue v-B)+clockPivot T v 2/(T.vertexValue v-B))=_
  rw [← add_div,div_div_div_cancel_right₀ ht]
  rfl

theorem rawSourceRatio_actual (T : ScheduleTree) (v : List Bool) (B : ℝ) (ht : T.vertexValue v-B ≠ 0) :
    rawSourceRatio (actualRaw T v B)=tileSourceHeight T v/T.intervalMass v := by
  change (clockMass T v 3/(T.vertexValue v-B)+clockPivot T v 1/(T.vertexValue v-B))/
    (T.intervalMass (v++[])/(T.vertexValue v-B))=_
  rw [List.append_nil,← add_div,div_div_div_cancel_right₀ ht]
  rfl

theorem rawPivotRatio_actual (T : ScheduleTree) (v : List Bool) (B : ℝ) (ht : T.vertexValue v-B ≠ 0) :
    rawPivotRatio (actualRaw T v B)=T.virtualPivot v/T.intervalMass v := by
  change (T.virtualPivot (v++[])/(T.vertexValue v-B))/(T.intervalMass (v++[])/(T.vertexValue v-B))=_
  rw [List.append_nil,div_div_div_cancel_right₀ ht]

theorem tileBeta_phase (T : ScheduleTree) (v : List Bool) (Ke H : ℝ) :
    tileBeta T v Ke H=tilePhaseRatio T v*H/Ke := by unfold tileBeta tilePhaseRatio; ring

/-- The current phase ratio, next source-height ratio and ancestor pivot
ratio approach their positive reference values independently and
uniformly, supplying both sides of every beta estimate. -/
theorem actual_shape_bounds (ζ : ℝ) (hζ : 0<ζ) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      phaseReference/2 ≤ tilePhaseRatio T v ∧ tilePhaseRatio T v ≤ phaseReference*(1+ζ) ∧
      sourceReference/2 ≤ tileSourceHeight T v/T.intervalMass v ∧
      tileSourceHeight T v/T.intervalMass v ≤ sourceReference*(1+ζ) ∧
      pivotReference/(1+ζ) ≤ T.virtualPivot v/T.intervalMass v ∧
      T.virtualPivot v/T.intervalMass v ≤ 2*pivotReference := by
  obtain ⟨hp,hs,hk⟩ := shape_reference_positive
  obtain ⟨hcp,hcs,hck⟩ := raw_shape_continuousAt
  have hev : ∀ᶠ x in nhds rawReference,
      phaseReference/2 ≤ rawPhaseRatio x ∧ rawPhaseRatio x ≤ phaseReference*(1+ζ) ∧
      sourceReference/2 ≤ rawSourceRatio x ∧ rawSourceRatio x ≤ sourceReference*(1+ζ) ∧
      pivotReference/(1+ζ) ≤ rawPivotRatio x ∧ rawPivotRatio x ≤ 2*pivotReference := by
    have hpl := hcp.tendsto.eventually (lt_mem_nhds (show phaseReference/2 < rawPhaseRatio rawReference by rw [raw_shape_reference.1]; linarith))
    have hpu := hcp.tendsto.eventually (gt_mem_nhds (show rawPhaseRatio rawReference < phaseReference*(1+ζ) by rw [raw_shape_reference.1]; nlinarith only [mul_pos hp hζ]))
    have hsl := hcs.tendsto.eventually (lt_mem_nhds (show sourceReference/2 < rawSourceRatio rawReference by rw [raw_shape_reference.2.1]; linarith))
    have hsu := hcs.tendsto.eventually (gt_mem_nhds (show rawSourceRatio rawReference < sourceReference*(1+ζ) by rw [raw_shape_reference.2.1]; nlinarith only [mul_pos hs hζ]))
    have hkl := hck.tendsto.eventually (lt_mem_nhds (show pivotReference/(1+ζ) < rawPivotRatio rawReference by rw [raw_shape_reference.2.2]; exact div_lt_self hk (by linarith)))
    have hku := hck.tendsto.eventually (gt_mem_nhds (show rawPivotRatio rawReference < 2*pivotReference by rw [raw_shape_reference.2.2]; linarith))
    filter_upwards [hpl,hpu,hsl,hsu,hkl,hku] with x hpl hpu hsl hsu hkl hku
    exact ⟨hpl.le,hpu.le,hsl.le,hsu.le,hkl.le,hku.le⟩
  obtain ⟨δ,hδ,hδhalf,hlocal⟩ := actualRaw_eventually _ hev
  refine ⟨δ,hδ,hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hh := hlocal T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  have ht := (sub_pos.mpr hroot.1).ne'
  rwa [rawPhaseRatio_actual T v B ht,rawSourceRatio_actual T v B ht,rawPivotRatio_actual T v B ht] at hh

end
end SilverAudit.Tiles
