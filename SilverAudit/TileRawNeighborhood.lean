-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileDepthAsymptotics

namespace SilverAudit.Tiles
open Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5200000

def actualRaw (T : ScheduleTree) (v : List Bool) (B : ℝ) : RawClocks :=
  ((fun i => clockMass T v i/(T.vertexValue v-B)),
    (fun i => clockPivot T v i/(T.vertexValue v-B)),1/(T.vertexValue v-B))

theorem actualRaw_near (r : ℝ) (hr : 0<r) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      dist (actualRaw T v B) rawReference<r := by
  obtain ⟨C,δ0,hC,hδ0,hδhalf,hsmall⟩ := actual_reference_ratios
  let δ := min δ0 (r/(2*(C+1)))
  have hδ : 0<δ := lt_min hδ0 (div_pos hr (by linarith))
  refine ⟨δ,hδ,(min_le_left _ _).trans hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hη0 := hηδ.trans (min_le_left _ _)
  have hb := hsmall T v B Λ η hB hΛ hη hη0 hv hgood hpad
  have hCη : (C+1)*η<r := by
    have hh := (le_div_iff₀ (show 0<2*(C+1) by linarith)).mp (hηδ.trans (min_le_right _ _))
    nlinarith only [hh,hr]
  have hηC : η ≤ (C+1)*η := by nlinarith only [mul_nonneg hC.le hη]
  have hCη' : C*η ≤ (C+1)*η := by nlinarith only [hη]
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  have ht : 0<T.vertexValue v-B := sub_pos.mpr hroot.1
  have hτ : |1/(T.vertexValue v-B)| ≤ η := by
    rw [abs_of_nonneg (div_nonneg (by norm_num) ht.le)]
    have hp : B/(T.vertexValue v-B) ≤ η := by simpa using hpad [] (by simp)
    exact (div_le_div_of_nonneg_right (show (1:ℝ) ≤ B by linarith) ht.le).trans hp
  have hMd : dist (fun i => clockMass T v i/(T.vertexValue v-B)) referenceMass<r :=
    (dist_pi_lt_iff hr).mpr (fun i => by rw [Real.dist_eq]; exact (hb.1 i).trans_lt (hCη'.trans_lt hCη))
  have hKd : dist (fun i => clockPivot T v i/(T.vertexValue v-B)) referencePivot<r :=
    (dist_pi_lt_iff hr).mpr (fun i => by rw [Real.dist_eq]; exact (hb.2 i).trans_lt (hCη'.trans_lt hCη))
  have hτd : dist (1/(T.vertexValue v-B)) 0<r := by
    rw [Real.dist_eq,sub_zero]
    exact hτ.trans_lt (hηC.trans_lt hCη)
  change max (dist _ referenceMass) (max (dist _ referencePivot) (dist _ (0:ℝ)))<r
  exact max_lt hMd (max_lt hKd hτd)

/-- Any open numerical condition at the raw silver clocks holds uniformly
for actual good tiles with sufficiently small relative padding. -/
theorem actualRaw_eventually (P : RawClocks → Prop) (hp : ∀ᶠ x in nhds rawReference,P x) :
    ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧ ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) → P (actualRaw T v B) := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨δ,hδ,hδhalf,hnear⟩ := actualRaw_near r hr
  refine ⟨δ,hδ,hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad
  exact hball (hnear T v B Λ η hB hΛ hη hηδ hv hgood hpad)

end
end SilverAudit.Tiles
