-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileInteriorBeta

namespace SilverAudit.Tiles
open Bands Silver SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5600000

def rawScaleRatio (x : RawClocks) : ℝ := x.1 3/x.1 0

theorem actual_scale_lower : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      (rho⁻¹/2)^2*T.intervalMass v ≤ clockMass T v 3 := by
  have hc : ContinuousAt rawScaleRatio rawReference := by
    have hm (i : Fin 15) : ContinuousAt (fun x : RawClocks => x.1 i) rawReference :=
      ((continuous_apply i).comp continuous_fst).continuousAt
    exact (hm 3).div (hm 0) (sq_pos_of_pos rho_positive).ne'
  have href : rawScaleRatio rawReference=rho⁻¹^2 := by
    change 1/rho^2=rho⁻¹^2
    field_simp [rho_positive.ne']
  have hq := sq_pos_of_pos (inv_pos.mpr rho_positive)
  have hev : ∀ᶠ x in nhds rawReference,(rho⁻¹/2)^2 ≤ rawScaleRatio x := by
    have hh := hc.tendsto.eventually (lt_mem_nhds (show (rho⁻¹/2)^2 < rawScaleRatio rawReference by rw [href]; nlinarith only [hq]))
    exact hh.mono (fun _ h => h.le)
  obtain ⟨δ,hδ,hδhalf,hlocal⟩ := actualRaw_eventually _ hev
  refine ⟨δ,hδ,hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hh := hlocal T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  have ht := (sub_pos.mpr hroot.1).ne'
  have heq : rawScaleRatio (actualRaw T v B)=clockMass T v 3/T.intervalMass v := by
    change (clockMass T v 3/(T.vertexValue v-B))/(T.intervalMass (v++[])/(T.vertexValue v-B))=_
    rw [List.append_nil,div_div_div_cancel_right₀ ht]
  rw [heq] at hh
  exact (le_div_iff₀ (Shallow.intervalMass_positive T v)).mp hh

theorem completeGroup_negative_mass (T : ScheduleTree) (v : List Bool) (d : ℕ) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hgood : ∀ a : List Bool,a.length < d → T.IsGood (v++a) B Λ η)
    (g : TileGroup) (hg : g ∈ completeGroups T v d h) :
    negativeMass (T.descend g.root).schedule ≤ negativeMass (T.descend v).schedule := by
  classical
  obtain ⟨a,ha,hr,he⟩ := completeGroups_mem_shape T v d h g hg
  have hpos : ∀ b : List Bool,b.length < d → 0<T.vertexValue (v++b) := by
    intro b hb
    have hh := (hgood b hb).1
    linarith
  have hsum := complete_leaf_negative_mass T v d hpos
  have hbound := Finset.single_le_sum (fun b hb => SignedPhase.negativeMass_nonnegative (T.descend (v++b)).schedule)
    ((mem_levelWords a d).mpr ha)
  rw [hsum] at hbound
  rwa [hr]

/-- Every actual group has at most the original negative mass and a
common geometric scale lower bound at arbitrary complete-tree depth. -/
theorem actual_group_mass_budget : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (d : ℕ) (h B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ d+2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      ∀ g ∈ completeGroups T v d h,
        negativeMass (T.descend g.root).schedule ≤ negativeMass (T.descend v).schedule ∧
        (rho⁻¹/2)^(d+2)*T.intervalMass v ≤ clockMass T g.root 3 := by
  obtain ⟨δs,hδs,hδsh,hscale⟩ := actual_scale_lower
  obtain ⟨δm,hδm,hδmh,hpath⟩ := actual_mass_path_bounds 1 (by norm_num)
  let δ := min δs δm
  refine ⟨δ,lt_min hδs hδm,(min_le_left _ _).trans hδsh,?_⟩
  intro T v d h B Λ η hB hΛ hη hηδ hv hgood hpad g hg
  have hneg := completeGroup_negative_mass T v d h B Λ η hB (fun a ha => hgood a (by omega)) g hg
  obtain ⟨a,ha,hr,he⟩ := completeGroups_mem_shape T v d h g hg
  obtain ⟨hvg,hggood,hgpad⟩ := completeGroups_local_geometry T v d h B Λ η hv hgood hpad g hg
  have hs := hscale T g.root B Λ η hB hΛ hη (hηδ.trans (min_le_left _ _)) hvg hggood hgpad
  have hp := hpath T v d B Λ η hB hΛ hη (hηδ.trans (min_le_right _ _)) hv
    (fun a ha => hgood a (by omega)) (fun a ha => hpad a (by omega)) a ha.le
  rw [← hr,ha] at hp
  refine ⟨hneg,?_⟩
  calc
    (rho⁻¹/2)^(d+2)*T.intervalMass v=(rho⁻¹/2)^2*((rho⁻¹/2)^d*T.intervalMass v) := by rw [pow_add]; ring
    _ ≤ (rho⁻¹/2)^2*T.intervalMass g.root := mul_le_mul_of_nonneg_left hp.1 (sq_nonneg _)
    _ ≤ _ := hs

theorem negative_budget_transfer (N M s Ng beta lower scale cneg : ℝ)
    (hM : 0<M) (hscale : 0<scale) (hc : 0 ≤ cneg) (hlower : 0 ≤ lower)
    (hN : Ng ≤ N) (hs : scale*M ≤ s) (hb : lower ≤ beta)
    (hbudget : N/M ≤ cneg*lower*scale) : Ng/s ≤ cneg*beta := by
  have hs0 : 0<s := (mul_pos hscale hM).trans_le hs
  apply (div_le_iff₀ hs0).mpr
  calc
    Ng ≤ N := hN
    _ ≤ (cneg*lower*scale)*M := (div_le_iff₀ hM).mp hbudget
    _ = (cneg*lower)*(scale*M) := by ring
    _ ≤ (cneg*lower)*s := mul_le_mul_of_nonneg_left hs (mul_nonneg hc hlower)
    _ ≤ (cneg*beta)*s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc) hs0.le

end
end SilverAudit.Tiles
