-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileRawNeighborhood

namespace SilverAudit.Tiles
open Bands Silver Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5400000

def rawMassEdge (x : RawClocks) (b : Bool) : ℝ := x.1 (childIndex 0 b)/x.1 0

theorem rawMassEdge_reference (b : Bool) : rawMassEdge rawReference b=rho⁻¹ := by
  cases b <;> change rho/rho^2=rho⁻¹ <;> field_simp [rho_positive.ne']

theorem rawMassEdge_continuousAt (b : Bool) : ContinuousAt (fun x => rawMassEdge x b) rawReference := by
  have hc (i : Fin 15) : ContinuousAt (fun x : RawClocks => x.1 i) rawReference :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  exact (hc _).div (hc 0) (sq_pos_of_pos rho_positive).ne'

theorem rawMassEdge_actual (T : ScheduleTree) (v : List Bool) (B : ℝ) (ht : T.vertexValue v-B ≠ 0) (b : Bool) :
    rawMassEdge (actualRaw T v B) b=T.intervalMass (v++[b])/T.intervalMass v := by
  cases b <;>
    change (T.intervalMass (v++[_])/(T.vertexValue v-B))/(T.intervalMass (v++[])/(T.vertexValue v-B))=_
  all_goals rw [List.append_nil]; field_simp

theorem actual_mass_edge_bounds (ε : ℝ) (hε : 0<ε) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      ∀ b : Bool,rho⁻¹/2 ≤ T.intervalMass (v++[b])/T.intervalMass v ∧
        T.intervalMass (v++[b])/T.intervalMass v ≤ rho⁻¹+ε := by
  have hq : 0<rho⁻¹ := inv_pos.mpr rho_positive
  have hev : ∀ᶠ x in nhds rawReference,∀ b : Bool,rho⁻¹/2 ≤ rawMassEdge x b ∧ rawMassEdge x b ≤ rho⁻¹+ε := by
    apply Filter.eventually_all.mpr
    intro b
    have hc := rawMassEdge_continuousAt b
    have hlo := hc.tendsto.eventually (lt_mem_nhds (show rho⁻¹/2 < rawMassEdge rawReference b by rw [rawMassEdge_reference]; linarith))
    have hhi := hc.tendsto.eventually (gt_mem_nhds (show rawMassEdge rawReference b < rho⁻¹+ε by rw [rawMassEdge_reference]; linarith))
    filter_upwards [hlo,hhi] with x hl hh
    exact ⟨hl.le,hh.le⟩
  obtain ⟨δ,hδ,hδhalf,hbound⟩ := actualRaw_eventually _ hev
  refine ⟨δ,hδ,hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad b
  have hh := hbound T v B Λ η hB hΛ hη hηδ hv hgood hpad b
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  rwa [rawMassEdge_actual T v B (sub_pos.mpr hroot.1).ne' b] at hh

/-- Fixed multiplicative edge bounds accumulate along every finite binary
path, with no depth-dependent perturbation constant. -/
theorem mass_path_bounds (M : List Bool → ℝ) (depth : ℕ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (he : ∀ a : List Bool,a.length < depth → ∀ b : Bool,A*M a ≤ M (a++[b]) ∧ M (a++[b]) ≤ C*M a) :
    ∀ a : List Bool,a.length ≤ depth → A^a.length*M [] ≤ M a ∧ M a ≤ C^a.length*M [] := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro ha; simp
  | append_singleton a b ih =>
    intro ha
    have hlen : a.length < depth := by
      simp only [List.length_append,List.length_singleton] at ha
      omega
    have hb := ih (Nat.le_of_lt hlen)
    have hedge := he a hlen b
    have hl := mul_le_mul_of_nonneg_left hb.1 hA
    have hu := mul_le_mul_of_nonneg_left hb.2 hC
    constructor
    · have hh := hl.trans hedge.1
      simpa only [List.length_append,List.length_singleton,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hh
    · have hh := hedge.2.trans hu
      simpa only [List.length_append,List.length_singleton,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hh

/-- Uniform geometric lower and upper mass bounds for the actual selected
subtree, valid for arbitrary pruning depth. -/
theorem actual_mass_path_bounds (ε : ℝ) (hε : 0<ε) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (depth : ℕ) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ depth+1 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ depth+1 → B/(T.vertexValue (v++a)-B) ≤ η) →
      ∀ a : List Bool,a.length ≤ depth →
        (rho⁻¹/2)^a.length*T.intervalMass v ≤ T.intervalMass (v++a) ∧
        T.intervalMass (v++a) ≤ (rho⁻¹+ε)^a.length*T.intervalMass v := by
  obtain ⟨δ,hδ,hδhalf,hlocal⟩ := actual_mass_edge_bounds ε hε
  refine ⟨δ,hδ,hδhalf,?_⟩
  intro T v depth B Λ η hB hΛ hη hηδ hv hgood hpad
  have he : ∀ a : List Bool,a.length < depth → ∀ b : Bool,
      (rho⁻¹/2)*T.intervalMass (v++a) ≤ T.intervalMass (v++(a++[b])) ∧
      T.intervalMass (v++(a++[b])) ≤ (rho⁻¹+ε)*T.intervalMass (v++a) := by
    intro a ha b
    have hgood' : ∀ c : List Bool,c.length ≤ 2 → T.IsGood ((v++a)++c) B Λ η := by
      intro c hc
      simpa only [List.append_assoc] using hgood (a++c) (by simp only [List.length_append]; omega)
    have hpad' : ∀ c : List Bool,c.length ≤ 2 → B/(T.vertexValue ((v++a)++c)-B) ≤ η := by
      intro c hc
      simpa only [List.append_assoc] using hpad (a++c) (by simp only [List.length_append]; omega)
    have hv' : (v++a).all id=false := by simp only [List.all_append,hv,Bool.false_and]
    have hh := hlocal T (v++a) B Λ η hB hΛ hη hηδ hv' hgood' hpad' b
    simp only [List.append_assoc] at hh
    have hm := Shallow.intervalMass_positive T (v++a)
    exact ⟨(le_div_iff₀ hm).mp hh.1,(div_le_iff₀ hm).mp hh.2⟩
  have hq := (inv_pos.mpr rho_positive).le
  simpa only [List.append_nil] using mass_path_bounds (fun a => T.intervalMass (v++a)) depth
    (rho⁻¹/2) (rho⁻¹+ε) (div_nonneg hq (by norm_num)) (add_nonneg hq hε.le) he

end
end SilverAudit.Tiles
