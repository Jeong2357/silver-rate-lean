-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WeightedGraphPaths

namespace SilverAudit.Transport
open Bands SimpleGraph
noncomputable section
set_option maxHeartbeats 7500000

/-- The actual undirected parent-child forest induced by a finite band. -/
def bandForestGraph (V : Finset (List Bool)) : SimpleGraph V where
  Adj v w := (v.val ≠ [] ∧ v.val.dropLast=w.val) ∨ (w.val ≠ [] ∧ w.val.dropLast=v.val)
  symm := ⟨by intro v w h; exact h.symm⟩
  loopless := by
    constructor
    intro v h
    rcases h with ⟨hne,heq⟩ | ⟨hne,heq⟩ <;>
      have hh := congrArg List.length heq <;>
      simp only [List.length_dropLast] at hh <;>
      have hp := List.length_pos_iff.mpr hne <;> omega

def bandBadVertices (V Bad : Finset (List Bool)) : Finset V :=
  Finset.univ.filter (fun v => v.val ∈ Bad)

/-- Every actual component contains one of its literal band roots. -/
theorem band_root_reachable (V : Finset (List Bool)) (v : V) :
    ∃ r : V,r.val ∈ forestRoots V ∧ (bandForestGraph V).Reachable v r := by
  classical
  by_cases hroot : v.val=[] ∨ v.val.dropLast ∉ V
  · exact ⟨v,Finset.mem_filter.mpr ⟨v.property,hroot⟩,⟨Walk.nil⟩⟩
  · push_neg at hroot
    let p : V := ⟨v.val.dropLast,hroot.2⟩
    obtain ⟨r,hr,hreach⟩ := band_root_reachable V p
    refine ⟨r,hr,?_⟩
    obtain ⟨q⟩ := hreach
    exact ⟨Walk.cons (Or.inl ⟨hroot.1,rfl⟩) q⟩
termination_by v.val.length
decreasing_by
  simp only [List.length_dropLast]
  have hh := List.length_pos_iff.mpr (show v.val ≠ [] from fun h => hroot (Or.inl h))
  omega

theorem band_bad_reachable (V Bad : Finset (List Bool)) (hroots : forestRoots V ⊆ Bad) (v : V) :
    ∃ b ∈ bandBadVertices V Bad,(bandForestGraph V).Reachable v b := by
  obtain ⟨r,hr,hreach⟩ := band_root_reachable V v
  exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hroots hr⟩,hreach⟩

def bandForestDistance (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ) (v : V) : ℝ :=
  graphBadDistance (bandForestGraph V) (bandBadVertices V Bad) (fun x => Real.log (T.vertexValue x.val-B)) v

theorem bandForestDistance_nonneg (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ) (v : V) :
    0 ≤ bandForestDistance T V Bad B v := graphBadDistance_nonneg _ _ _ _

theorem bandForestDistance_bad (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ)
    (v : V) (hv : v.val ∈ Bad) : bandForestDistance T V Bad B v=0 :=
  graphBadDistance_bad _ _ _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)

theorem bandForestDistance_attained (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ)
    (hroots : forestRoots V ⊆ Bad) (v : V) :
    ∃ b : V,b.val ∈ Bad ∧ ∃ p : (bandForestGraph V).Path v b,
      graphWalkCost (fun x => Real.log (T.vertexValue x.val-B)) p.val=bandForestDistance T V Bad B v := by
  obtain ⟨b,hb,p,hcost⟩ := graphBadDistance_attained _ _ _ v (band_bad_reachable V Bad hroots v)
  exact ⟨b,(Finset.mem_filter.mp hb).2,p,hcost⟩

theorem bandForestDistance_edge (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ)
    (hroots : forestRoots V ⊆ Bad) {v p : V} (h : (bandForestGraph V).Adj v p) :
    |bandForestDistance T V Bad B v-bandForestDistance T V Bad B p| ≤
      |Real.log (T.vertexValue v.val-B)-Real.log (T.vertexValue p.val-B)| :=
  graphBadDistance_lipschitz_edge _ _ _ h (band_bad_reachable V Bad hroots v) (band_bad_reachable V Bad hroots p)

end
end SilverAudit.Transport
