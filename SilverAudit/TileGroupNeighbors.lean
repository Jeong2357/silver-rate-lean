-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileBetaAlgebra

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 5400000

theorem completeGroups_ne_nil (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ) :
    completeGroups T v d h ≠ [] := by
  intro heq
  have hh := completeGroups_length T v d h
  rw [heq,List.length_nil] at hh
  have hp : 0<(2:ℕ)^d := pow_pos (by norm_num) _
  omega

theorem completeGroups_last (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ) :
    (completeGroups T v d h).getLast?=some ⟨v++List.replicate d true,h⟩ := by
  induction d generalizing v h with
  | zero => simp only [completeGroups,List.getLast?_singleton,List.replicate_zero,List.append_nil]
  | succ d ih =>
    rw [completeGroups,List.getLast?_append_of_ne_nil _ (completeGroups_ne_nil T (v++[true]) d h),ih]
    congr 2
    simp only [List.replicate_succ,List.append_assoc,List.singleton_append]

theorem completeGroups_head_root (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ)
    (g : TileGroup) (hg : g ∈ (completeGroups T v d h).head?) : g.root=v++List.replicate d false := by
  induction d generalizing v h g with
  | zero =>
    have heq : (⟨v,h⟩ : TileGroup)=g := by simpa only [completeGroups,List.head?_cons,Option.mem_some_iff] using hg
    subst g
    simp only [List.replicate_zero,List.append_nil]
  | succ d ih =>
    rw [completeGroups,List.head?_append_of_ne_nil _ (completeGroups_ne_nil T (v++[false]) d (T.vertexValue v))] at hg
    have hh := ih (v++[false]) (T.vertexValue v) g hg
    simpa only [List.replicate_succ,List.append_assoc,List.singleton_append] using hh

/-- Adjacent chronological groups lie on opposite sides of one selected
ancestor, at the same remaining depth; the left group ends at that pivot. -/
def Neighbor (T : ScheduleTree) (v : List Bool) (d : ℕ) (g next : TileGroup) : Prop :=
  ∃ (p : List Bool) (j : ℕ),p.length+1+j=d ∧
    g.root=((v++p)++[false])++List.replicate j true ∧
    next.root=((v++p)++[true])++List.replicate j false ∧ g.exterior=T.vertexValue (v++p)

theorem Neighbor.lift (T : ScheduleTree) (v : List Bool) (b : Bool) (d : ℕ) (g next : TileGroup)
    (hn : Neighbor T (v++[b]) d g next) : Neighbor T v (d+1) g next := by
  obtain ⟨p,j,hlen,hg,hn,he⟩ := hn
  refine ⟨b::p,j,by simp only [List.length_cons]; omega,?_,?_,?_⟩
  · simpa only [List.append_assoc,List.singleton_append] using hg
  · simpa only [List.append_assoc,List.singleton_append] using hn
  · simpa only [List.append_assoc,List.singleton_append] using he

theorem completeGroups_neighbors (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ) :
    (completeGroups T v d h).IsChain (Neighbor T v d) := by
  induction d generalizing v h with
  | zero => exact List.IsChain.singleton _
  | succ d ih =>
    rw [completeGroups]
    apply List.IsChain.append
    · exact (ih (v++[false]) (T.vertexValue v)).imp (fun g next hn => Neighbor.lift T v false d g next hn)
    · exact (ih (v++[true]) h).imp (fun g next hn => Neighbor.lift T v true d g next hn)
    · intro g hg next hnext
      rw [completeGroups_last] at hg
      have heq : (⟨(v++[false])++List.replicate d true,T.vertexValue v⟩ : TileGroup)=g := by simpa using hg
      have hnroot := completeGroups_head_root T (v++[true]) d h next hnext
      subst g
      refine ⟨[],d,by simp only [List.length_nil]; omega,?_,?_,?_⟩
      · simp only [List.append_nil]
      · simpa only [List.append_nil] using hnroot
      · simp only [List.append_nil]

/-- Local conditions at adjacent sources and the final retained suffix
are sufficient for the exact recursive chain input predicate. -/
theorem chainInputs_of_chain (T : ScheduleTree) (B Λ η ε cneg H : ℝ) (gs : List TileGroup) :
    gs.IsChain (fun g next => GroupInputs T B Λ η ε cneg (tileSourceHeight T next.root) g) →
    (∀ g ∈ gs.getLast?,GroupInputs T B Λ η ε cneg H g) → ChainInputs T B Λ η ε cneg H gs := by
  induction gs with
  | nil => intro hc hl; trivial
  | cons g gs ih =>
    intro hc hl
    cases gs with
    | nil =>
      refine ⟨hl g (by simp),True.intro⟩
    | cons next gs =>
      obtain ⟨hgn,hrest⟩ := List.isChain_cons_cons.mp hc
      have hlast : ∀ q ∈ (next::gs).getLast?,GroupInputs T B Λ η ε cneg H q := by
        simpa only [List.getLast?_cons_cons] using hl
      exact ⟨hgn,ih hrest hlast⟩

end
end SilverAudit.Tiles
