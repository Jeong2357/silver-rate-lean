-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileMassPathBounds

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 5200000

theorem chainHeight_append (T : ScheduleTree) (H : ℝ) (as bs : List TileGroup) :
    chainHeight T H (as++bs)=chainHeight T (chainHeight T H bs) as := by cases as <;> rfl

theorem chainInputs_append (T : ScheduleTree) (B Λ η ε cneg H : ℝ) (as bs : List TileGroup) :
    ChainInputs T B Λ η ε cneg H (as++bs) ↔
      ChainInputs T B Λ η ε cneg (chainHeight T H bs) as ∧ ChainInputs T B Λ η ε cneg H bs := by
  induction as with
  | nil => simp only [List.nil_append,ChainInputs,true_and]
  | cons a as ih => simp only [List.cons_append,ChainInputs,chainHeight_append,ih,and_assoc]

/-- The suffix source seen before a complete subtree is always the
physical high source height at its literal leftmost depth-d group. -/
theorem completeGroups_height (T : ScheduleTree) (v : List Bool) (d : ℕ) (h H : ℝ) :
    chainHeight T H (completeGroups T v d h)=tileSourceHeight T (v++List.replicate d false) := by
  induction d generalizing v h H with
  | zero => simp only [completeGroups,chainHeight,List.replicate_zero,List.append_nil]
  | succ d ih =>
    rw [completeGroups,chainHeight_append,ih]
    simp only [List.replicate_succ,List.append_assoc,List.singleton_append]

theorem completeGroups_mem_shape (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ)
    (g : TileGroup) (hg : g ∈ completeGroups T v d h) :
    ∃ a : List Bool,a.length=d ∧ g.root=v++a ∧ g.exterior=exteriorStep T v h (followingTarget a) := by
  induction d generalizing v h g with
  | zero =>
    have heq : g=⟨v,h⟩ := by simpa only [completeGroups,List.mem_singleton] using hg
    subst g
    exact ⟨[],rfl,(List.append_nil _).symm,rfl⟩
  | succ d ih =>
    rw [completeGroups] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨a,ha,hr,he⟩ := ih (v++[false]) (T.vertexValue v) g hg
      refine ⟨false::a,by simp only [List.length_cons,ha],?_,?_⟩
      · simpa only [List.append_assoc,List.singleton_append] using hr
      · exact he.trans (exteriorStep_left T v a h)
    · obtain ⟨a,ha,hr,he⟩ := ih (v++[true]) h g hg
      refine ⟨true::a,by simp only [List.length_cons,ha],?_,?_⟩
      · simpa only [List.append_assoc,List.singleton_append] using hr
      · exact he.trans (exteriorStep_right T v a h)

/-- All chronological groups inherit their actual local goodness and
relative padding directly from the single selected subtree hypothesis. -/
theorem completeGroups_local_geometry (T : ScheduleTree) (v : List Bool) (d : ℕ) (h B Λ η : ℝ)
    (hv : v.all id=false)
    (hgood : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η)
    (hpad : ∀ a : List Bool,a.length ≤ d+2 → B/(T.vertexValue (v++a)-B) ≤ η)
    (g : TileGroup) (hg : g ∈ completeGroups T v d h) :
    g.root.all id=false ∧ (∀ b : List Bool,b.length ≤ 2 → T.IsGood (g.root++b) B Λ η) ∧
      ∀ b : List Bool,b.length ≤ 2 → B/(T.vertexValue (g.root++b)-B) ≤ η := by
  obtain ⟨a,ha,hr,he⟩ := completeGroups_mem_shape T v d h g hg
  rw [hr]
  refine ⟨by simp only [List.all_append,hv,Bool.false_and],?_,?_⟩
  · intro b hb
    simpa only [List.append_assoc] using hgood (a++b) (by simp only [List.length_append,ha]; omega)
  · intro b hb
    simpa only [List.append_assoc] using hpad (a++b) (by simp only [List.length_append,ha]; omega)

end
end SilverAudit.Tiles
