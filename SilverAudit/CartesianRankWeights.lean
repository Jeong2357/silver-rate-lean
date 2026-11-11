-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianShadowBudget

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

theorem ScheduleTree.vertexRank_injective (T : ScheduleTree) :
    Set.InjOn T.vertexRank (T.vertexPaths : Set (List Bool)) := by
  intro p hp q hq heq
  have hfin : (⟨T.vertexRank p,T.vertexRank_lt p hp⟩ : Fin T.schedule.length)=
      ⟨T.vertexRank q,T.vertexRank_lt q hq⟩ := Fin.ext heq
  have horig := congrArg (rankOrder T.schedule.length (fun i => T.schedule[i.val])) hfin
  rw [T.vertexRank_original p hp,T.vertexRank_original q hq] at horig
  exact T.vertexIndex_injective hp hq (congrArg Fin.val horig)

theorem ScheduleTree.ranked_weight (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool)
    (hp : p ∈ T.vertexPaths) (B : ℝ) (hB : B < T.vertexValue p) :
    rankPaddedWeight T.schedule.length (fun i => T.schedule[i.val]) (T.vertexRank p) B=T.effectiveWeight B p := by
  unfold rankPaddedWeight
  rw [rankAt,dif_pos (T.vertexRank_lt p hp),T.vertexRank_value hT p hp]
  unfold effectiveWeight
  rw [max_eq_left (sub_nonneg.mpr hB.le)]

/-- A finite family of actual distinct vertices is a finite family of distinct
actual sorted ranks, with the same effective weights. -/
theorem cartesian_rank_weight_sum (T : ScheduleTree) (hT : T.Cartesian) (n : ℕ)
    (v : Fin n → List Bool) (hv : ∀ i,v i ∈ T.vertexPaths) (hinj : Function.Injective v)
    (B : ℝ) (hB : ∀ i,B < T.vertexValue (v i)) :
    let ranks : Fin n → Fin T.schedule.length := fun i => ⟨T.vertexRank (v i),T.vertexRank_lt (v i) (hv i)⟩
    Function.Injective ranks ∧
      (∑ i ∈ Finset.univ.image ranks,
        rankPaddedWeight T.schedule.length (fun j => T.schedule[j.val]) i.val B)=
        ∑ i : Fin n,T.effectiveWeight B (v i) := by
  dsimp only
  have hrinj : Function.Injective (fun i : Fin n =>
      (⟨T.vertexRank (v i),T.vertexRank_lt (v i) (hv i)⟩ : Fin T.schedule.length)) := by
    intro i j heq
    apply hinj
    exact T.vertexRank_injective (hv i) (hv j) (congrArg Fin.val heq)
  refine ⟨hrinj,?_⟩
  rw [Finset.sum_image (fun i hi j hj heq => hrinj heq)]
  apply Finset.sum_congr rfl
  intro i hi
  exact T.ranked_weight hT (v i) (hv i) B (hB i)

end
end SilverAudit.Bands
