-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianMarking

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 3200000

/-- Even a partial chronological tie prefix is literally the same marked
chronological schedule in the Cartesian and finite Boolean representations. -/
theorem ScheduleTree.marked_rank_prefix (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ)
    (hbig : ∀ i : Fin T.schedule.length,i.val<K →
      0 < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i) :
    T.marked (fun p => decide (T.vertexRank p<K)) []=
      signedMarking T.schedule (rankMask T.schedule.length (fun i => T.schedule[i.val]) K) := by
  classical
  let keep : List Bool → Bool := fun p => decide (T.vertexRank p<K)
  let M := T.marked keep []
  have hlen : M.length=T.schedule.length := T.marked_length keep []
  apply List.ext_getElem
  · simp only [ScheduleTree.marked_length,signedMarking,List.length_ofFn]
  · intro i hiL hiR
    have hi : i<T.schedule.length := by simpa only [ScheduleTree.marked_length] using hiL
    have hraw := T.marked_raw keep []
    have hget := congrArg (fun xs : List ℝ => xs[i]?) hraw
    rw [List.getElem?_map,List.getElem?_eq_getElem hiL,List.getElem?_eq_getElem hi] at hget
    have hfirst : (M[i]'hiL).1=T.schedule[i]'hi := Option.some.inj hget
    simp only [signedMarking,List.getElem_ofFn]
    apply Prod.ext hfirst
    by_cases hpos : 0 < T.schedule[i]
    · obtain ⟨p,hp,hpi⟩ := T.vertexIndex_surjective hT i hi hpos
      have hv := T.marked_vertex keep [] p hp
      have hpair : (M[i]'hiL)=(T.vertexValue p,keep p) := by
        simpa only [List.nil_append,hpi] using hv
      have hbool := congrArg Prod.snd hpair
      rw [hbool]
      simp only [keep,vertexRank,dif_pos hp,rankMask,hpi]
    · have hnot : (M[i]'hiL).2 ≠ true := by
        intro hh
        have hp := T.marked_selected_positive hT keep [] (M[i]'hiL) (List.getElem_mem hiL) hh
        rw [hfirst] at hp
        exact hpos hp
      have hfalse : (M[i]'hiL).2=false := Bool.eq_false_of_not_eq_true hnot
      have hmask : rankMask T.schedule.length (fun j => T.schedule[j.val]) K ⟨i,hi⟩=false := by
        apply Bool.eq_false_of_not_eq_true
        intro hm
        have hr : ((rankOrder T.schedule.length (fun j => T.schedule[j.val])).symm ⟨i,hi⟩).val<K := by
          simpa only [rankMask,decide_eq_true_eq] using hm
        have hb := hbig ((rankOrder T.schedule.length (fun j => T.schedule[j.val])).symm ⟨i,hi⟩) hr
        simp only [rankedValue,Equiv.apply_symm_apply,max_eq_right (le_of_not_gt hpos)] at hb
        exact lt_irrefl 0 hb
      simpa only [hfalse,hmask]

end
end SilverAudit.Bands
