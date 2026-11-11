-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutGapPartition

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1800000

theorem markedSchedule_gaps (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask)
    (acc : List ℝ) :
    let S := markedSchedule n h mask he acc
    List.ofFn S.gaps++[S.tail]=cutGapLists n h mask acc := by
  induction n generalizing acc with
  | zero => simp [markedSchedule,Nat.recAux,Nat.rec_add_one,cutGapLists]
  | succ n ih =>
    obtain ⟨b,mask,rfl⟩ := Fin.exists_cons mask
    cases b with
    | false =>
      let ht := ((eligible_succ n h (Fin.cons false mask)).mp he).2
      let S := markedSchedule n (fun i => h i.succ) mask ht (acc++[h 0])
      change List.ofFn S.gaps++[S.tail]=cutGapLists n (fun i => h i.succ) mask (acc++[h 0])
      exact ih (fun i => h i.succ) mask ht (acc++[h 0])
    | true =>
      let ht := ((eligible_succ n h (Fin.cons true mask)).mp he).2
      let S := markedSchedule n (fun i => h i.succ) mask ht []
      change List.ofFn (Fin.cons acc S.gaps)++[S.tail]=acc::cutGapLists n (fun i => h i.succ) mask []
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,List.cons_append]
      exact congrArg (fun gs : List (List ℝ) => acc::gs) (ih (fun i => h i.succ) mask ht [])

end
end SilverAudit.Capacity
