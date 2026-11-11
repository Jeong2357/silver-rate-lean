-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowActualData

namespace SilverAudit.Shallow
open Bands Glue
noncomputable section
set_option maxHeartbeats 3000000

theorem blockPrefix_full {k : ℕ} (blocks : Fin k → ArcBlock) :
    blockPrefix blocks (Fin.last k)=(List.ofFn (fun i => List.ofFn (blocks i).data.steps)).flatten := by
  unfold blockPrefix
  rw [Fin.val_last,List.take_of_length_le (by simp)]

theorem blockPrefix_prepend_two {k : ℕ} (first second : ArcBlock) (rest : Fin k → ArcBlock) :
    blockPrefix (Fin.cons first (Fin.cons second rest)) (Fin.last (k+2))=
      List.ofFn first.data.steps++List.ofFn second.data.steps++blockPrefix rest (Fin.last k) := by
  let f : ArcBlock → List ℝ := fun b => List.ofFn b.data.steps
  let all : Fin (k+2) → ArcBlock := Fin.cons first (Fin.cons second rest)
  have hlist : List.ofFn all=first::second::List.ofFn rest := by
    dsimp only [all]
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  rw [blockPrefix_full,blockPrefix_full]
  change (List.ofFn (fun i : Fin (k+2) => f (all i))).flatten=
    f first++f second++(List.ofFn (fun i => f (rest i))).flatten
  have hmap : (List.ofFn all).map f=List.ofFn (fun i => f (all i)) := List.map_ofFn
  have hrest : (List.ofFn rest).map f=List.ofFn (fun i => f (rest i)) := List.map_ofFn
  rw [← hmap,hlist]
  simp only [List.map_cons,List.flatten_cons,hrest,List.append_assoc]

theorem shallow_chain_schedule {k : ℕ} (T : ScheduleTree) (p : List Bool) (h : ℝ)
    (first second : ArcBlock) (rest : Fin k → ArcBlock)
    (hp : 0<T.vertexValue p) (hR : 0<T.vertexValue (p++[true]))
    (hfirst : List.ofFn first.data.steps=(T.descend ((p++[true])++[false])).schedule++[T.vertexValue (p++[true])])
    (hsecond : List.ofFn second.data.steps=(T.descend ((p++[true])++[true])).schedule++[h]) :
    ((T.descend (p++[false])).schedule++[T.vertexValue p])++
      blockPrefix (Fin.cons first (Fin.cons second rest)) (Fin.last (k+2))=
      (T.descend p).schedule++[h]++blockPrefix rest (Fin.last k) := by
  rw [blockPrefix_prepend_two,hfirst,hsecond,T.schedule_split p hp,T.schedule_split (p++[true]) hR]
  simp only [List.append_assoc]

end
end SilverAudit.Shallow
