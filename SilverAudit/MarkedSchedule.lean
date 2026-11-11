-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CapacityLemma
import SilverAudit.MixedLemma

namespace SilverAudit.Capacity
open SignedIntervals
noncomputable section
set_option maxHeartbeats 1600000

def selectedSteps : (n : ℕ) → (Fin n → ℝ) → (Fin n → Bool) → List ℝ
  | 0,_,_ => []
  | n+1,h,mask => if mask 0 then h 0::selectedSteps n (fun i => h i.succ) (fun i => mask i.succ)
    else selectedSteps n (fun i => h i.succ) (fun i => mask i.succ)

/-- The existing mixed lower bound's exact finite gap representation. -/
structure CutView (schedule selectedValues : List ℝ) (Q : ℝ → ℝ) where
  count : ℕ
  gaps : Fin count → List ℝ
  steps : Fin count → ℝ
  tail : List ℝ
  selected : ∀ i, 2 < steps i
  schedule_eq : Glue.mixedSchedule count gaps steps tail=schedule
  selected_eq : List.ofFn steps=selectedValues
  cost_eq : ∀ Λ, Q Λ=Glue.mixedQ count (fun i => positiveMass (gaps i)) steps Λ (positiveMass tail)

theorem mixedSchedule_cons (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ)
    (gap tail : List ℝ) (q : ℝ) :
    Glue.mixedSchedule (k+1) (Fin.cons gap gaps) (Fin.cons q b) tail=
      gap++q::Glue.mixedSchedule k gaps b tail := by
  simp [Glue.mixedSchedule,List.ofFn_succ,List.append_assoc]

theorem mixedQ_cons (k : ℕ) (m b : Fin k → ℝ) (s q Λ endMass : ℝ) :
    Glue.mixedQ (k+1) (Fin.cons s m) (Fin.cons q b) Λ endMass=
      ArcCost.phi s/(q-2)*Glue.mixedQ k m b Λ endMass := by
  simp only [Glue.mixedQ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

/-- Every eligible Boolean cut of an arbitrary signed schedule is converted
to the literal gap/checkpoint data used by the mixed lower bound. Its positive
mass cost is the previously defined actual chronological cut recursion. -/
def markedSchedule (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask)
    (gapPrefix : List ℝ) : CutView (gapPrefix++List.ofFn h) (selectedSteps n h mask)
      (fun Λ => realCutCost n (fun i => max (h i) 0) mask (positiveMass gapPrefix) Λ) := by
  induction n generalizing gapPrefix with
  | zero =>
    refine ⟨0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),gapPrefix,(fun i => Fin.elim0 i),?_,?_,?_⟩
    · simp [Glue.mixedSchedule]
    · simp [selectedSteps]
    · intro Λ
      simp only [realCutCost,Glue.mixedQ,Fin.prod_univ_zero,mul_one]
      congr 1
      ring
  | succ n ih =>
    have he0 := ((eligible_succ n h mask).mp he).1
    have het := ((eligible_succ n h mask).mp he).2
    by_cases hm : mask 0=true
    · let S := ih (fun i => h i.succ) (fun i => mask i.succ) het []
      refine ⟨S.count+1,Fin.cons gapPrefix S.gaps,Fin.cons (h 0) S.steps,S.tail,?_,?_,?_,?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => exact he0 hm
        | succ i => exact S.selected i
      · rw [mixedSchedule_cons,S.schedule_eq,List.ofFn_succ]
        simp
      · rw [List.ofFn_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,S.selected_eq,selectedSteps,hm,if_true]
      · intro Λ
        have hmax : max (h 0) 0=h 0 := max_eq_left (by linarith [he0 hm])
        rw [realCutCost,if_pos hm,hmax]
        have htail := S.cost_eq Λ
        change realCutCost n (fun i => max (h i.succ) 0) (fun i => mask i.succ) 0 Λ=_ at htail
        rw [htail]
        have hmass : (fun i : Fin (S.count+1) => positiveMass (Fin.cons (α := fun _ => List ℝ) gapPrefix S.gaps i))=
            Fin.cons (positiveMass gapPrefix) (fun i => positiveMass (S.gaps i)) := by
          funext i
          induction i using Fin.cases <;> simp
        rw [hmass,mixedQ_cons]
    · let S := ih (fun i => h i.succ) (fun i => mask i.succ) het (gapPrefix++[h 0])
      refine ⟨S.count,S.gaps,S.steps,S.tail,S.selected,?_,?_,?_⟩
      · rw [S.schedule_eq,List.ofFn_succ]
        simp [List.append_assoc]
      · simpa only [selectedSteps,hm,Bool.false_eq_true,if_false] using S.selected_eq
      · intro Λ
        rw [realCutCost,if_neg hm]
        have hacc : positiveMass (gapPrefix++[h 0])=positiveMass gapPrefix+max (h 0) 0 := by
          simp [positiveMass_append,positiveMass]
        have hc := S.cost_eq Λ
        simpa only [hacc] using hc

end
end SilverAudit.Capacity
