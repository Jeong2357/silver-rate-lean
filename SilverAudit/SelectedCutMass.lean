-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GapProductBound

namespace SilverAudit.Capacity
open SignedIntervals
noncomputable section
set_option maxHeartbeats 1600000

theorem selectedSteps_sum_map {A : Type*} [AddCommMonoid A] (f : ℝ → A)
    (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) :
    ((selectedSteps n h mask).map f).sum=∑ i : Fin n, if mask i then f (h i) else 0 := by
  induction n with
  | zero => simp [selectedSteps]
  | succ n ih =>
    rw [selectedSteps,Fin.sum_univ_succ]
    split_ifs with hm
    · simp only [List.map_cons,List.sum_cons,ih]
    · simpa only [zero_add] using ih (fun i => h i.succ) (fun i => mask i.succ)

theorem selectedSteps_prod_map {A : Type*} [CommMonoid A] (f : ℝ → A)
    (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) :
    ((selectedSteps n h mask).map f).prod=∏ i : Fin n, if mask i then f (h i) else 1 := by
  induction n with
  | zero => simp [selectedSteps]
  | succ n ih =>
    rw [selectedSteps,Fin.prod_univ_succ]
    split_ifs with hm
    · simp only [List.map_cons,List.prod_cons,ih]
    · simpa only [one_mul] using ih (fun i => h i.succ) (fun i => mask i.succ)

theorem selectedSteps_length (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) :
    (selectedSteps n h mask).length=∑ i : Fin n, if mask i then (1 : ℕ) else 0 := by
  have heq := selectedSteps_sum_map (fun _ => (1 : ℕ)) n h mask
  simpa using heq

theorem positiveMass_flatten (l : List (List ℝ)) :
    positiveMass l.flatten=(l.map positiveMass).sum := by
  induction l with
  | nil => simp [positiveMass]
  | cons l ls ih => simp only [List.flatten_cons,positiveMass_append,List.map_cons,List.sum_cons,ih]

theorem mixedSchedule_mass (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ)
    (tail : List ℝ) (hb : ∀ i, 0 ≤ b i) :
    positiveMass (Glue.mixedSchedule k gaps b tail)=
      (∑ i : Fin k, positiveMass (gaps i))+(∑ i : Fin k, b i)+positiveMass tail := by
  unfold Glue.mixedSchedule
  rw [positiveMass_append,positiveMass_flatten,List.map_ofFn,List.sum_ofFn]
  have hm : (fun i : Fin k => positiveMass (gaps i++[b i]))=
      (fun i => positiveMass (gaps i)+b i) := by
    funext i
    simp [positiveMass_append,positiveMass,max_eq_left (hb i)]
  dsimp only [Function.comp_def]
  rw [hm,Finset.sum_add_distrib]

/-- The constructed cut view accounts for every unselected positive mass
exactly once; this identity will be used for ranked-prefix cuts. -/
theorem cutView_mass_balance (schedule selected : List ℝ) (Q : ℝ → ℝ)
    (S : CutView schedule selected Q) :
    positiveMass schedule=(∑ i : Fin S.count,positiveMass (S.gaps i))+selected.sum+positiveMass S.tail := by
  have hm := mixedSchedule_mass S.count S.gaps S.steps S.tail (fun i => by linarith [S.selected i])
  have hs : (∑ i : Fin S.count, S.steps i)=selected.sum := by
    rw [← List.sum_ofFn,S.selected_eq]
  simpa only [S.schedule_eq,hs] using hm

end
end SilverAudit.Capacity
