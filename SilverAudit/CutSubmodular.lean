-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GapRatios

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

/-- Product submodularity of the actual costs of arbitrary eligible cuts. -/
theorem cut_submodular (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (hs : Eligible n h s) (ht : Eligible n h t) :
    realCutCost n h (maskMeet s t) acc Λ*realCutCost n h (maskJoin s t) acc Λ ≤
      realCutCost n h s acc Λ*realCutCost n h t acc Λ := by
  induction n generalizing acc with
  | zero => simp [realCutCost]
  | succ n ih =>
    obtain ⟨hs0,hsTail⟩ := (eligible_succ n h s).mp hs
    obtain ⟨ht0,htTail⟩ := (eligible_succ n h t).mp ht
    let H := fun i : Fin n => h i.succ
    let S := fun i : Fin n => s i.succ
    let T := fun i : Fin n => t i.succ
    have hH : ∀ i, 0 ≤ H i := fun i => hh i.succ
    let c := ArcCost.phi acc/(h 0-2)
    cases hS0 : s 0 <;> cases hT0 : t 0
    · have hi := ih H S T (acc+h 0) hH (add_nonneg hacc (hh 0)) hsTail htTail
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hi
      simp [realCutCost,maskMeet,maskJoin,hS0,hT0,H,S,T]
      convert! hi using 1 <;> rfl
    · have hc : 0 < c := div_pos (ArcCost.phi_positive acc hacc) (sub_pos.mpr (ht0 hT0))
      have hi := ih H T S 0 hH le_rfl htTail hsTail
      have hx := gap_extension_submod n H T S (acc+h 0) Λ hH (add_nonneg hacc (hh 0)) hΛ htTail hsTail hi
      rw [maskMeet_comm T S,maskJoin_comm T S] at hx
      have hm := mul_le_mul_of_nonneg_left hx hc.le
      have hm' : realCutCost n H (maskMeet S T) (acc+h 0) Λ*(c*realCutCost n H (maskJoin S T) 0 Λ) ≤
          realCutCost n H S (acc+h 0) Λ*(c*realCutCost n H T 0 Λ) := by nlinarith
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hm'
      simp [realCutCost,maskMeet,maskJoin,hS0,hT0,H,S,T,c]
      convert! hm' using 1 <;> rfl
    · have hc : 0 < c := div_pos (ArcCost.phi_positive acc hacc) (sub_pos.mpr (hs0 hS0))
      have hi := ih H S T 0 hH le_rfl hsTail htTail
      have hx := gap_extension_submod n H S T (acc+h 0) Λ hH (add_nonneg hacc (hh 0)) hΛ hsTail htTail hi
      have hm := mul_le_mul_of_nonneg_left hx hc.le
      have hm' : realCutCost n H (maskMeet S T) (acc+h 0) Λ*(c*realCutCost n H (maskJoin S T) 0 Λ) ≤
          (c*realCutCost n H S 0 Λ)*realCutCost n H T (acc+h 0) Λ := by nlinarith
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hm'
      simp [realCutCost,maskMeet,maskJoin,hS0,hT0,H,S,T,c]
      convert! hm' using 1 <;> rfl
    · have hi := ih H S T 0 hH le_rfl hsTail htTail
      have hm := mul_le_mul_of_nonneg_left hi (sq_nonneg c)
      have hm' : (c*realCutCost n H (maskMeet S T) 0 Λ)*(c*realCutCost n H (maskJoin S T) 0 Λ) ≤
          (c*realCutCost n H S 0 Λ)*(c*realCutCost n H T 0 Λ) := by nlinarith
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hm'
      simp [realCutCost,maskMeet,maskJoin,hS0,hT0,H,S,T,c]
      convert! hm' using 1 <;> rfl

theorem maskNonempty_tail (n : ℕ) (s : Fin (n+1) → Bool) (hs0 : s 0=false) (hn : MaskNonempty s) :
    MaskNonempty (fun i : Fin n => s i.succ) := by
  obtain ⟨i,hi⟩ := hn
  induction i using Fin.cases with
  | zero => rw [hs0] at hi; contradiction
  | succ i => exact ⟨i,hi⟩

/-- The strict uncrossing inequality for disjoint, nonempty eligible cuts. -/
theorem cut_strict_disjoint (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (hs : Eligible n h s) (ht : Eligible n h t)
    (hd : MaskDisjoint s t) (hns : MaskNonempty s) (hnt : MaskNonempty t) :
    realCutCost n h (fun _ => false) acc Λ*realCutCost n h (maskJoin s t) acc Λ <
      realCutCost n h s acc Λ*realCutCost n h t acc Λ := by
  induction n generalizing acc with
  | zero => obtain ⟨i,hi⟩ := hns; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨hs0,hsTail⟩ := (eligible_succ n h s).mp hs
    obtain ⟨ht0,htTail⟩ := (eligible_succ n h t).mp ht
    let H := fun i : Fin n => h i.succ
    let S := fun i : Fin n => s i.succ
    let T := fun i : Fin n => t i.succ
    have hH : ∀ i, 0 ≤ H i := fun i => hh i.succ
    have hdTail : MaskDisjoint S T := fun i => hd i.succ
    let c := ArcCost.phi acc/(h 0-2)
    cases hS0 : s 0 <;> cases hT0 : t 0
    · have hi := ih H S T (acc+h 0) hH (add_nonneg hacc (hh 0)) hsTail htTail hdTail
        (maskNonempty_tail n s hS0 hns) (maskNonempty_tail n t hT0 hnt)
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hi
      simp [realCutCost,maskJoin,hS0,hT0,H,S,T]
      convert! hi using 1 <;> rfl
    · have hh0 : 2 < h 0 := ht0 hT0
      have hc : 0 < c := div_pos (ArcCost.phi_positive acc hacc) (sub_pos.mpr hh0)
      have hi := cut_submodular n H T S 0 Λ hH le_rfl hΛ htTail hsTail
      have hx := gap_extension_strict n H T S (acc+h 0) Λ hH (by linarith) hΛ htTail hsTail
        (fun i => by intro he; exact hdTail i ⟨he.2,he.1⟩) (maskNonempty_tail n s hS0 hns) hi
      rw [maskMeet_disjoint T S (fun i => by intro he; exact hdTail i ⟨he.2,he.1⟩),maskJoin_comm T S] at hx
      have hm := mul_lt_mul_of_pos_left hx hc
      have hm' : realCutCost n H (fun _ => false) (acc+h 0) Λ*(c*realCutCost n H (maskJoin S T) 0 Λ) <
          realCutCost n H S (acc+h 0) Λ*(c*realCutCost n H T 0 Λ) := by nlinarith
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hm'
      simp [realCutCost,maskJoin,hS0,hT0,H,S,T,c]
      convert! hm' using 1 <;> rfl
    · have hh0 : 2 < h 0 := hs0 hS0
      have hc : 0 < c := div_pos (ArcCost.phi_positive acc hacc) (sub_pos.mpr hh0)
      have hi := cut_submodular n H S T 0 Λ hH le_rfl hΛ hsTail htTail
      have hx := gap_extension_strict n H S T (acc+h 0) Λ hH (by linarith) hΛ hsTail htTail hdTail
        (maskNonempty_tail n t hT0 hnt) hi
      rw [maskMeet_disjoint S T hdTail] at hx
      have hm := mul_lt_mul_of_pos_left hx hc
      have hm' : realCutCost n H (fun _ => false) (acc+h 0) Λ*(c*realCutCost n H (maskJoin S T) 0 Λ) <
          (c*realCutCost n H S 0 Λ)*realCutCost n H T (acc+h 0) Λ := by nlinarith
      dsimp only [H,S,T,maskMeet,maskJoin,c] at hm'
      simp [realCutCost,maskJoin,hS0,hT0,H,S,T,c]
      convert! hm' using 1 <;> rfl
    · exact False.elim (hd 0 ⟨hS0,hT0⟩)

end
end SilverAudit.Capacity
