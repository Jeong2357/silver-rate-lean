-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteLineAssignment

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3400000

def exteriorLine (p : List Bool) : ℕ → List Bool
  | 0 => p
  | j+1 => p++false::List.replicate j true

theorem exteriorLine_length (p : List Bool) (j : ℕ) : (exteriorLine p j).length=p.length+j := by
  cases j <;> simp [exteriorLine,List.length_append]
  <;> omega

theorem exteriorLine_right_extension (p : List Bool) (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) :
    exteriorLine p j=exteriorLine p i++List.replicate (j-i) true := by
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have hij' : i ≤ j := by omega
      simp only [exteriorLine,Nat.succ_sub_succ_eq_sub]
      rw [List.append_assoc,List.cons_append,← List.replicate_add,Nat.add_sub_of_le hij']

theorem exteriorLine_prefix (p : List Bool) (i j : ℕ) (hij : i ≤ j) : exteriorLine p i <+: exteriorLine p j := by
  cases i with
  | zero =>
    cases j
    · exact List.prefix_refl _
    · exact List.prefix_append _ _
  | succ i =>
    exact ⟨List.replicate (j-(i+1)) true,(exteriorLine_right_extension p (i+1) j (by omega) hij).symm⟩

theorem exteriorLine_succ_child (p : List Bool) (j : ℕ) :
    ∃ b : Bool,exteriorLine p (j+1)=exteriorLine p j++[b] := by
  cases j with
  | zero => exact ⟨false,by simp only [exteriorLine,List.replicate_zero]⟩
  | succ j =>
    refine ⟨true,?_⟩
    simpa only [Nat.add_sub_cancel_left,List.replicate_succ,List.replicate_zero] using
      exteriorLine_right_extension p (j+1) ((j+1)+1) (by omega) (by omega)

/-- A suffix of an exterior ancestor line is exactly one guarded left or
right branch followed by right edges, once all later vertices are good. -/
theorem exteriorLine_guarded_suffix (T : ScheduleTree) (p : List Bool) (s N : ℕ) (B Λ η : ℝ)
    (hs : s ≤ N) (hgood : ∀ i : ℕ, s < i → i ≤ N → T.IsGood (exteriorLine p i) B Λ η) :
    T.GuardedRightBranch (exteriorLine p s) (exteriorLine p N) B Λ η := by
  by_cases hEq : s=N
  · exact Or.inl (by rw [hEq])
  · have hsN : s<N := lt_of_le_of_ne hs hEq
    obtain ⟨b,hchild⟩ := exteriorLine_succ_child p s
    let j := N-(s+1)
    right
    refine ⟨b,j,?_,?_⟩
    · rw [← hchild]
      exact exteriorLine_right_extension p (s+1) N (by omega) (by omega)
    · intro i hi
      have hi' : i ≤ j := by simpa only [List.length_replicate] using hi
      have htake : (List.replicate j true).take i=List.replicate i true := by simp only [List.take_replicate,min_eq_left hi']
      rw [htake,← hchild]
      have heq := exteriorLine_right_extension p (s+1) (s+1+i) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at heq
      rw [← heq]
      exact hgood (s+1+i) (by omega) (by dsimp [j] at hi'; omega)

theorem exteriorLine_all_prefixes (p : List Bool) (j : ℕ) (P : List Bool → Prop)
    (h : ∀ i : ℕ,i ≤ j+1 → P (exteriorLine p i)) :
    ∀ i : ℕ,i ≤ (false::List.replicate j true).length → P (p++(false::List.replicate j true).take i) := by
  intro i hi
  cases i with
  | zero => simpa only [List.take_zero,List.append_nil,exteriorLine] using h 0 (Nat.zero_le _)
  | succ i =>
    have hi' : i ≤ j := by simpa only [List.length_cons,List.length_replicate,Nat.succ_le_succ_iff] using hi
    have hh := h (i+1) (by omega)
    simpa only [exteriorLine,List.take_succ_cons,List.take_replicate,min_eq_left hi'] using hh

end
end SilverAudit.Bands
