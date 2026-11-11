-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CancellationLemma

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3200000

/-- A finite ancestor line assigns each exception to its nearest in-band
bad vertex, its cancellation target, or its first in-band interval.
Every later vertex on the assigned suffix is good. -/
theorem finite_line_assignment {α : Type*} (f : ℕ → α) (N : ℕ)
    (Band Good Cancel : α → Prop) (hN : Band (f N))
    (hsuffix : ∀ i j : ℕ,i ≤ j → j ≤ N → Band (f i) → Band (f j))
    (hexception : ¬Band (f 0) ∨ (∃ i : ℕ,i ≤ N ∧ ¬Good (f i)) ∨ Cancel (f 0)) :
    ∃ s : ℕ,s ≤ N ∧
      ((Band (f s) ∧ ¬Good (f s)) ∨
        (s=0 ∧ Band (f 0) ∧ Good (f 0) ∧ Cancel (f 0)) ∨
        (¬Band (f 0) ∧ Band (f s) ∧ ∀ i : ℕ, i < s → ¬Band (f i))) ∧
      (∀ i : ℕ, s < i → i ≤ N → Good (f i)) := by
  classical
  let bad := (Finset.range (N+1)).filter (fun i => Band (f i) ∧ ¬Good (f i))
  by_cases hbad : bad.Nonempty
  · let s := bad.max' hbad
    have hs : s ∈ bad := Finset.max'_mem _ hbad
    obtain ⟨hsRange,hsBand,hsBad⟩ := Finset.mem_filter.mp hs
    have hsN : s ≤ N := by have := Finset.mem_range.mp hsRange; omega
    refine ⟨s,hsN,Or.inl ⟨hsBand,hsBad⟩,?_⟩
    intro i hsi hiN
    by_contra hiGood
    have hiBand : Band (f i) := hsuffix s i hsi.le hiN hsBand
    have hi : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hiBand,hiGood⟩
    have hmax : i ≤ s := Finset.le_max' bad i hi
    omega
  · have hgood : ∀ i : ℕ,i ≤ N → Band (f i) → Good (f i) := by
      intro i hiN hiBand
      by_contra hiGood
      exact hbad ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hiBand,hiGood⟩⟩
    by_cases hzero : Band (f 0)
    · have hall : ∀ i : ℕ,i ≤ N → Good (f i) :=
        fun i hi => hgood i hi (hsuffix 0 i (Nat.zero_le _) hi hzero)
      have hcancel : Cancel (f 0) := by
        rcases hexception with hn | ⟨i,hi,hng⟩ | hc
        · exact False.elim (hn hzero)
        · exact False.elim (hng (hall i hi))
        · exact hc
      exact ⟨0,Nat.zero_le _,Or.inr (Or.inl ⟨rfl,hzero,hall 0 (Nat.zero_le _),hcancel⟩),
        fun i h0 hi => hall i hi⟩
    · have hex : ∃ i : ℕ,i ≤ N ∧ Band (f i) := ⟨N,le_rfl,hN⟩
      let s := Nat.find hex
      have hs := Nat.find_spec hex
      have hsN : s ≤ N := hs.1
      have hsBand : Band (f s) := hs.2
      have hfirst : ∀ i : ℕ,i<s → ¬Band (f i) := by
        intro i hi hBand
        exact Nat.find_min hex hi ⟨by omega,hBand⟩
      refine ⟨s,hsN,Or.inr (Or.inr ⟨hzero,hsBand,hfirst⟩),?_⟩
      intro i hsi hiN
      exact hgood i hiN (hsuffix s i hsi.le hiN hsBand)

end
end SilverAudit.Bands
