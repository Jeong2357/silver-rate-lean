-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.StrictRankThreshold

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2200000

theorem sum_rank_between_differences (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (F : ℕ → ℝ) :
    (∑ i : Fin n,if a ≤ i.val ∧ i.val<b then F i.val-F (i.val+1) else 0)=F a-F b := by
  have hfun : (fun i : Fin n => if a ≤ i.val ∧ i.val<b then F i.val-F (i.val+1) else 0)=
      (fun i => (if i.val<b then F i.val-F (i.val+1) else 0)-
        (if i.val<a then F i.val-F (i.val+1) else 0)) := by
    funext i
    by_cases hi : i.val<a
    · have hi' : i.val<b := hi.trans_le hab
      simp [hi,hi',not_le_of_gt hi]
    · by_cases hi' : i.val<b <;> simp [hi,hi',le_of_not_gt hi]
  rw [hfun,Finset.sum_sub_distrib,
    sum_fin_prefix n b hb (fun j => F j-F (j+1)),
    sum_fin_prefix n a (hab.trans hb) (fun j => F j-F (j+1)),
    sum_state_differences,sum_state_differences]
  ring

/-- Exact change of the actual cut state between two effective thresholds. -/
theorem effectiveRankLog_difference (n : ℕ) (h : Fin n → ℝ) (B Λ y z : ℝ) (hyz : y ≤ z) :
    effectiveRankLog n h B Λ y=effectiveRankLog n h B Λ z-
      ∑ i : Fin n,if B < rankedValue n h i ∧
          y < Real.log (rankedValue n h i-B) ∧ Real.log (rankedValue n h i-B) ≤ z
        then rankPaddedGain n h i.val B Λ else 0 := by
  have hab := effectiveRankCount_antitone n h B hyz
  have hb := strictRankCount_le n h (B+Real.exp y)
  have hid := sum_rank_between_differences n (effectiveRankCount n h B z)
    (effectiveRankCount n h B y) hab hb (fun K => rankPaddedLog n h K B Λ)
  have hpred : ∀ i : Fin n,
      (effectiveRankCount n h B z ≤ i.val ∧ i.val<effectiveRankCount n h B y) ↔
      (B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B) ∧ Real.log (rankedValue n h i-B) ≤ z) := by
    intro i
    have hyi := effectiveRankCount_lt_iff n h B y i
    have hzi := effectiveRankCount_lt_iff n h B z i
    constructor
    · rintro ⟨hiz,hiy⟩
      obtain ⟨hiB,hiy'⟩ := hyi.mp hiy
      refine ⟨hiB,hiy',?_⟩
      by_contra hn
      have hiZ := hzi.mpr ⟨hiB,lt_of_not_ge hn⟩
      omega
    · rintro ⟨hiB,hiy,hiz⟩
      refine ⟨?_,hyi.mpr ⟨hiB,hiy⟩⟩
      by_contra hn
      have hiZ := (hzi.mp (lt_of_not_ge hn)).2
      linarith
  simp_rw [hpred] at hid
  dsimp only [rankPaddedGain,effectiveRankLog]
  linarith

end
end SilverAudit.Bands
