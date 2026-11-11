-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankCutSelection

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1600000

theorem rank_total_mass (n : ℕ) (h : Fin n → ℝ) :
    positiveMass (List.ofFn h)=∑ i ∈ Finset.range n,rankAt n (rankedValue n h) i := by
  rw [← rankedValue_sum,List.sum_ofFn]
  calc
    (∑ i : Fin n, rankedValue n h i)=∑ i : Fin n,rankAt n (rankedValue n h) i.val := by
      apply Finset.sum_congr rfl
      intro i _
      simp [rankAt,i.isLt]
    _ = _ := Fin.sum_univ_eq_sum_range (rankAt n (rankedValue n h)) n

/-- The actual cut selecting the first K ranked steps has exactly K selected
steps and its total unselected gap mass is precisely the ranked tail. -/
theorem rank_cut_mass (n K : ℕ) (h : Fin n → ℝ) (hK : K ≤ n)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i) :
    let S := markedSchedule n h (rankMask n h K) (rankMask_eligible n K h hbig) []
    S.count=K ∧ (∑ i : Fin S.count,positiveMass (S.gaps i))+positiveMass S.tail=
      ∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j := by
  dsimp only
  let S := markedSchedule n h (rankMask n h K) (rankMask_eligible n K h hbig) []
  have hlength := congrArg List.length S.selected_eq
  have hcount : S.count=K := by
    rw [List.length_ofFn,rankMask_selected_length n K h hK] at hlength
    exact hlength
  refine ⟨hcount,?_⟩
  have hm := cutView_mass_balance _ _ _ S
  simp only [List.nil_append] at hm
  rw [rank_total_mass,rankMask_selected_sum n K h hK hbig] at hm
  have hseries := Finset.sum_Ico_eq_add_neg (fun j => rankAt n (rankedValue n h) j) hK
  linarith

/-- The rank envelope now bounds the actual total mass of all cut gaps. -/
theorem rank_cut_mass_bound (n K : ℕ) (h : Fin n → ℝ) (W : ℝ) (hK : K ≤ n) (hW0 : 0 ≤ W)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i)
    (hW : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    let S := markedSchedule n h (rankMask n h K) (rankMask_eligible n K h hbig) []
    (∑ i : Fin S.count,positiveMass (S.gaps i))+positiveMass S.tail ≤
      (Problem.silverExponent/(Problem.silverExponent-1))*W^Problem.silverExponent*((K : ℝ)+1)^(1-Problem.silverExponent) := by
  dsimp only
  rw [(rank_cut_mass n K h hK hbig).2]
  exact rank_tail_bound n K (rankedValue n h) W (rankedValue_nonnegative n h) hW0 hW

end
end SilverAudit.Bands
