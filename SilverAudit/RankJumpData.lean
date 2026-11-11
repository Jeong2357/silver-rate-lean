-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveThresholdEstimates

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

def EffectiveGainBudget (n : ℕ) (h : Fin n → ℝ) (B Λ L H A : ℝ) : Prop :=
  ∀ a m : ℕ,a+m<n →
    (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
      B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc L H) →
    |∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B*rankPaddedGain n h (a+j) B Λ| ≤ A

theorem exp_effective_weight (n K : ℕ) (h : Fin n → ℝ) (B : ℝ) (hK : K<n)
    (hB : B < rankedValue n h ⟨K,hK⟩) :
    Real.exp (Silver.nu*Real.log (rankAt n (rankedValue n h) K-B))=rankPaddedWeight n h K B := by
  unfold rankPaddedWeight
  rw [Real.rpow_def_of_pos (by simpa only [rankAt,dif_pos hK] using sub_pos.mpr hB)]
  congr 1
  ring

/-- Finite jump data and its partial-sum estimate are constructed from the
actual ranked cuts, including the case of an empty threshold window. -/
theorem rank_jump_data (n : ℕ) (h : Fin n → ℝ) (B Λ L H A : ℝ) (hA : 0 ≤ A)
    (hbudget : EffectiveGainBudget n h B Λ L H A) :
    ∃ (N : ℕ) (g t : ℕ → ℝ),
      (∀ i<N,t i ∈ Icc L H) ∧
      (∀ i : ℕ,i+1<N → t (i+1) ≤ t i) ∧
      (∀ j : ℕ,j ≤ N → |∑ i ∈ Finset.range j,Real.exp (Silver.nu*t i)*g i| ≤ A) ∧
      ∀ᵐ y ∂volume,y ∈ Icc L H →
        effectiveRankLog n h B Λ y-Real.log Λ=
          jumpLog g t N (effectiveRankLog n h B Λ H-Real.log Λ) y := by
  classical
  by_cases hS : (effectiveRankWindow n h B L H).Nonempty
  · obtain ⟨a,m,ham,hinterval,hband⟩ := effectiveRankWindow_interval n h B L H hS
    let g : ℕ → ℝ := fun j => rankPaddedGain n h (a+j) B Λ
    let t : ℕ → ℝ := fun j => Real.log (rankAt n (rankedValue n h) (a+j)-B)
    have ht : ∀ j<m+1,t j ∈ Icc L H := by
      intro j hj
      have hjn : a+j<n := by omega
      have hb := hband ⟨a+j,hjn⟩ (by change a ≤ a+j; omega) (by change a+j ≤ a+m; omega)
      simpa only [t,rankAt,dif_pos hjn] using hb.2
    have hmono : ∀ j : ℕ,j+1<m+1 → t (j+1) ≤ t j := by
      intro j hj
      have hjn : a+j<n := by omega
      have hjn' : a+(j+1)<n := by omega
      have hb := hband ⟨a+(j+1),hjn'⟩ (by change a ≤ a+(j+1); omega)
        (by change a+(j+1) ≤ a+m; omega)
      have hm := rankedValue_antitone n h (show (⟨a+j,hjn⟩ : Fin n) ≤ ⟨a+(j+1),hjn'⟩ from by
        change a+j ≤ a+(j+1); omega)
      dsimp only [t]
      simp only [rankAt,dif_pos hjn,dif_pos hjn']
      exact Real.log_le_log (sub_pos.mpr hb.1) (sub_le_sub_right hm B)
    have hprefix : ∀ j : ℕ,j ≤ m+1 → |∑ i ∈ Finset.range j,Real.exp (Silver.nu*t i)*g i| ≤ A := by
      intro j hj
      cases j with
      | zero => simpa using hA
      | succ p =>
        have hpn : a+p<n := by omega
        have hbp := hbudget a p hpn (fun i hi hj' => hband i hi (by omega))
        have hsum : (∑ i ∈ Finset.range (p+1),Real.exp (Silver.nu*t i)*g i)=
            ∑ i ∈ Finset.range (p+1),rankPaddedWeight n h (a+i) B*rankPaddedGain n h (a+i) B Λ := by
          apply Finset.sum_congr rfl
          intro i hi
          have him := Finset.mem_range.mp hi
          have hin : a+i<n := by omega
          have hib := hband ⟨a+i,hin⟩ (by change a ≤ a+i; omega) (by change a+i ≤ a+m; omega)
          rw [exp_effective_weight n (a+i) h B hin hib.1]
        rw [hsum]
        exact hbp
    exact ⟨m+1,g,t,ht,hmono,hprefix,effectiveRankLog_jump_ae n a m h B Λ L H ham hinterval⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨0,(fun _ => 0),(fun _ => L),by simp,by simp,?_,?_⟩
    · intro j hj
      have hj0 : j=0 := by omega
      simpa only [hj0,Finset.range_zero,Finset.sum_empty,abs_zero] using hA
    · apply Filter.Eventually.of_forall
      intro y hy
      have hid := effectiveRankLog_window n h B Λ L H y hy
      rw [hempty,Finset.sum_empty,sub_zero] at hid
      simp only [jumpLog,Finset.range_zero,Finset.sum_empty,sub_zero]
      rw [hid]

end
end SilverAudit.Bands
