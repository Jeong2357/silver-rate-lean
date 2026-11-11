-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankWindowBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2000000

/-- A finite quantitative barrier excludes the first low-weight rank inside
an exponential rank window. All cut costs, masses, excesses, and iterates in
its hypotheses are the actual quantities already constructed. -/
theorem rank_plateau_barrier (n a K : ℕ) (h : Fin n → ℝ) (X Λ W κ c0 C c : ℝ)
    (ha : a<n) (haK : a<K) (hKn : K ≤ n) (hX : 0 < X) (hΛ : 2 ≤ Λ) (hW : 0 < W)
    (hκ : 0 ≤ κ) (hC : 0 < C) (hB : 2 ≤ Real.exp (X/2))
    (hheight : rankedValue n h ⟨a,ha⟩=Real.exp X)
    (hWeq : W=((a : ℝ)+1)*(Real.exp X)^Silver.nu)
    (hwindow : (K : ℝ)+1 ≤ ((a : ℝ)+1)*Real.exp (c0*X))
    (hpadκ : Real.exp ((c0-Silver.nu/2)*X) < κ)
    (hlower : ∀ i : Fin n, a ≤ i.val → i.val<K → κ*W ≤ ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W)
    (hbad : ((K : ℝ)+1)*(rankAt n (rankedValue n h) K)^Silver.nu ≤ κ*W)
    (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+C/X)*(s+Real.exp (X/2)))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)))
    (hinitial : c*W ≤ rankPaddedPotential n h a (Real.exp (X/2)) Λ-
      Silver.coefficient*rankPaddedWeight n h a (Real.exp (X/2))*
        (rankPaddedLog n h a (Real.exp (X/2)) Λ-Real.log Λ))
    (hsmall : (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*κ^(1-Silver.nu)+
      Real.exp ((c0-Silver.nu/2)*X)+Λ^Silver.nu/W+Silver.coefficient*C*(2/X+c0) < c) : False := by
  have hR : 0 < (a : ℝ)+1 := by positivity
  have hpadA : Real.exp (X/2) < rankedValue n h ⟨a,ha⟩ := by
    rw [hheight]
    exact Real.exp_lt_exp.mpr (by linarith)
  have habove : ∀ i : Fin n, i.val<K → Real.exp (X/2) < rankedValue n h i := by
    intro i hi
    by_cases hai : a ≤ i.val
    · apply rank_above_exponential_pad ((a : ℝ)+1) X c0 ((i.val : ℝ)+1) W (rankedValue n h i) κ
        (by positivity) (rankedValue_nonnegative _ _ _)
      · have hcast : (i.val : ℝ)+1 ≤ (K : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi.le 1
        exact hcast.trans hwindow
      · exact hW
      · exact hWeq
      · exact hpadκ
      · exact hlower i hai hi
    · have hia : i.val ≤ a := by omega
      exact hpadA.trans_le (rankedValue_antitone n h (show i ≤ ⟨a,ha⟩ from hia))
  have hlog : Real.log ((K : ℝ)/((a : ℝ)+1)) ≤ c0*X := by
    have hKp : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    apply (Real.log_le_iff_le_exp (div_pos hKp hR)).mpr
    exact (div_le_iff₀ hR).mpr (by linarith)
  have hbudget := actual_rank_window_budget n a K h (Real.exp (X/2)) Λ (C/X) W (c0*X)
    haK hKn hB hΛ (div_nonneg hC.le hX.le) hW.le habove henv hφ herror hlog
  have hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i := fun i hi => hB.trans_lt (habove i hi)
  have henvK : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W :=
    fun i hi => henv i (by omega)
  have hpotential := rank_potential_at_small_weight_extended n K h (Real.exp (X/2)) Λ W κ hKn
    (Real.exp_nonneg _) (by linarith) hW hκ hbig henvK hbad
  have hpadTerm := exponential_pad_mass_bound ((a : ℝ)+1) X c0 ((K : ℝ)+1) W hwindow hWeq
  have hformula : Silver.coefficient*(C/X)*W*(2+c0*X)=Silver.coefficient*C*W*(2/X+c0) := by
    field_simp <;> ring
  rw [hformula] at hbudget
  have hsmallW := mul_lt_mul_of_pos_right hsmall hW
  have hterminal : (Λ^Silver.nu/W)*W=Λ^Silver.nu := div_mul_cancel₀ _ hW.ne'
  nlinarith

end
end SilverAudit.Bands
