-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankCutProduct

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

/-- A complete quantitative cost bound for the actual cut consisting of the
first K exponentially large ranked steps. Every mass and denominator is
connected to the original signed schedule. -/
theorem rank_prefix_cost_bound (n K : ℕ) (h : Fin n → ℝ) (Λ ε W : ℝ)
    (hk : 0 < K) (hK : K ≤ rankPrefixLength n (rankedValue n h) Λ ε)
    (hΛ : 4 ≤ Λ) (hε : 0 ≤ ε) (hW0 : 0 ≤ W)
    (hW : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    let M := (Problem.silverExponent/(Problem.silverExponent-1))*W^Problem.silverExponent*((K : ℝ)+1)^(1-Problem.silverExponent)
    realCutCost n (fun i => max (h i) 0) (rankMask n h K) 0 Λ ≤
      ((ArcCost.phi 0+2)*(1+Λ+M))*((ArcCost.phi 0+2)*(1+M/(K : ℝ)))^K /
        ((Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2)) := by
  dsimp only
  let M := (Problem.silverExponent/(Problem.silverExponent-1))*W^Problem.silverExponent*((K : ℝ)+1)^(1-Problem.silverExponent)
  have hKn : K ≤ n := hK.trans (rankPrefixLength_le _ _ _ _)
  have hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i := by
    intro i hi
    have hv := rankPrefix_before n (rankedValue n h) Λ ε i (hi.trans_le hK)
    have he : 1 ≤ Real.exp (ε*((i.val : ℝ)+1)) := Real.one_le_exp_iff.mpr (mul_nonneg hε (by positivity))
    have hm := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ Λ)
    linarith
  let S := markedSchedule n h (rankMask n h K) (rankMask_eligible n K h hbig) []
  have hcount : S.count=K := (rank_cut_mass n K h hKn hbig).1
  have hmass : (∑ i : Fin S.count, positiveMass (S.gaps i))+positiveMass S.tail ≤ M :=
    rank_cut_mass_bound n K h W hKn hW0 hbig hW
  have hbound := mixed_cost_gap_bound S.count (by omega) (fun i => positiveMass (S.gaps i)) S.steps
    Λ (positiveMass S.tail) M (fun i => positiveMass_nonneg _) S.selected (by linarith) (positiveMass_nonneg _) hmass
  let P := ∏ i : Fin S.count, (S.steps i-2)
  rw [← S.cost_eq] at hbound
  change realCutCost n (fun i => max (h i) 0) (rankMask n h K) 0 Λ ≤
    ((ArcCost.phi 0+2)*(1+Λ+M))*((ArcCost.phi 0+2)*(1+M/(S.count : ℝ)))^S.count/P at hbound
  rw [hcount] at hbound
  have hprod : P=∏ j ∈ Finset.range K,(rankAt n (rankedValue n h) j-2) := by
    have hp := congrArg (fun l : List ℝ => (l.map (fun x => x-2)).prod) S.selected_eq
    simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hp
    rw [rankMask_selected_prod n K h hKn hbig] at hp
    exact hp
  have hden := rank_prefix_denominator n K h Λ ε hK hΛ hε
  rw [exponential_rank_product] at hden
  rw [← hprod] at hden
  have hden0 : 0 < (Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2) :=
    mul_pos (pow_pos (by linarith : 0 < Λ/2) _) (Real.exp_pos _)
  have hM0 : 0 ≤ M := mul_nonneg
    (mul_nonneg (div_nonneg silverExponent_positive.le (by linarith [silverExponent_gt_one]))
      (Real.rpow_nonneg hW0 _)) (Real.rpow_nonneg (by positivity) _)
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hnum : 0 ≤ ((ArcCost.phi 0+2)*(1+Λ+M))*((ArcCost.phi 0+2)*(1+M/(K : ℝ)))^K := by positivity
  exact hbound.trans (div_le_div_of_nonneg_left hnum hden0 hden)

end
end SilverAudit.Bands
