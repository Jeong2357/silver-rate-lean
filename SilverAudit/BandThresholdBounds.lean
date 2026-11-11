-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LogRankWindow

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

def ThresholdEstimates (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (θ B Λ W u C : ℝ) : Prop :=
  (K : ℝ)*θ^Silver.nu ≤ W ∧
  (∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j) ≤ C*W*θ^(1-Silver.nu) ∧
  rankPaddedPotential n h K B Λ ≤ C*W ∧
  (-(C/u)*((K : ℝ)+1) ≤ rankPaddedLog n h K B Λ-Real.log Λ ∧
    rankPaddedLog n h K B Λ-Real.log Λ ≤ C*W*θ^(-Silver.nu)) ∧
  rankPaddedPotential n (fun i => max (h i) 0) K B Λ ≤ C*W ∧
  (-(C/u)*((K : ℝ)+1) ≤ rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ ∧
    rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ ≤ C*W*θ^(-Silver.nu))

/-- The complete threshold part of the pointwise lemma, uniformly over the
paper's band scales and proportional upper margins of X. -/
theorem band_threshold_bounds (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ,0 < C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      ∀ x ∈ Icc (α*u) (β*u),∀ K : ℕ,
        ThresholdPrefix (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) (Real.exp x) K →
        ThresholdEstimates (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) K
          (Real.exp x) (Real.exp (c1*u)) (counterPadding D.sequence k) (rankW D k) u C := by
  obtain ⟨F,hF,u0,hu0,huniform⟩ := uniform_band_conditions D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨P,hP,hpoint⟩ := threshold_pointwise_bounds
  let C := max F P+1
  have hC : 0 < C := by have hh := le_max_left F P; dsimp [C]; linarith
  have hFC : F ≤ C := by have hh := le_max_left F P; dsimp [C]; linarith
  have hPC : P ≤ C := by have hh := le_max_right F P; dsimp [C]; linarith
  refine ⟨C,hC,u0,hu0,?_⟩
  filter_upwards [huniform] with k hk
  obtain ⟨hW,hterminal,herror,hbands⟩ := hk
  intro u hu humargin x hx K hThreshold
  obtain ⟨hB,hphi,hthresholds⟩ := hbands u hu humargin
  obtain ⟨hBθ,hθΛ,hθheight,hy⟩ := hthresholds x hx
  let n := (D.sequence.schedules k).length
  let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
  let a := (D.rank k).val
  let W := rankW D k
  let Λ := counterPadding D.sequence k
  let B := Real.exp (c1*u)
  let θ := Real.exp x
  have hup : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hu0.trans hu)
  have hθ : 2 < θ := by dsimp only [θ]; linarith [hBθ,hB]
  have hBθ' : B ≤ θ/2 := by dsimp [B,θ]; linarith
  have haK : a<K := by
    by_contra hn
    have hKa : K ≤ a := le_of_not_gt hn
    have har := hThreshold.remaining_le (D.rank k) hKa
    change rankHeight D k ≤ Real.exp x at har
    exact not_le_of_gt hθheight har
  have henv : ∀ i : Fin n,a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W := by
    intro i hi
    exact D.maximal k i ((D.after_prefix k).trans hi)
  have hs : List.ofFn h=D.sequence.schedules k := List.ofFn_getElem
  have hb := hpoint n a K h θ B Λ W (F/u) hθ hB hBθ' hθΛ hW hterminal hThreshold haK henv
    (div_nonneg hF.le hup.le) hphi (by simpa only [hs] using herror)
  have hCW := mul_le_mul_of_nonneg_right hPC hW.le
  have htailC := mul_le_mul_of_nonneg_right hCW (Real.rpow_nonneg (Real.exp_nonneg x) (1-Silver.nu))
  have hlogC := mul_le_mul_of_nonneg_right hCW (Real.rpow_nonneg (Real.exp_nonneg x) (-Silver.nu))
  have hfloorC := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFC hup.le) (by positivity : 0 ≤ (K : ℝ)+1)
  refine ⟨hb.1,hb.2.1.trans htailC,hb.2.2.1.trans hCW,⟨?_,hb.2.2.2.1.2.trans hlogC⟩,
    hb.2.2.2.2.1.trans hCW,⟨?_,hb.2.2.2.2.2.2.trans hlogC⟩⟩
  · linarith [hb.2.2.2.1.1]
  · linarith [hb.2.2.2.2.2.1]

end
end SilverAudit.Bands
