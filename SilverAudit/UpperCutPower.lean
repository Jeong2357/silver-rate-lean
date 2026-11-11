-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PlateauThresholdIndex
import SilverAudit.CounterexampleBandBoundaries

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

def SmallPlateauAt (D : CounterexampleRanks) (κ c : ℝ) (k : ℕ) : Prop :=
  (((D.rank k).val : ℝ)+1)*Real.exp (c*rankX D k) < ((D.sequence.schedules k).length : ℝ)+1 ∧
  ∀ i : Fin (D.sequence.schedules k).length,(D.rank k).val ≤ i.val →
    (i.val : ℝ)+1 ≤ (((D.rank k).val : ℝ)+1)*Real.exp (c*rankX D k) →
    κ*rankW D k ≤ ((i.val : ℝ)+1)*(rankedValue (D.sequence.schedules k).length
      (fun j => (D.sequence.schedules k)[j.val]) i)^Silver.nu ∧
    Real.exp (rankX D k/2) < rankedValue (D.sequence.schedules k).length
      (fun j => (D.sequence.schedules k)[j.val]) i

theorem small_rank_plateau_data (D : CounterexampleRanks) :
    ∃ κ : ℝ,0 < κ ∧ κ ≤ 1/2 ∧ ∃ c : ℝ,0 < c ∧ c ≤ Silver.nu/8 ∧
      ∀ᶠ k in atTop,SmallPlateauAt D κ c k := small_rank_plateau D

/-- The upper cut has a fixed positive fraction of W in its actual signed
power potential, even with pad one. All cut locations in the chosen interval
are covered, so the subsequent boundary selection remains unrestricted. -/
theorem counterexample_upper_cut_power (D : CounterexampleRanks) (κ c c1 : ℝ)
    (hκ : 0 < κ) (hc : 0 < c) (hcsmall : c ≤ Silver.nu/8)
    (hc1 : 0 < c1) (hc1small : c1 < 1/16)
    (hplateau : ∀ᶠ k in atTop,SmallPlateauAt D κ c k) :
    ∃ A : ℝ,0 < A ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Icc (bandTopScale D (c/Silver.nu) k)
        ((1+(c/Silver.nu)/128)*bandTopScale D (c/Silver.nu) k),
      A*rankW D k ≤ rankPaddedPotential (D.sequence.schedules k).length
        (fun j => (D.sequence.schedules k)[j.val])
        (strictRankCount (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) (Real.exp x))
        1 (counterPadding D.sequence k) := by
  let z := c/Silver.nu
  let ξ := z/128
  let β := 1+3*ξ
  let η := z/4
  have hz : 0 < z := div_pos hc Silver.nu_positive
  have hz1 : z ≤ 1/4 := (div_le_iff₀ Silver.nu_positive).mpr (by linarith)
  have hξ : 0 < ξ := div_pos hz (by norm_num)
  have hη : 0 < η := div_pos hz (by norm_num)
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hcα : c1 < (1/8:ℝ) := by linarith
  have hαβ : (1/8:ℝ) ≤ β := by dsimp [β]; linarith
  obtain ⟨C,hC,u0,hu0,hpoint⟩ := pointwise_lemma D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨F,hF,u1,hu1,huniform⟩ := uniform_band_conditions D (1/8) β c1 η hc1 hcα hαβ hη hη1
  let A0 := Silver.minimum*κ/(4*(2:ℝ)^Silver.nu)
  have hA0 : 0 < A0 := div_pos (mul_pos Silver.minimum_positive hκ) (by positivity)
  refine ⟨A0/2,div_pos hA0 (by norm_num),?_⟩
  obtain ⟨hY,hU,hscales⟩ := counterexample_band_scales D z hz hz1
  filter_upwards [hplateau,hpoint,huniform,hscales,rankHeight_eventually_positive D,
    hU.eventually_ge_atTop (max u0 (max u1 (4*Silver.coefficient*C/Silver.minimum))),
    (rankX_tendsto D).eventually_ge_atTop (max (4*Real.log 2) (2*Real.log 2/c)),
    (exponential_pad_error_zero D c (by linarith)).eventually_lt_const (div_pos hA0 (by norm_num) : 0 < A0/2)]
    with k hp hpt hun hs hh hUlarge hXlarge herror
  let xs := D.sequence.schedules k
  let n := xs.length
  let h : Fin n → ℝ := fun j => xs[j.val]
  let U := bandTopScale D z k
  let X := rankX D k
  let B := Real.exp (c1*U)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  have hU0 : u0 ≤ U := (le_max_left _ _).trans hUlarge
  have hU1 : u1 ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans hUlarge)
  have hUsmall : 4*Silver.coefficient*C ≤ Silver.minimum*U := by
    have ht := (le_max_right u1 (4*Silver.coefficient*C/Silver.minimum)).trans ((le_max_right _ _).trans hUlarge)
    have hm := (div_le_iff₀ Silver.minimum_positive).mp ht
    nlinarith
  have hXlog : 4*Real.log 2 ≤ X := (le_max_left _ _).trans hXlarge
  have hXrate : 2*Real.log 2/c ≤ X := (le_max_right _ _).trans hXlarge
  have hX0 : 0 ≤ X := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hUpos : 0 < U := by linarith [hu0]
  have hUX : U ≤ X := by dsimp [U,bandTopScale]; nlinarith
  have hmargin : β*U ≤ (1-η)*X := hs.2.2
  have huni := hun.2.2.2 U hU1 hmargin
  have hB : 2 ≤ B := huni.1
  have hW : 0 < W := hun.1
  have hΛ : 0 < Λ := by linarith [D.padding_large k]
  have hBhalf : 2*B ≤ Real.exp (X/2) := by
    calc
      _ = Real.exp (Real.log 2+c1*U) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have heqW : W=(((D.rank k).val : ℝ)+1)*(Real.exp X)^Silver.nu := by
    change rankW D k=(((D.rank k).val : ℝ)+1)*(Real.exp (Real.log (rankHeight D k)))^Silver.nu
    rw [Real.exp_log hh]
    rfl
  have hE : 2 ≤ Real.exp (c*X/2) := by
    have hm := (div_le_iff₀ hc).mp hXrate
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0:ℝ)<2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  intro x hx
  change x ∈ Icc U ((1+ξ)*U) at hx
  have hxband : x ∈ Icc ((1/8)*U) (β*U) := by
    constructor
    · nlinarith [hx.1]
    · change x ≤ (1+3*ξ)*U
      nlinarith [hx.2]
  have hxu := huni.2.2 x hxband
  let K := strictRankCount n h (Real.exp x)
  have hT : ThresholdPrefix n h (Real.exp x) K := strictRankCount_prefix n h _
  have hptx := (hpt U hU0 hmargin).1 x hxband K hT
  have hwindow : (K : ℝ)+1 ≤ (((D.rank k).val : ℝ)+1)*Real.exp (c*X) := by
    apply plateau_threshold_rank_bound K (((D.rank k).val : ℝ)+1) (Real.exp x) W X c
      (by linarith [show (0:ℝ) ≤ (D.rank k).val from Nat.cast_nonneg _]) hE _ hptx.1 heqW
    apply Real.exp_le_exp.mpr
    exact hx.1
  have hKn : K<n := by
    have ht := hwindow.trans_lt hp.1
    have ht' : (K : ℝ)<(n : ℝ) := by linarith
    exact_mod_cast ht'
  have hrK : (D.rank k).val<K := (strictRankCount_lt_iff n h (Real.exp x) (D.rank k)).mpr hxu.2.2.1
  have hpk := hp.2 ⟨K,hKn⟩ (by change (D.rank k).val ≤ K; omega) hwindow
  have hfloor := hptx.2.2.2.1.1
  have hP := threshold_initial_power n K h B Λ C U κ W hKn hB hΛ hUpos
    (hBhalf.trans hpk.2.le) ((hT.remaining_le ⟨K,hKn⟩ le_rfl).trans hxu.2.1) hfloor hUsmall hpk.1
  have hvariation := rank_potential_pad_variation n K h B Λ hKn.le (by linarith) hΛ.le
  have hpadmass : ((K : ℝ)+1)*B^Silver.nu ≤ W*Real.exp ((c-Silver.nu/2)*X) := by
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.exp_nonneg _) (by linarith : B ≤ Real.exp (X/2)) Silver.nu_positive.le)
      (show 0 ≤ (K : ℝ)+1 by positivity)
    exact hm.trans (exponential_pad_mass_bound _ X c _ W hwindow heqW)
  have herrorscale := mul_le_mul_of_nonneg_left herror.le hW.le
  change A0*W ≤ rankPaddedPotential n h K B Λ at hP
  change A0/2*W ≤ rankPaddedPotential n h K 1 Λ
  nlinarith [hvariation.2]

end
end SilverAudit.Bands
