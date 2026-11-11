-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandSlidingMargin

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

def IntegratedBudgetAt (xs : List ℝ) (B Λ W C l r : ℝ) : Prop :=
  (∫ y in l..r,Real.exp (Silver.nu*y)*max
    (effectiveRankLog xs.length (fun j => xs[j.val]) B Λ y-Real.log Λ) 0) ≤ C*W ∧
  (∫ y in l..r,Real.exp (Silver.nu*y)*max
    (effectiveRankLog xs.length (fun j => max xs[j.val] 0) B Λ y-Real.log Λ) 0) ≤ C*W

def RefinementBudgetAt (xs : List ℝ) (B Λ W C l r : ℝ) : Prop :=
  (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y) ≤ C*W

def NegativeBudgetAt (xs : List ℝ) (B Λ W C l r : ℝ) : Prop :=
  (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y) ≤ C*W

def AbsoluteBudgetAt (xs : List ℝ) (B Λ W C l r : ℝ) : Prop :=
  (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
    (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).splitGain p B Λ|) ≤ C*W ∧
  (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
    (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).positiveGain p B Λ|) ≤ C*W

/-- All analytic budgets needed by a dyadic band, with one common constant.
Every quantity is a literal cut state or an actual Cartesian split. -/
structure BandBudgetAt (xs : List ℝ) (B Λ W u ξ C : ℝ) : Prop where
  pad_large : 2 ≤ B
  envelope : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+C/u)*(s+B)
  threshold : ∀ x ∈ Icc (u/8) ((1+3*ξ)*u),∀ K : ℕ,
    ThresholdPrefix xs.length (fun j => xs[j.val]) (Real.exp x) K →
      ThresholdEstimates xs.length (fun j => xs[j.val]) K (Real.exp x) B Λ W u C
  full : FullBandEstimates xs.length (fun j => xs[j.val]) (u/8) ((1+3*ξ)*u) B Λ W u C
  window : ∀ a m : ℕ,a+m<xs.length →
    (∀ i : Fin xs.length,a ≤ i.val → i.val ≤ a+m →
      0<rankedValue xs.length (fun j => xs[j.val]) i ∧
        Real.log (rankedValue xs.length (fun j => xs[j.val]) i) ∈ Icc (u/8) ((1+3*ξ)*u)) →
    WindowEstimates xs.length (fun j => xs[j.val]) a m B Λ W u C
  integrated : ∀ l r : ℝ,Real.log (Real.exp (u/8)-B) ≤ l → l ≤ r →
    r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) → IntegratedBudgetAt xs B Λ W C l r
  refinement_pointwise : ∀ y ∈ Icc (Real.log (Real.exp (u/8)-B)) (Real.log (Real.exp ((1+3*ξ)*u)-B)),
    effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y ≤
      effectiveRankLog xs.length (fun j => xs[j.val]) B Λ y-Real.log Λ+
        (C/u)*((effectiveRankCount xs.length (fun j => xs[j.val]) B y : ℝ)+1)
  refinement_integrated : ∀ l r : ℝ,Real.log (Real.exp (u/8)-B) ≤ l → l ≤ r →
    r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) → RefinementBudgetAt xs B Λ W C l r
  negative : ∀ l r : ℝ,Real.log (Real.exp (u/8)-B) ≤ l → l ≤ r →
    r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) → NegativeBudgetAt xs B Λ W C l r
  absolute : ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
    r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) → AbsoluteBudgetAt xs B Λ W C l r
  sliding : Real.log (Real.exp ((1+2*ξ)*u)-B)+Silver.nu⁻¹*Real.log u+Real.log Silver.rho ≤
    Real.log (Real.exp ((1+3*ξ)*u)-B)

theorem BandBudgetAt.mono {xs : List ℝ} {B Λ W u ξ C D : ℝ}
    (h : BandBudgetAt xs B Λ W u ξ C) (hCD : C ≤ D) (hW : 0 ≤ W) (hu : 0<u) :
    BandBudgetAt xs B Λ W u ξ D := by
  have hCW := mul_le_mul_of_nonneg_right hCD hW
  have hdiv := div_le_div_of_nonneg_right hCD hu.le
  refine ⟨h.pad_large,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.sliding⟩
  · intro s hs
    exact (h.envelope s hs).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hdiv) (by linarith [h.pad_large]))
  · intro x hx K hK
    exact (h.threshold x hx K hK).mono hCD hW (Real.exp_nonneg _) hu.le
  · exact ⟨h.full.1.trans (mul_le_mul_of_nonneg_right hCW hu.le),h.full.2.1.trans hCW,h.full.2.2.trans hCW⟩
  · intro a m ham hband
    exact (h.window a m ham hband).mono hCD hW hu.le
  · intro l r hl hlr hr
    have hh := h.integrated l r hl hlr hr
    exact ⟨hh.1.trans hCW,hh.2.trans hCW⟩
  · intro y hy
    exact (h.refinement_pointwise y hy).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hdiv (by positivity)))
  · intro l r hl hlr hr
    exact (h.refinement_integrated l r hl hlr hr).trans hCW
  · intro l r hl hlr hr
    exact (h.negative l r hl hlr hr).trans hCW
  · intro l r hl hlr hr
    have hh := h.absolute l r hl hlr hr
    exact ⟨hh.1.trans hCW,hh.2.trans hCW⟩

theorem uniform_band_budgets (D : CounterexampleRanks) (ξ c1 η : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hη : 0<η) (hη1 : η<1) :
    ∃ C : ℝ,0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-η)*rankX D k →
      BandBudgetAt (D.sequence.schedules k) (Real.exp (c1*u))
        (counterPadding D.sequence k) (rankW D k) u ξ C := by
  let β := 1+3*ξ
  have hcα : c1<(1/8:ℝ) := by linarith
  have hαβ : (1/8:ℝ) ≤ β := by dsimp [β]; linarith
  obtain ⟨F,hF,uF,huF,huniform⟩ := uniform_band_conditions D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨P,hP,uP,huP,hpoint⟩ := pointwise_lemma D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨I,hI,uI,huI,hintegral⟩ := integrated_lemma D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨R,hR,uR,huR,hrefine⟩ := refinement_lemma D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨N,hN,uN,huN,hnegative⟩ := negative_mass_lemma D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨G,hG,uG,huG,habsolute⟩ := absolute_gain_lemma D (1/8) β c1 η hc1 hcα hαβ hη hη1
  obtain ⟨uS,huS,hslide⟩ := band_sliding_margin c1 ξ hcα hξ
  let C := F+P+I+R+N+G+1
  have hC : 0<C := by dsimp [C]; linarith
  have hFC : F ≤ C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hIC : I ≤ C := by dsimp [C]; linarith
  have hRC : R ≤ C := by dsimp [C]; linarith
  have hNC : N ≤ C := by dsimp [C]; linarith
  have hGC : G ≤ C := by dsimp [C]; linarith
  let u0 := max uF (max uP (max uI (max uR (max uN (max uG uS)))))
  refine ⟨C,hC,u0,huF.trans (le_max_left _ _),?_⟩
  filter_upwards [huniform,hpoint,hintegral,hrefine,hnegative,habsolute] with k hf hp hi hr hn hg
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨huf,hup,hui,hur,hun,hug,hus⟩ := hlimits
  have huone : 1 ≤ u := huF.trans huf
  have hu0 : 0<u := by linarith
  have hW : 0 ≤ rankW D k := hf.1.le
  have hscale := hf.2.2.2 u huf hmargin
  have hpt := hp u hup hmargin
  have hint := hi u hui hmargin
  have href := hr u hur hmargin
  have hneg := hn u hun hmargin
  have habs := hg u hug hmargin
  have hsl := hslide u hus
  let xs := D.sequence.schedules k
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  have hCW : 0 ≤ C*W := mul_nonneg hC.le hW
  have hweightC : ∀ a m : ℕ,a+m<xs.length →
      (∀ i : Fin xs.length,a ≤ i.val → i.val ≤ a+m →
        0<rankedValue xs.length (fun j => xs[j.val]) i ∧
          Real.log (rankedValue xs.length (fun j => xs[j.val]) i) ∈ Icc (u/8) (β*u)) →
      WindowEstimates xs.length (fun j => xs[j.val]) a m B Λ W u C := by
    intro a m ham hband
    have hband' : ∀ i : Fin xs.length,a ≤ i.val → i.val ≤ a+m →
        0<rankedValue xs.length (fun j => xs[j.val]) i ∧
          Real.log (rankedValue xs.length (fun j => xs[j.val]) i) ∈ Icc ((1/8)*u) (β*u) := by
      simpa only [div_eq_mul_inv,mul_comm,one_mul,β,B] using hband
    exact (hpt.2.2 a m ham hband').mono hPC hW hu0.le
  refine ⟨hscale.1,?_,?_,?_,hweightC,?_,?_,?_,?_,?_,hsl⟩
  · intro s hs
    have hphi := hscale.2.1 s hs
    have hdiv := div_le_div_of_nonneg_right hFC hu0.le
    have hm := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hdiv) (by linarith [Real.exp_pos (c1*u)] : 0 ≤ s+B)
    exact hphi.trans hm
  · intro x hx K hK
    have hx' : x ∈ Icc ((1/8)*u) (β*u) := by simpa only [div_eq_mul_inv,mul_comm,one_mul,β,B] using hx
    exact (hpt.1 x hx' K hK).mono hPC hW (Real.exp_nonneg _) hu0.le
  · exact windowEstimates_full_band xs.length (fun j => xs[j.val]) (u/8) (β*u) B Λ W u C hCW hu0.le hweightC
  · intro l r hl hlr hr'
    have hl' : Real.log (Real.exp ((1/8)*u)-B) ≤ l := by simpa only [div_eq_mul_inv,mul_comm,one_mul,β,B] using hl
    have hh := hint l r hl' hlr hr'
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right hIC hW),hh.2.trans (mul_le_mul_of_nonneg_right hIC hW)⟩
  · intro y hy
    have hy' : y ∈ Icc (Real.log (Real.exp ((1/8)*u)-B)) (Real.log (Real.exp (β*u)-B)) := by
      simpa only [div_eq_mul_inv,mul_comm,one_mul,β,B] using hy
    have hh := href.1 y hy'
    have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hRC hu0.le)
      (show 0 ≤ (effectiveRankCount xs.length (fun j => xs[j.val]) B y : ℝ)+1 by positivity)
    exact hh.trans (add_le_add le_rfl hm)
  · intro l r hl hlr hr'
    have hl' : Real.log (Real.exp ((1/8)*u)-B) ≤ l := by simpa only [div_eq_mul_inv,mul_comm,one_mul,β,B] using hl
    exact (href.2 l r hl' hlr hr').trans (mul_le_mul_of_nonneg_right hRC hW)
  · intro l r hl hlr hr'
    have hl' : Real.log (Real.exp ((1/8)*u)-B) ≤ l := by simpa only [div_eq_mul_inv,mul_comm,one_mul,β,B] using hl
    exact (hneg l r hl' hlr hr').trans (mul_le_mul_of_nonneg_right hNC hW)
  · intro l r hl hlr hr'
    have hBα : B<Real.exp ((1/8)*u) := Real.exp_lt_exp.mpr (by nlinarith)
    have hlo : Real.log (Real.exp ((1/8)*u)-B) ≤ l :=
      (Real.log_le_log (sub_pos.mpr hBα) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) B)).trans hl
    have hτ : 0 ≤ Silver.nu⁻¹*Real.log u := mul_nonneg (inv_nonneg.mpr Silver.nu_positive.le) (Real.log_nonneg huone)
    have hhi : r+Real.log Silver.rho ≤ Real.log (Real.exp (β*u)-B) := by
      change Real.log (Real.exp ((1+2*ξ)*u)-B)+Silver.nu⁻¹*Real.log u+Real.log Silver.rho ≤
        Real.log (Real.exp (β*u)-B) at hsl
      linarith
    have hh := habs l r hlo hlr hhi
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right hGC hW),hh.2.trans (mul_le_mul_of_nonneg_right hGC hW)⟩

end
end SilverAudit.Bands
