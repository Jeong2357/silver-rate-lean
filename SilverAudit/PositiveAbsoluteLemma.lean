-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArrayPropertyTransport

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- The literal local positive-mass gain on the original Cartesian intervals. -/
def ScheduleTree.positiveGain (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  Silver.gain (positiveMass (T.descend (p++[false])).schedule+B)
    (positiveMass (T.descend (p++[true])).schedule+B+terminalPathPadding p Λ)
    (T.vertexValue p-B) (positiveMass (T.descend p).schedule+B+terminalPathPadding p Λ)

theorem ScheduleTree.positivePart_gain (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (B Λ : ℝ) :
    T.positivePart.splitGain p B Λ=T.positiveGain p B Λ := by
  unfold splitGain positiveGain
  rw [T.positivePart_mass,T.positivePart_mass,T.positivePart_mass,T.positivePart_value_eq hT p,
    terminalPathPadding_left,terminalPathPadding_right,add_zero]

/-- The positive-mass half of the source absolute-gain lemma on the original
actual Cartesian vertices, derived using the original signed GD cut floor. -/
theorem positive_absolute_lemma (D : CounterexampleRanks) (α β c1 θ : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ,0 < K ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r+Real.log Silver.rho ≤ Real.log (Real.exp (β*u)-B) →
        (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
          (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).positiveGain p B Λ|) ≤ K*rankW D k := by
  obtain ⟨P,hP,u1,hu1,hpoint⟩ := pointwise_lemma D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨F,hF,u2,hu2,huniform⟩ := uniform_band_conditions D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨I,hI,u3,hu3,hrefine⟩ := positive_refinement_lemma D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨K,hK,hfinite⟩ := signed_absolute_band_finite F P I hF hP hI
  let u0 := max u1 (max u2 u3)
  have hu0 : 1 ≤ u0 := hu1.trans (le_max_left _ _)
  refine ⟨K,hK,u0,hu0,?_⟩
  filter_upwards [hpoint,huniform,hrefine] with k hp hs hr
  obtain ⟨hW,hterminal,herror,hscale⟩ := hs
  intro u hu hmargin
  have hu1' : u1 ≤ u := (le_max_left _ _).trans hu
  have hu2' : u2 ≤ u := (le_max_left u2 u3).trans ((le_max_right u1 (max u2 u3)).trans hu)
  have hu3' : u3 ≤ u := (le_max_right u2 u3).trans ((le_max_right u1 (max u2 u3)).trans hu)
  have hup : 0 < u := by linarith [hu1.trans hu1']
  have hLH : α*u ≤ β*u := mul_le_mul_of_nonneg_right hαβ hup.le
  obtain ⟨hB,hphi,hthreshold⟩ := hscale u hu2' hmargin
  obtain ⟨hthresholdPoint,hfull,hwindow⟩ := hp u hu1' hmargin
  have hRefIntegral := (hr u hu3' hmargin).2
  let xs := D.sequence.schedules k
  let ys := xs.map (fun q => max q 0)
  let n := xs.length
  let h : Fin n → ℝ := fun j => xs[j.val]
  let hpos : Fin n → ℝ := fun j => max (h j) 0
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  have hlow := hthreshold (α*u) ⟨le_rfl,hLH⟩
  have hhigh := hthreshold (β*u) ⟨hLH,le_rfl⟩
  have hBL : B < Real.exp (α*u) := by dsimp [B]; linarith [hlow.1]
  have hpeakArray : ∃ i : Fin n,Real.exp (β*u) < rankedValue n hpos i := by
    refine ⟨D.rank k,?_⟩
    change Real.exp (β*u) < rankedValue n (fun j => max (h j) 0) (D.rank k)
    rw [rankedValue_positive_part]
    exact hhigh.2.2.1
  have hpointArray : ∀ x ∈ Icc (α*u) (β*u),∀ N : ℕ,ThresholdPrefix n hpos (Real.exp x) N →
      ThresholdEstimates n hpos N (Real.exp x) B Λ (rankW D k) u P := by
    intro x hx N hN
    exact (hthresholdPoint x hx N hN.of_positive_part).positive_part
  have hwindowArray : ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue n hpos i ∧ Real.log (rankedValue n hpos i) ∈ Icc (α*u) (β*u)) →
      WindowEstimates n hpos a m B Λ (rankW D k) u P := by
    intro a m ham hband
    exact (hwindow a m ham (by simpa only [hpos,rankedValue_positive_part] using hband)).positive_part
  have hΛ : 0 ≤ Λ := by have hh := D.padding_large k; dsimp [Λ]; linarith
  have hω : 0 < Real.log Silver.rho := Real.log_pos (by linarith [Silver.rho_bounds.1])
  dsimp only
  intro l r hl hlr hrUpper
  have hpeakPos : ∃ i : Fin ys.length,Real.exp (β*u) < rankedValue ys.length (fun j => ys[j.val]) i := by
    exact positive_list_array_transport xs (fun n h => ∃ i : Fin n,Real.exp (β*u) < rankedValue n h i) hpeakArray
  have hpointPos : ∀ x ∈ Icc (α*u) (β*u),∀ N : ℕ,ThresholdPrefix ys.length (fun j => ys[j.val]) (Real.exp x) N →
      ThresholdEstimates ys.length (fun j => ys[j.val]) N (Real.exp x) B Λ (rankW D k) u P := by
    exact positive_list_array_transport xs (fun n h => ∀ x ∈ Icc (α*u) (β*u),∀ N : ℕ,
      ThresholdPrefix n h (Real.exp x) N → ThresholdEstimates n h N (Real.exp x) B Λ (rankW D k) u P) hpointArray
  have hfullPos : FullBandEstimates ys.length (fun j => ys[j.val]) (α*u) (β*u) B Λ (rankW D k) u P := by
    exact positive_list_array_transport xs (fun n h => FullBandEstimates n h (α*u) (β*u) B Λ (rankW D k) u P)
      hfull.positive_part
  have hwindowPos : ∀ a m : ℕ,a+m<ys.length →
      (∀ i : Fin ys.length,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue ys.length (fun j => ys[j.val]) i ∧
        Real.log (rankedValue ys.length (fun j => ys[j.val]) i) ∈ Icc (α*u) (β*u)) →
      WindowEstimates ys.length (fun j => ys[j.val]) a m B Λ (rankW D k) u P := by
    exact positive_list_array_transport xs (fun n h => ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Icc (α*u) (β*u)) →
      WindowEstimates n h a m B Λ (rankW D k) u P) hwindowArray
  have hRefPos : (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget ys.length (fun j => ys[j.val]) B Λ y) ≤ I*rankW D k := by
    have hh := hRefIntegral (l+Real.log Silver.rho/4) (r+Real.log Silver.rho/2)
      (by linarith) (by linarith) (by linarith)
    exact positive_list_array_transport xs (fun n h =>
      (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
        Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y) ≤ I*rankW D k) hh
  have hb := hfinite ys B Λ (rankW D k) u (α*u) (β*u) l r hB hΛ hW hup hLH hBL hl hlr hrUpper
    hpeakPos hphi hpointPos hfullPos hwindowPos hRefPos
  change _ ≤ K*rankW D k
  dsimp only [ys] at hb
  rw [cartesianTree_positive_part] at hb
  simpa only [ScheduleTree.positivePart_effectiveBand _ (cartesianTree_valid xs),
    ScheduleTree.positivePart_weight _ (cartesianTree_valid xs),ScheduleTree.positivePart_gain _ (cartesianTree_valid xs)] using hb

end
end SilverAudit.Bands
