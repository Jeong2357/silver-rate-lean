-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaskedPowerBudget

namespace SilverAudit.Transport
open Bands Tiles Filter SimpleGraph
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 10000000

def stretchedRemainder (c u : ℝ) : ℝ := Real.exp (-c*Real.log u/Real.log (Real.log u))

structure WeightsConclusion (T : ScheduleTree) (A V : Finset (List Bool)) (B Λ η u W c0 a ε rem C : ℝ)
    (H : List Bool → ℝ) : Prop where
  bounds : ∀ v ∈ V,0 ≤ H v ∧ H v ≤ 1
  marked : (∑ v ∈ V,(1-H v)*T.effectiveWeight B v*T.splitGain v B Λ) ≤ C*W*(u^(-c0)+rem)
  variation : ∀ v b : V,∀ p : (bandForestGraph V).Walk v b,p.length ≤ tileDepth u+2 →
    (∀ d ∈ p.darts,T.IsGood d.fst.val B Λ η ∧ T.IsGood d.snd.val B Λ η) →
    |H v.val-H b.val| ≤ C*ε*H b.val+C*rem
  selected : ∀ v ∈ V,0<H v → v ∈ A
  descendants : ∀ v ∈ V,0<H v → ∀ a : List Bool,a.length ≤ tileDepth u+2 →
    v++a ∈ T.jointGoodVertices V B Λ η
  ancestors : ∀ v ∈ V,0<H v → ∀ a : List Bool,a.length ≤ tileDepth u+2 →
    ∀ j : ℕ,j ≤ tileDepth u+2 → j ≤ (v++a).length ∧ ancestorPath (v++a) j ∈ T.jointGoodVertices V B Λ η
  power_kept : (∑ v ∈ V,T.splitDrop v B Λ)-C*W*(u^(-c0)+rem+u^(-a)) ≤
    Silver.coefficient*(∑ v ∈ V.filter (fun v => 0<H v),T.effectiveWeight B v*H v*T.effectiveGain v Λ)

theorem positive_mask_sum {α : Type*} (V : Finset α) (H f : α → ℝ) (hH : ∀ v ∈ V,0 ≤ H v) :
    (∑ v ∈ V,H v*f v)=∑ v ∈ V.filter (fun v => 0<H v),H v*f v := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hp : 0<H v
  · simp only [if_pos hp]
  · have hz : H v=0 := le_antisymm (le_of_not_gt hp) (hH v hv)
    simp [hz]

/-- Every conclusion of the source weights lemma follows uniformly from
the proved actual neighborhoods, for any fixed sufficiently small epsilon. -/
theorem band_weights_from_neighborhoods (D : CounterexampleRanks)
    (ξ c1 θ a L c0 κ0 κ1 ell Cn : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a)
    (hL : 2*Real.log Silver.rho+2 ≤ L) (hc0 : 0<c0) (hκ0 : 0<κ0) (hκ01 : κ0<κ1)
    (hell : Real.log Silver.rho<ell) (hCn : 0<Cn) :
    ∃ C : ℝ,0<C ∧ ∀ ε : ℝ,0<ε → ε ≤ 1/4 → ∃ c : ℝ,0<c ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
      ∀ A : Finset (List Bool),(∀ v ∈ A,T.IsJointGood v B Λ η) →
        NeighborhoodConclusion T A B Λ η l r L u (rankW D k) c0 κ0 κ1 ell Cn →
      let s := ε/(ell*((tileDepth u:ℝ)+4))
      let H := logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s
      WeightsConclusion T A (T.effectiveOpenBand B l r) B Λ η u (rankW D k) c0 a ε (stretchedRemainder c u) C H := by
  obtain ⟨Cp,hCp,up,hup,hpower⟩ := masked_power_budget_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨δp,hδp,hprotect⟩ := positive_mask_protected
  obtain ⟨δv,hδv,hvariation⟩ := actual_mask_variation
  obtain ⟨P,hP,ub,hub,hbudgets⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  let C := Cn+Silver.coefficient*Cn+Cp+5
  have hC : 0<C := by dsimp only [C]; have hh := Silver.coefficient_positive; positivity
  have hC4 : (4:ℝ) ≤ C := by dsimp only [C]; have hh := mul_pos Silver.coefficient_positive hCn; linarith
  have hCCn : Cn ≤ C := by dsimp only [C]; have hh := mul_pos Silver.coefficient_positive hCn; linarith
  have hCCf : Silver.coefficient*Cn ≤ C := by dsimp only [C]; linarith
  have hCCp : Cp ≤ C := by dsimp only [C]; have hh := mul_pos Silver.coefficient_positive hCn; linarith
  refine ⟨C,hC,?_⟩
  intro ε hε hε1
  have hell0 : 0<ell := Silver.log_rho_positive.trans hell
  have hL0 : 0<L := by linarith only [hL,Silver.log_rho_positive]
  obtain ⟨c,hc,hr⟩ := logistic_remainder_decay κ0 κ1 ell ε hκ01 hell0 hε
  obtain ⟨ur,hur⟩ := eventually_atTop.mp hr
  obtain ⟨ud,hud⟩ := eventually_atTop.mp (tile_depth_radius L κ0 hL0 hκ0)
  obtain ⟨uη,huη⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop ha).eventually_le_const (lt_min hδp hδv))
  let u0 := max up (max ub (max ur (max ud uη)))
  refine ⟨c,hc,u0,hup.trans (le_max_left _ _),?_⟩
  filter_upwards [hpower,hbudgets,rankHeight_eventually_positive D] with k hpk hbk hh
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hup',hub',hur',hud',huη'⟩ := hlimits
  have hu1 : 1 ≤ u := hup.trans hup'
  have hu0 : 0<u := by linarith
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hB : 2 ≤ B := (hbk u hub' hmargin).pad_large
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hηp : η ≤ δp := (huη u huη').trans (min_le_left _ _)
  have hηv : η ≤ δv := (huη u huη').trans (min_le_right _ _)
  dsimp only
  intro l r hl hlr hr A hA hNC
  let V := T.effectiveOpenBand B l r
  let s := ε/(ell*((tileDepth u:ℝ)+4))
  let H := logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s
  let rem := Real.exp (-s*((collarCount κ0 κ1 ell u:ℝ)*ell/2-ell))
  let ru := stretchedRemainder c u
  obtain ⟨hJ,hrem⟩ := hur u hur'
  obtain ⟨hs,hsmall⟩ := logistic_slope_small ε ell (tileDepth u) hε.le (by linarith only [hε1]) hell0
  have hMark := logistic_marked_gain T A B Λ η l r L u W c0 κ0 κ1 ell Cn s hNC hs hell0.le hJ hsmall
  have hBounds : ∀ v,0 ≤ H v ∧ H v ≤ 1 := fun v => logisticTransportMask_bounds T A B Λ η l r L u κ0 κ1 ell s hs hell0.le v
  have hProtected := hprotect T A B Λ η l r L u κ0 κ1 ell s (cartesianTree_valid _) hB hΛ hη hηp hL hell0.le hA (hud u hud')
  have hGoodSupport : ∀ v ∈ V,0<H v → T.IsJointGood v B Λ η := fun v hv hpos => hA v (hProtected v hv hpos).1
  have hremru : rem ≤ ru := hrem
  have hru : 0 ≤ ru := Real.exp_nonneg _
  have herror : 0 ≤ u^(-c0)+ru := add_nonneg (Real.rpow_nonneg hu0.le _) hru
  have hMarked : (∑ v ∈ V,(1-H v)*T.effectiveWeight B v*T.splitGain v B Λ) ≤ Cn*W*(u^(-c0)+ru) := by
    have hm : (∑ v ∈ V,(1-H v)*T.effectiveWeight B v*T.splitGain v B Λ) ≤ Cn*W*(u^(-c0)+rem) := hMark.2
    exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hremru) (mul_nonneg hCn.le hW))
  have hPower := hpk u hup' hmargin l r hl hlr hr H (Cn*(u^(-c0)+ru))
    (fun v hv => hBounds v) hGoodSupport (by nlinarith only [hMarked])
  refine {
    bounds := fun v hv => hBounds v
    marked := hMarked.trans (by
      have hh := mul_le_mul_of_nonneg_right hCCn (mul_nonneg hW herror)
      nlinarith only [hh])
    variation := ?_
    selected := fun v hv hpos => (hProtected v hv hpos).1
    descendants := ?_
    ancestors := ?_
    power_kept := ?_
  }
  · intro v b p hlen hgood
    have hv : |H v.val-H b.val| ≤ 4*ε*H b.val+4*rem :=
      hvariation T A B Λ η l r L u κ0 κ1 ell ε hB hΛ hη hηv hell hε.le hε1 hJ v b p hlen hgood
    have h1 := mul_le_mul_of_nonneg_right hC4 (mul_nonneg hε.le (hBounds b.val).1)
    have h2 := mul_le_mul_of_nonneg_right hC4 hru
    nlinarith only [hv,h1,h2,hremru]
  · intro v hv hpos a ha
    obtain ⟨hm,hg,hanc⟩ := (hProtected v hv hpos).2 a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1,hg⟩
  · intro v hv hpos a ha j hj
    obtain ⟨hj',hm,hg⟩ := ((hProtected v hv hpos).2 a ha).2.2 j hj
    exact ⟨hj',Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1,hg⟩⟩
  · have hsum : (∑ v ∈ V,T.effectiveWeight B v*H v*T.effectiveGain v Λ)=
        ∑ v ∈ V.filter (fun v => 0<H v),T.effectiveWeight B v*H v*T.effectiveGain v Λ := by
      have hh := positive_mask_sum V H (fun v => T.effectiveWeight B v*T.effectiveGain v Λ) (fun v hv => (hBounds v).1)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
    rw [hsum] at hPower
    have h1 := mul_le_mul_of_nonneg_right hCCf herror
    have h2 := mul_le_mul_of_nonneg_right hCCp (Real.rpow_nonneg hu0.le (-a))
    have h3 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hW
    nlinarith only [hPower,h3]

end
end SilverAudit.Transport
