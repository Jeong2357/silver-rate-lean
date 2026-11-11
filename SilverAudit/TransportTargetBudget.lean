-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportTargetWeight

namespace SilverAudit.Transport
open Bands Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 7500000

theorem jointDelayed_antitone (T : ScheduleTree) (B Λ η l r ell L : ℝ) (hL : ell ≤ L) :
    T.jointDelayedVertices B Λ η l r L ⊆ T.jointDelayedVertices B Λ η l r ell := by
  intro p hp
  obtain ⟨hpband,hgood,b,hdelay⟩ := Finset.mem_filter.mp hp
  have hpB := (Finset.mem_filter.mp hpband).2.1
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hL)
  have hh := mul_le_mul_of_nonneg_right hexp (sub_pos.mpr hpB).le
  exact Finset.mem_filter.mpr ⟨hpband,hgood,b,hdelay.trans_le hh⟩

/-- Uniform source target-weight estimate. The only varying input is the
already proved complement estimate for A; all other exceptional families
are charged to the actual structural and layer budgets. -/
theorem transport_target_weight_lemma (D : CounterexampleRanks) (ξ c1 θ a βt CA : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) (hβt : βt<1) (hCA : 0 ≤ CA) :
    ∃ ell β C : ℝ,2*Real.log Silver.rho+2 ≤ ell ∧ β<1 ∧ 0<C ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
      ∀ A : Finset (List Bool),
        (∑ v ∈ T.effectiveOpenBand B l r\A,T.effectiveWeight B v) ≤ CA*rankW D k*u^βt →
        (∑ v ∈ transportExcluded T A B Λ η l r ell,T.effectiveWeight B v) ≤ C*rankW D k*u^β := by
  obtain ⟨ell0,Ce,hell0,hCe,u0,hu0,hs⟩ := structural_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  let ell := max ell0 (2*Real.log Silver.rho+2)
  let F := Ce+(2*Real.exp ell)^Silver.nu
  let β := max βt (2*a)
  let C := CA+6*F+2*Ce+1
  have hell : 0<ell := hell0.trans_le (le_max_left _ _)
  have hF : 0<F := by dsimp only [F]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨ell,β,C,le_max_right _ _,max_lt hβt ha2,hC,u0,hu0,?_⟩
  filter_upwards [hs,rankHeight_eventually_positive D] with k hsk hh
  intro u hu hmargin
  have hu1 : 1 ≤ u := hu0.trans hu
  have hu0' : 0<u := by linarith
  have hW : 0 ≤ rankW D k := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hpt : u^βt ≤ u^β := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hp2 : u^(2*a) ≤ u^β := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
  have hp1 : 1 ≤ u^β := Real.one_le_rpow hu1 ((by positivity : 0 ≤ 2*a).trans (le_max_right _ _))
  dsimp only
  intro l r hl hlr hr A hcomp
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hbudget := hsk u hu hmargin
  have hbase := hbudget l r hl hlr hr
  have hsmall (l' : ℝ) (hl' : Real.log (Real.exp (u/4)-B) ≤ l') (hlr' : l' ≤ r) :
      (∑ v ∈ T.jointDelayedVertices B Λ η l' r ell0,T.effectiveWeight B v)+
        (∑ v ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B v)+
        (∑ v ∈ T.bottomLayer B l' r ell,T.effectiveWeight B v) ≤ F*W :=
    (hbudget l' r hl' hlr' hr).2.1 ell hell
  have hnonneg (S : Finset (List Bool)) : 0 ≤ ∑ v ∈ S,T.effectiveWeight B v :=
    Finset.sum_nonneg (fun v hv => T.effectiveWeight_nonneg B v)
  have hFront : (∑ v ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B v) ≤ F*W := by
    linarith only [hsmall l hl hlr,hnonneg (T.jointDelayedVertices B Λ η l r ell0),hnonneg (T.bottomLayer B l r ell)]
  have hBottom : (∑ v ∈ T.bottomLayer B l r ell,T.effectiveWeight B v) ≤ F*W := by
    linarith only [hsmall l hl hlr,hnonneg (T.jointDelayedVertices B Λ η l r ell0),hnonneg (T.frontierPaths (B+Real.exp r))]
  have hDelay0 : (∑ v ∈ T.jointDelayedVertices B Λ η l r ell0,T.effectiveWeight B v) ≤ F*W := by
    linarith only [hsmall l hl hlr,hnonneg (T.bottomLayer B l r ell),hnonneg (T.frontierPaths (B+Real.exp r))]
  have hDelay : (∑ v ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B v) ≤ F*W :=
    (Finset.sum_le_sum_of_subset_of_nonneg (jointDelayed_antitone T B Λ η l r ell0 ell (le_max_left _ _))
      (fun v hv hn => T.effectiveWeight_nonneg B v)).trans hDelay0
  let l' := max l (r-ell)
  have hl' : Real.log (Real.exp (u/4)-B) ≤ l' := hl.trans (le_max_left _ _)
  have hlr' : l' ≤ r := max_le hlr (by linarith only [hell])
  have hTop0 : (∑ v ∈ T.bottomLayer B l' r ell,T.effectiveWeight B v) ≤ F*W := by
    linarith only [hsmall l' hl' hlr',hnonneg (T.jointDelayedVertices B Λ η l' r ell0),hnonneg (T.frontierPaths (B+Real.exp r))]
  have hTop : (∑ v ∈ topLayer T B l r ell,T.effectiveWeight B v) ≤ F*W :=
    (Finset.sum_le_sum_of_subset_of_nonneg (topLayer_bottom_cover T B l r ell)
      (fun v hv hn => T.effectiveWeight_nonneg B v)).trans hTop0
  have hf := transport_target_weight_finite T (cartesianTree_valid _) A B Λ η l r ell (Real.exp_nonneg _)
  have hts := mul_le_mul_of_nonneg_left hpt (mul_nonneg hCA hW)
  have h2s := mul_le_mul_of_nonneg_left hp2 (mul_nonneg hCe.le hW)
  have h1s := mul_le_mul_of_nonneg_left hp1 (mul_nonneg hF.le hW)
  have hWp : 0 ≤ W*u^β := mul_nonneg hW (Real.rpow_nonneg hu0'.le _)
  change _ ≤ C*W*u^β
  dsimp only [C]
  nlinarith only [hf,hcomp,hbase.1,hFront,hBottom,hDelay,hTop,hts,h2s,h1s,hWp]

end
end SilverAudit.Transport
