-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowArcChain

namespace SilverAudit.Shallow
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar fallback inequality is instantiated with the literal tree
masses, debt-corrected pivots, and retained suffix energy. -/
theorem ActualSetup.cost_bound {n : ℕ} {Q : Trajectory.Data E n} {T : ScheduleTree} {p : List Bool}
    {F Z C e : ℝ} (A : ActualSetup Q T p F Z C e) (B Λ η O h P E0 : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hp : T.IsGood p B Λ η)
    (hL : T.IsGood (p++[false]) B Λ η) (hR : T.IsGood (p++[true]) B Λ η)
    (hterm : terminalPathPadding p Λ=0) (hC : 0<C) (he : 0 ≤ e) (hF : 0<F) (hO : 0<O) (hh : 2<h)
    (hQnorm : ‖Q.x 0‖^2=1) (hE0 : 0 ≤ E0)
    (hord : O ≤ (1+e)*T.intervalMass ((p++[true])++[true]))
    (hfinal : (((T.vertexValue (p++[true])-1)/F)*((h-1)/O)*P)^2*E0 ≤
      Q.d (Fin.last n)+‖Q.g (Fin.last n)‖^2/2) :
    E0*P^2*((h-2)/ArcCost.phi (prefixMax (T.descend p).schedule))^2*
      Real.exp (-3*((C+1)*e)-2*(|T.effectiveGain p Λ|+|T.effectiveGain (p++[false]) Λ|+|T.effectiveGain (p++[true]) Λ|)) ≤
      (Q.d (Fin.last n)+‖Q.g (Fin.last n)‖^2/2)/A.sourceNorm := by
  let θ := physicalClocks T p
  let t := T.intervalMass ((p++[false])++[false])
  let u := T.intervalMass ((p++[false])++[true])
  let k := T.virtualPivot (p++[false])
  let ell := T.virtualPivot p
  let kR := T.virtualPivot (p++[true])
  let ML := T.intervalMass (p++[false])
  let MR := T.intervalMass (p++[true])
  let M := T.intervalMass p
  let MRL := T.intervalMass ((p++[true])++[false])
  let MRR := T.intervalMass ((p++[true])++[true])
  let e1 := (C+1)*e
  have hpos := physicalClocks_positive T p B Λ η hB hΛ hη hp hL
  have hk : 0<k := hpos 1
  have hell : 0<ell := hpos 3
  have hkR : 0<kR := (T.record_virtual_split (p++[true]) B Λ η hB hΛ hη hR).1
  have hML := (T.record_virtual_split (p++[false]) B Λ η hB hΛ hη hL).2.1
  have hD : clockD θ=t*ML/(k*u) := by
    have hH : clockHeight θ+θ 2=ML := by
      change (t+k)+u=ML
      change ML=t+u+k at hML
      linarith only [hML]
    unfold clockD
    rw [hH]
    rfl
  have hn := A.norm_control
  rw [hQnorm,mul_one,hD] at hn
  have hRatio : clockRatio (physicalClocks T p)=u/ell := by rfl
  rw [hRatio] at hn
  have hnorm : (A.sourceNorm/(((u/ell)^2*(t*ML/(k*u)))*1))*(F/MRL)^2 ≤ 1+e1 := by
    have he0 : 1+C*e ≤ 1+e1 := by dsimp only [e1]; nlinarith only [he]
    simpa only [mul_one,MRL] using hn.trans he0
  have he1 : 0 ≤ e1 := mul_nonneg (by linarith) he
  have hord1 : O ≤ (1+e1)*MRR := by
    have he01 : e ≤ e1 := by dsimp only [e1]; nlinarith only [mul_nonneg hC.le he]
    exact hord.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) he01) (intervalMass_positive T _).le)
  have hphi : M ≤ ArcCost.phi (prefixMax (T.descend p).schedule) := by
    have hh := ArcCost.phi_lower _ (prefixMax_nonneg (T.descend p).schedule)
    dsimp only [M,ScheduleTree.intervalMass]
    linarith only [hh]
  have hR1 : kR ≤ T.vertexValue (p++[true])-1 := by
    dsimp only [kR,ScheduleTree.virtualPivot]
    linarith only [T.leftDebt_nonneg (p++[true])]
  have hcost := shallow_fallback_cost t u k ell kR ML MR M MRL MRR h 1 A.sourceNorm F O
    (ArcCost.phi (prefixMax (T.descend p).schedule)) (T.vertexValue (p++[true])-1) e1
    (intervalMass_positive T _) (intervalMass_positive T _) hk hell hkR
    (intervalMass_positive T _) (intervalMass_positive T _) (intervalMass_positive T _)
    (intervalMass_positive T _) (intervalMass_positive T _) hh (by norm_num) A.sourceNorm_positive hF hO
    hphi hR1 he1 hnorm hord1
  have htL : terminalPathPadding (p++[false]) Λ=0 := terminalPathPadding_left p Λ
  have htR : terminalPathPadding (p++[true]) Λ=0 := by rw [terminalPathPadding_right,hterm]
  have hG := T.effectiveGain_eq_virtual p Λ hterm
  have hGL := T.effectiveGain_eq_virtual (p++[false]) Λ htL
  have hGR := T.effectiveGain_eq_virtual (p++[true]) Λ htR
  change T.effectiveGain p Λ=gain ML MR ell M at hG
  change T.effectiveGain (p++[false]) Λ=gain t u k ML at hGL
  change T.effectiveGain (p++[true]) Λ=gain MRL MRR kR MR at hGR
  rw [← hG,← hGL,← hGR] at hcost
  have hnonneg : 0 ≤ E0*P^2 := mul_nonneg hE0 (sq_nonneg P)
  have hm := mul_le_mul_of_nonneg_left hcost hnonneg
  have hdiv := div_le_div_of_nonneg_right hfinal A.sourceNorm_positive.le
  have hprodId : E0*P^2*((1/A.sourceNorm)*((T.vertexValue (p++[true])-1)/F)^2*((h-1)/O)^2)=
      ((((T.vertexValue (p++[true])-1)/F)*((h-1)/O)*P)^2*E0)/A.sourceNorm := by ring
  calc
    _ = E0*P^2*(((h-2)/ArcCost.phi (prefixMax (T.descend p).schedule))^2*
      Real.exp (-3*e1-2*(|T.effectiveGain p Λ|+|T.effectiveGain (p++[false]) Λ|+|T.effectiveGain (p++[true]) Λ|))) := by ring
    _ ≤ E0*P^2*((1/A.sourceNorm)*((T.vertexValue (p++[true])-1)/F)^2*((h-1)/O)^2) := hm
    _ = _ := hprodId
    _ ≤ _ := hdiv

end
end SilverAudit.Shallow
