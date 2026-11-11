-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualHighTile

namespace SilverAudit.Tiles
open Bands HighParameters HighInterpolation
noncomputable section
set_option maxHeartbeats 5200000

theorem pair_factor_rational (t u k ell M : ℝ) (ht : 0<t) (hu : 0<u) (hk : 0<k) (hM : 0<M) :
    (k*ell/(t*u))^2*Real.exp (-Real.log (k*M/(t*u)))=k*ell^2/(t*u*M) := by
  rw [Real.exp_neg,Real.exp_log (div_pos (mul_pos hk hM) (mul_pos ht hu))]
  field_simp
  <;> ring

theorem actualPairFactor_rational (T : ScheduleTree) (v a : List Bool) (Λ Ke : ℝ)
    (hv : v.all id=false) (hk : 0<T.virtualPivot (v++a)) :
    actualPairFactor T v Λ Ke a=
      T.virtualPivot (v++a)*(relativePivot T v Ke (followingTarget a))^2/
        (T.intervalMass ((v++a)++[false])*T.intervalMass ((v++a)++[true])*T.intervalMass (v++a)) := by
  unfold actualPairFactor
  rw [T.effectiveGain_eq_virtual (v++a) Λ (terminalPadding_descendant v a Λ hv)]
  unfold Silver.gain
  exact pair_factor_rational _ _ _ _ _ (Shallow.intervalMass_positive T _) (Shallow.intervalMass_positive T _) hk (Shallow.intervalMass_positive T _)

theorem parameters_pair_normalization (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s Ke : ℝ)
    (hM : ∀ i,0<M i) (hK : ∀ i,0<K i) (hs : 0<s) (hKe : 0<Ke)
    (h1 : M 3+M 4+K 1=M 1) (h2 : M 5+M 6+K 2=M 2) :
    let θ := parametersFromTree M K s
    1/(θ 0^2*(M 6/Ke)^2*determinant1 θ*determinant2 θ)=
      (K 1*K 0^2/(M 3*M 4*M 1))*(K 2*Ke^2/(M 5*M 6*M 2)) := by
  dsimp only
  change 1/((M 4/K 0)^2*(M 6/Ke)^2*
    ((M 3/s)*(M 3/s+M 4/s+K 1/s)/((K 1/s)*(M 4/s)))*
    ((M 5/s)*(M 5/s+M 6/s+K 2/s)/((K 2/s)*(M 6/s))))=_
  have hh1 : M 3/s+M 4/s+K 1/s=M 1/s := by rw [← h1]; ring
  have hh2 : M 5/s+M 6/s+K 2/s=M 2/s := by rw [← h2]; ring
  rw [hh1,hh2]
  field_simp [(hM 1).ne',(hM 2).ne',(hM 3).ne',(hM 4).ne',(hM 5).ne',(hM 6).ne',
    (hK 0).ne',(hK 1).ne',(hK 2).ne']
  <;> ring

/-- The two high interpolation normalization factors are precisely the
two physical pivot-pair factors already used in the full tree product. -/
theorem tileNormFactor_pairs (T : ScheduleTree) (v : List Bool) (B Λ η Ke : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false) (hKe : 0<Ke)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) :
    1/tileNormFactor T v Ke=actualPairFactor T v Λ Ke [false]*actualPairFactor T v Λ Ke [true] := by
  have hK := clockPivot_positive T v B Λ η hB hΛ hη hgood
  have hcons := clockMass_conservation T v B Λ η hB hΛ hη hgood
  have h1 : clockMass T v 3+clockMass T v 4+clockPivot T v 1=clockMass T v 1 := hcons 1
  have h2 : clockMass T v 5+clockMass T v 6+clockPivot T v 2=clockMass T v 2 := hcons 2
  have hp := parameters_pair_normalization (clockMass T v) (clockPivot T v) (clockMass T v 3) Ke
    (clockMass_positive T v) hK (clockMass_positive T v 3) hKe h1 h2
  have htL : followingTarget [false]=some [] := by
    simpa only [exteriorLine,List.nil_append,List.replicate_zero,List.append_nil] using followingTarget_exteriorLine [] 0
  have htR : followingTarget [true]=none := by decide +kernel
  rw [actualPairFactor_rational T v [false] Λ Ke hv (hK 1),
    actualPairFactor_rational T v [true] Λ Ke hv (hK 2),htL,htR]
  simp only [relativePivot,List.append_nil,List.append_assoc,List.singleton_append]
  change 1/tileNormFactor T v Ke=
    (T.virtualPivot (v++[false])*T.virtualPivot (v++[])^2/
      (T.intervalMass (v++[false,false])*T.intervalMass (v++[false,true])*T.intervalMass (v++[false])))*
    (T.virtualPivot (v++[true])*Ke^2/
      (T.intervalMass (v++[true,false])*T.intervalMass (v++[true,true])*T.intervalMass (v++[true]))) at hp
  simpa only [List.append_nil] using hp

theorem tileNormFactor_positive (T : ScheduleTree) (v : List Bool) (B Λ η Ke : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hKe : 0<Ke)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) : 0<tileNormFactor T v Ke := by
  have hp := actualParameters_positive T v (clockMass T v 3) B Λ η (clockMass_positive T v 3) hB hΛ hη hgood
  let θ := actualParameters T v (clockMass T v 3)
  have hs := clockMass_positive T v 3
  have ht1 : 0<θ 1 := div_pos (clockMass_positive T v 3) hs
  have hu1 : 0<θ 2 := div_pos (clockMass_positive T v 4) hs
  have hk1 : 0<θ 3 := div_pos (clockPivot_positive T v B Λ η hB hΛ hη hgood 1) hs
  have ht2 : 0<θ 4 := div_pos (clockMass_positive T v 5) hs
  have hu2 : 0<θ 5 := div_pos (clockMass_positive T v 6) hs
  have hk2 : 0<θ 6 := div_pos (clockPivot_positive T v B Λ η hB hΛ hη hgood 2) hs
  have hdet1 : 0<determinant1 θ := div_pos (mul_pos ht1 (add_pos (add_pos ht1 hu1) hk1)) (mul_pos hk1 hu1)
  have hdet2 : 0<determinant2 θ := div_pos (mul_pos ht2 (add_pos (add_pos ht2 hu2) hk2)) (mul_pos hk2 hu2)
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hp.1)
    (sq_pos_of_pos (div_pos (clockMass_positive T v 6) hKe))) hdet1) hdet2

theorem tile_log_score (T : ScheduleTree) (v : List Bool) (B Λ η Ke X2 Y2 cstar : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false) (hKe : 0<Ke)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η)
    (hX : 0<X2) (hY : 0<Y2)
    (hscore : tileScore T v Λ cstar ≤ Real.log (Y2*tileNormFactor T v Ke/X2)) :
    Real.log (actualPairFactor T v Λ Ke [false]*actualPairFactor T v Λ Ke [true])+tileScore T v Λ cstar ≤
      Real.log (Y2/X2) := by
  have hF := tileNormFactor_positive T v B Λ η Ke hB hΛ hη hKe hgood
  rw [← tileNormFactor_pairs T v B Λ η Ke hB hΛ hη hv hKe hgood,
    Real.log_div one_ne_zero hF.ne',Real.log_one,zero_sub]
  rw [Real.log_div (mul_ne_zero hY.ne' hF.ne') hX.ne',Real.log_mul hY.ne' hF.ne'] at hscore
  rw [Real.log_div hY.ne' hX.ne']
  linarith only [hscore]

end
end SilverAudit.Tiles
