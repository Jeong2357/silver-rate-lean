-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DebtPerturbation

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 3600000

theorem good_gain_decomposition (a b t z : ℝ) (ha : 0<a) (hb : 0<b) (ht : 0<t) (hz : 0<z) :
    gain a b t z=Real.log ((z/t)/rho^2)-Real.log (a/(rho*t))-Real.log (b/(rho*t)) := by
  rw [gain,Real.log_div (mul_pos ht hz).ne' (mul_pos ha hb).ne',Real.log_mul ht.ne' hz.ne',Real.log_mul ha.ne' hb.ne',
    Real.log_div (div_pos hz ht).ne' (sq_pos_of_pos rho_positive).ne',Real.log_div hz.ne' ht.ne',Real.log_pow,
    Real.log_div ha.ne' (mul_pos rho_positive ht).ne',Real.log_div hb.ne' (mul_pos rho_positive ht).ne',
    Real.log_mul rho_positive.ne' ht.ne']
  ring

theorem good_gain_small : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧
    ∀ η : ℝ,0 ≤ η → η ≤ δ → ∀ P : GoodPivot η,|gain P.a P.b P.t P.z| ≤ C*η := by
  let C := 2+(2/rho^2)*goodMassConstant
  let δ := min (1/2) (rho^2/(2*goodMassConstant))
  have hρ : 0<rho^2 := sq_pos_of_pos rho_positive
  have hK := goodMassConstant_positive
  have hC : 0<C := by dsimp [C]; positivity
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hρ (by linarith [goodMassConstant_positive]))
  refine ⟨C,δ,hC,hδ,min_le_left _ _,fun η hη hηδ P => ?_⟩
  have hη1 : η ≤ 1 := by linarith [hηδ.trans (min_le_left _ _)]
  obtain ⟨hA,hB⟩ := log_distance_components P.a P.b P.t η hη P.log_bound
  have hZ := (good_parent_mass P.a P.b P.t P.z P.ell η P.a_positive P.b_positive P.scale_positive hη hη1
    P.log_bound ⟨P.deficit_nonnegative,P.deficit_small⟩ P.parent_identity).2.2
  have hKη : goodMassConstant*η ≤ rho^2/2 := by
    have ht := (le_div_iff₀ (by linarith [goodMassConstant_positive] : 0<2*goodMassConstant)).mp
      (hηδ.trans (min_le_right _ _))
    nlinarith
  have hzlo : rho^2/2 ≤ P.z/P.t := by linarith [(abs_le.mp hZ).1]
  have hlogZ := Calculus.log_ratio_bound (P.z/P.t) (rho^2) hρ hzlo
  have hlogZ' : |Real.log ((P.z/P.t)/rho^2)| ≤ (2/rho^2)*goodMassConstant*η :=
    hlogZ.trans (by
      have hm := mul_le_mul_of_nonneg_left hZ (show 0 ≤ (2:ℝ)/rho^2 from div_nonneg (by norm_num) hρ.le)
      nlinarith only [hm])
  rw [good_gain_decomposition P.a P.b P.t P.z P.a_positive P.b_positive P.scale_positive P.parent_positive]
  have h1 := abs_add_le (Real.log ((P.z/P.t)/rho^2)-Real.log (P.a/(rho*P.t))) (-Real.log (P.b/(rho*P.t)))
  have h2 := abs_add_le (Real.log ((P.z/P.t)/rho^2)) (-Real.log (P.a/(rho*P.t)))
  simp only [abs_neg,← sub_eq_add_neg] at h1 h2
  dsimp only [C]
  nlinarith only [h1,h2,hA,hB,hlogZ']

theorem gain_debt_identity (a b t z d : ℝ) (ha : 0<a) (hb : 0<b) (ht : 0<t) (hz : 0<z) (hdt : d<t) :
    gain a b (t-d) z=gain a b t z+Real.log (1-d/t) := by
  have hratio : 0<1-d/t := by have hh := (div_lt_one ht).mpr hdt; linarith
  have hid : (t-d)*z/(a*b)=(t*z/(a*b))*(1-d/t) := by field_simp <;> ring
  unfold gain
  rw [hid,Real.log_mul (div_pos (mul_pos ht hz) (mul_pos ha hb)).ne' hratio.ne']

end
end SilverAudit.Bands
