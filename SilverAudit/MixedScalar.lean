-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MixedPhi

namespace SilverAudit.Glue
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

def mixedQ (k : ℕ) (m : Fin k → ℝ) (b : Fin k → ℝ) (Λ s : ℝ) : ℝ :=
  ArcCost.phi (Λ+s)*∏ i : Fin k, ArcCost.phi (m i)/(b i-2)

theorem phi_positive (s : ℝ) (hs : 0 ≤ s) : 0 < ArcCost.phi s := by
  have h := ArcCost.phi_lower s hs
  linarith

theorem mixedQ_positive (k : ℕ) (m b : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hb : ∀ i, 2 < b i) (Λ s : ℝ) (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) : 0 < mixedQ k m b Λ s := by
  apply mul_pos (phi_positive _ (by linarith))
  exact Finset.prod_pos (fun i _ => div_pos (phi_positive _ (hm i)) (by linarith [hb i]))

theorem mixed_tail_comparison (Λ s : ℝ) (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) :
    (Λ-1)/(ArcCost.phi (Λ+s))^2 ≤ 1/(1+2*s) := by
  have hp := ArcCost.phi_lower (Λ+s) (by linarith)
  have hpos := phi_positive (Λ+s) (by linarith)
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (by linarith)).mpr
  have hΛpos : 0 ≤ Λ := by linarith
  nlinarith [mul_nonneg hΛpos (sub_nonneg.mpr hΛ),sq_nonneg s]

theorem mixed_scalar_comparison (k : ℕ) (m b : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hb : ∀ i, 2 < b i) (Λ s : ℝ) (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) :
    (Λ-1)/(mixedQ k m b Λ s)^2 ≤
      (1/(1+2*s))*(∏ i : Fin k, (b i-1)/ArcCost.phi (m i))^2 := by
  let P := ∏ i : Fin k, ArcCost.phi (m i)/(b i-2)
  let R := ∏ i : Fin k, (b i-2)/ArcCost.phi (m i)
  let T := ∏ i : Fin k, (b i-1)/ArcCost.phi (m i)
  have hP : 0 < P := Finset.prod_pos (fun i _ => div_pos (phi_positive _ (hm i)) (by linarith [hb i]))
  have hR : 0 ≤ R := Finset.prod_nonneg (fun i _ => div_nonneg (by linarith [hb i]) (phi_positive _ (hm i)).le)
  have hRT : R ≤ T := by
    apply Finset.prod_le_prod
    · intro i hi
      exact div_nonneg (by linarith [hb i]) (phi_positive _ (hm i)).le
    · intro i hi
      exact div_le_div_of_nonneg_right (by linarith : b i-2 ≤ b i-1) (phi_positive _ (hm i)).le
  have hunit : P*R=1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    have hp := (phi_positive _ (hm i)).ne'
    have hb0 : b i-2 ≠ 0 := by linarith [hb i]
    field_simp
  have hRinv : R=1/P := (eq_div_iff hP.ne').mpr (by simpa only [mul_comm] using hunit)
  have hφ := phi_positive (Λ+s) (by linarith)
  have he : (Λ-1)/(mixedQ k m b Λ s)^2=((Λ-1)/(ArcCost.phi (Λ+s))^2)*R^2 := by
    change (Λ-1)/(ArcCost.phi (Λ+s)*P)^2=_
    rw [hRinv]
    field_simp <;> ring
  rw [he]
  have htail := mixed_tail_comparison Λ s hΛ hs
  have hsquare : R^2 ≤ T^2 := by nlinarith
  exact mul_le_mul htail hsquare (sq_nonneg R) (by positivity)

theorem mixedQ_mono (k : ℕ) (m M b : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i, m i ≤ M i) (hb : ∀ i, 2 < b i)
    (Λ s S : ℝ) (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) (hS : s ≤ S) :
    mixedQ k m b Λ s ≤ mixedQ k M b Λ S := by
  have hφ (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : ArcCost.phi a ≤ ArcCost.phi b :=
    ArcCost.phi_strictMono.monotoneOn ha (ha.trans hab) hab
  apply mul_le_mul
  · exact hφ _ _ (by linarith) (by linarith)
  · apply Finset.prod_le_prod
    · intro i hi
      exact div_nonneg (phi_positive _ (hm i)).le (by linarith [hb i])
    · intro i hi
      exact div_le_div_of_nonneg_right (hφ _ _ (hm i) (hM i)) (by linarith [hb i])
  · exact Finset.prod_nonneg (fun i _ => div_nonneg (phi_positive _ (hm i)).le (by linarith [hb i]))
  · exact (phi_positive (Λ+S) (by linarith)).le

theorem mixed_reciprocal_mono (k : ℕ) (m M b : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i, m i ≤ M i) (hb : ∀ i, 2 < b i)
    (Λ s S : ℝ) (hΛ : 1 ≤ Λ) (hs : 0 ≤ s) (hS : s ≤ S) :
    (Λ-1)/(mixedQ k M b Λ S)^2 ≤ (Λ-1)/(mixedQ k m b Λ s)^2 := by
  have hp := mixedQ_positive k m b hm hb Λ s hΛ hs
  have hq := mixedQ_mono k m M b hm hM hb Λ s S hΛ hs hS
  apply div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hp)
  nlinarith

end
end SilverAudit.Glue
