-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RefinementMinimumFloor

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 2400000

def arcMismatch (m B Λ : ℝ) : ℝ :=
  max (Real.log ((m+B+Λ)/ArcCost.phi (m+Λ))) 0

theorem arcMismatch_nonneg (m B Λ : ℝ) : 0 ≤ arcMismatch m B Λ := le_max_right _ _

theorem arcMismatch_bound (m B Λ δ : ℝ) (hm : 0 ≤ m) (hB : 0 < B) (hΛ : 0 ≤ Λ)
    (hδ : 0 ≤ δ) (hphi : ArcCost.phi (m+Λ) ≤ (1+δ)*(m+B+Λ)) :
    arcMismatch m B Λ ≤ Real.log (m+B+Λ)-Real.log (ArcCost.phi (m+Λ))+δ := by
  have hz : 0 < m+B+Λ := by linarith
  have hp := ArcCost.phi_positive (m+Λ) (add_nonneg hm hΛ)
  have hratio : ArcCost.phi (m+Λ)/(m+B+Λ) ≤ 1+δ := (div_le_iff₀ hz).mpr (by nlinarith [hphi])
  have hlog := Real.log_le_log (div_pos hp hz) hratio
  rw [Real.log_div hp.ne' hz.ne'] at hlog
  have hδlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+δ)
  unfold arcMismatch
  rw [Real.log_div hz.ne' hp.ne']
  apply max_le
  · linarith
  · linarith

theorem log_product_ratio (k : ℕ) (a d : Fin k → ℝ) (t : ℝ)
    (ha : ∀ i,0 < a i) (hd : ∀ i,0 < d i) (ht : 0 < t) :
    Real.log (t*(∏ i : Fin k,a i)/(∏ i : Fin k,d i))=
      Real.log t+∑ i : Fin k,(Real.log (a i)-Real.log (d i)) := by
  have hap : 0 < ∏ i : Fin k,a i := Finset.prod_pos (fun i hi => ha i)
  have hdp : 0 < ∏ i : Fin k,d i := Finset.prod_pos (fun i hi => hd i)
  rw [Real.log_div (mul_pos ht hap).ne' hdp.ne',Real.log_mul ht.ne' hap.ne',
    Real.log_prod (fun i hi => (ha i).ne'),Real.log_prod (fun i hi => (hd i).ne'),Finset.sum_sub_distrib]
  ring

/-- The positive arc mismatches fit inside the actual difference between the
padded logarithmic cut and its phi cost, up to the uniform per-gap pad error. -/
theorem padded_phi_mismatch_bound (k : ℕ) (m b : Fin k → ℝ) (s B Λ δ : ℝ)
    (hm : ∀ i,0 ≤ m i) (hs : 0 ≤ s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ)
    (hb : ∀ i,B < b i) (hδ : 0 ≤ δ)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B)) :
    (∑ i : Fin k,arcMismatch (m i) B 0)+arcMismatch s B Λ ≤
      Real.log ((s+B+Λ)*(∏ i : Fin k,(m i+B))/(∏ i : Fin k,(b i-B)))-
        Real.log (Glue.mixedQ k m b Λ s)+δ*((k : ℝ)+1) := by
  have hBp : 0 < B := by linarith
  have hterm : ∀ i : Fin k,arcMismatch (m i) B 0 ≤
      (Real.log (m i+B)-Real.log (b i-B))-
        (Real.log (ArcCost.phi (m i))-Real.log (b i-2))+δ := by
    intro i
    have hh := arcMismatch_bound (m i) B 0 δ (hm i) hBp le_rfl hδ (by simpa using hphi (m i) (hm i))
    simp only [add_zero] at hh
    have hd : 0 < b i-B := sub_pos.mpr (hb i)
    have hd2 : b i-B ≤ b i-2 := by linarith
    have hlog := Real.log_le_log hd hd2
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hterm i)
  have htail := arcMismatch_bound s B Λ δ hs hBp hΛ hδ (by
    have hh := hphi (s+Λ) (add_nonneg hs hΛ)
    convert hh using 1 <;> ring)
  have hlogpad := log_product_ratio k (fun i => m i+B) (fun i => b i-B) (s+B+Λ)
    (fun i => by linarith [hm i]) (fun i => sub_pos.mpr (hb i)) (by linarith)
  have hlogphi : Real.log (Glue.mixedQ k m b Λ s)=
      Real.log (ArcCost.phi (s+Λ))+
        ∑ i : Fin k,(Real.log (ArcCost.phi (m i))-Real.log (b i-2)) := by
    unfold Glue.mixedQ
    rw [Finset.prod_div_distrib]
    rw [← mul_div_assoc,add_comm Λ s]
    exact log_product_ratio k _ _ _ (fun i => ArcCost.phi_positive _ (hm i))
      (fun i => by linarith [hb i]) (ArcCost.phi_positive _ (add_nonneg hs hΛ))
  rw [hlogpad,hlogphi]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  simp only [Finset.sum_sub_distrib]
  linarith

end
end SilverAudit.Bands
