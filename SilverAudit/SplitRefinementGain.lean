-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SingleGapRefinement

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3000000

/-- The existing arc-mismatch term absorbs the parent phi/padding discrepancy.
This bound applies to every actual split, including terminal intervals. -/
theorem split_refinement_gain_bound (L R : List ℝ) (q B Λ δ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hq : B < q) (hδ : 0 ≤ δ)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B)) :
    max (Silver.gain (prefixMax L+B) (prefixMax R+B+Λ) (q-B) (prefixMax (L++q::R)+B+Λ)) 0 ≤
      gapRefinementDefect (L++q::R) Λ+arcMismatch (prefixMax (L++q::R)) B Λ+2*δ := by
  let m := prefixMax (L++q::R)
  let a := prefixMax L+B
  let b := prefixMax R+B+Λ
  let t := q-B
  let z := m+B+Λ
  have hBp : 0 < B := by linarith
  have ht : 0 < t := sub_pos.mpr hq
  have hq2 : 0 < q-2 := by linarith
  have ha : 0 < a := by dsimp [a]; linarith [prefixMax_nonneg L]
  have hb : 0 < b := by dsimp [b]; linarith [prefixMax_nonneg R]
  have hz : 0 < z := by dsimp [z]; linarith [prefixMax_nonneg (L++q::R)]
  have hφL := ArcCost.phi_positive _ (prefixMax_nonneg L)
  have hφR := ArcCost.phi_positive (prefixMax R+Λ) (add_nonneg (prefixMax_nonneg R) hΛ)
  have hφP := ArcCost.phi_positive (m+Λ) (add_nonneg (prefixMax_nonneg _) hΛ)
  have hm := signedGapMinimum_positive (L++q::R) Λ hΛ
  have hsingle := signedGapMinimum_le_single L R q Λ (by linarith)
  have hlogMin := Real.log_le_log hm hsingle
  rw [Real.log_mul (div_pos hφL hq2).ne' hφR.ne',Real.log_div hφL.ne' hq2.ne'] at hlogMin
  have hmisL := arcMismatch_bound (prefixMax L) B 0 δ (prefixMax_nonneg L) hBp le_rfl hδ
    (by simpa only [add_zero] using hphi (prefixMax L) (prefixMax_nonneg L))
  simp only [add_zero] at hmisL
  have hlowL := arcMismatch_nonneg (prefixMax L) B 0
  have hlogL : Real.log (ArcCost.phi (prefixMax L)) ≤ Real.log a+δ := by linarith
  have hmisR := arcMismatch_bound (prefixMax R) B Λ δ (prefixMax_nonneg R) hBp hΛ hδ (by
    have hh := hphi (prefixMax R+Λ) (add_nonneg (prefixMax_nonneg R) hΛ)
    convert hh using 1 <;> ring)
  have hlowR := arcMismatch_nonneg (prefixMax R) B Λ
  have hlogR : Real.log (ArcCost.phi (prefixMax R+Λ)) ≤ Real.log b+δ := by linarith
  have hmisP : Real.log z-Real.log (ArcCost.phi (m+Λ)) ≤ arcMismatch m B Λ := by
    have hh := le_max_left (Real.log (z/ArcCost.phi (m+Λ))) 0
    rw [Real.log_div hz.ne' hφP.ne'] at hh
    unfold arcMismatch
    rw [Real.log_div hz.ne' hφP.ne']
    exact hh
  have hlogPivot : Real.log t ≤ Real.log (q-2) := Real.log_le_log ht (by dsimp [t]; linarith)
  have hD : gapRefinementDefect (L++q::R) Λ=
      Real.log (ArcCost.phi (m+Λ))-Real.log (signedGapMinimum (L++q::R) Λ) := by
    unfold gapRefinementDefect
    rw [Real.log_div hφP.ne' hm.ne']
  have hgain : Silver.gain a b t z=Real.log t+Real.log z-Real.log a-Real.log b := by
    unfold Silver.gain
    rw [Real.log_div (mul_pos ht hz).ne' (mul_pos ha hb).ne',Real.log_mul ht.ne' hz.ne',Real.log_mul ha.ne' hb.ne']
    ring
  have hbound : Silver.gain a b t z ≤ gapRefinementDefect (L++q::R) Λ+arcMismatch m B Λ+2*δ := by
    rw [hgain,hD]
    linarith
  have hnonneg : 0 ≤ gapRefinementDefect (L++q::R) Λ+arcMismatch m B Λ+2*δ :=
    add_nonneg (add_nonneg (gapRefinementDefect_nonneg _ Λ hΛ) (arcMismatch_nonneg _ _ _)) (by linarith)
  exact max_le hbound hnonneg

end
end SilverAudit.Bands
