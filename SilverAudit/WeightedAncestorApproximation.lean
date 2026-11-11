-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AncestorWalks

namespace SilverAudit.Transport
open Bands Tiles
open scoped Classical
noncomputable section
set_option maxHeartbeats 11000000

/-- The exact ancestor weight times mask differs from its binary main term
by O(epsilon+d*eta), with constants fixed before epsilon is chosen. -/
theorem weighted_ancestor_approximation : ∃ E δ : ℝ,0<E ∧ 0<δ ∧
    ∀ (T : ScheduleTree) (A V : Finset (List Bool)) (B Λ η u W c0 a ε rem Cw : ℝ) (H : List Bool → ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ ε → 0 ≤ rem → 0 ≤ Cw →
    E*((tileDepth u:ℝ)+2)*η ≤ 1 →
    WeightsConclusion T A V B Λ η u W c0 a ε rem Cw H →
    let I := selectedDescendants (V.filter (fun v => 0<H v)) (tileDepth u+2)
    ∀ b ∈ I,∀ j : ℕ,j ≤ tileDepth u+2 →
      |T.effectiveWeight B (ancestorPath b j)*H (ancestorPath b j)-
        (2:ℝ)^j*T.effectiveWeight B b*H b| ≤
          (2*Cw+E+1)*(2:ℝ)^j*T.effectiveWeight B b*
            ((ε+((tileDepth u:ℝ)+2)*η)*H b+rem) := by
  obtain ⟨E,δ,hE,hδ,hprecise⟩ := good_path_weight_precision
  refine ⟨E,δ,hE,hδ,?_⟩
  intro T A V B Λ η u W c0 a ε rem Cw H hB hΛ hη hηδ hε hrem hCw hsmall hWeights
  dsimp only
  let d := tileDepth u
  let I := selectedDescendants (V.filter (fun v => 0<H v)) (d+2)
  obtain ⟨hIV,hAnc⟩ := weights_descendant_geometry T A V B Λ η u W c0 a ε rem Cw H hWeights
  intro b hb j hj
  have hbGood := hIV hb
  have hbV := (Finset.mem_filter.mp hbGood).1
  have hjlen := (hAnc b hb j hj).1
  have hParentGood (k : ℕ) (hk : k ≤ j) : T.IsGood (ancestorPath b k) B Λ η :=
    (Finset.mem_filter.mp (hAnc b hb k (hk.trans hj)).2).2.1
  have hParentV (k : ℕ) (hk : k ≤ j) : ancestorPath b k ∈ V :=
    (Finset.mem_filter.mp (hAnc b hb k (hk.trans hj)).2).1
  have hpath := ancestor_good_path T b j B Λ η hjlen hParentGood
  have hlen := ancestor_suffix_length b j hjlen
  have hsmallJ : E*j*η ≤ 1 := by
    have hj' : (j:ℝ) ≤ (d:ℝ)+2 := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_left hj' (mul_nonneg hE.le hη)
    nlinarith only [hh,hsmall]
  have hweight := hprecise T (ancestorPath b j) (b.drop (b.length-j)) B Λ η hB hΛ hη hηδ hpath
    (by rwa [hlen])
  rw [hlen,ancestorPath_decompose] at hweight
  have hw : 0 ≤ T.effectiveWeight B b := T.effectiveWeight_nonneg B b
  have hp : 0 ≤ (2:ℝ)^j := pow_nonneg (by norm_num) _
  have hUpper : T.effectiveWeight B (ancestorPath b j) ≤ 2*(2:ℝ)^j*T.effectiveWeight B b := by
    have hh := (abs_le.mp hweight).2
    have hscale := mul_le_mul_of_nonneg_right hsmallJ (mul_nonneg hp hw)
    nlinarith only [hh,hscale]
  have hWeight : |T.effectiveWeight B (ancestorPath b j)-(2:ℝ)^j*T.effectiveWeight B b| ≤
      E*(((d:ℝ)+2)*η)*(2:ℝ)^j*T.effectiveWeight B b := by
    have hj' : (j:ℝ) ≤ (d:ℝ)+2 := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (mul_nonneg hE.le hη)) (mul_nonneg hp hw)
    nlinarith only [hweight,hh]
  obtain ⟨p,hplen,hpGood⟩ := ancestor_walk V (fun v => T.IsGood v B Λ η) b hbV j hjlen hParentV hParentGood
  have hMask := hWeights.variation ⟨ancestorPath b j,hParentV j le_rfl⟩ ⟨b,hbV⟩ p (by rw [hplen]; exact hj) hpGood
  exact weighted_mask_product_error _ _ _ _ _ ε (((d:ℝ)+2)*η) rem Cw E
    (T.effectiveWeight_nonneg B _) hw hp (hWeights.bounds b hbV).1 hε (by positivity) hrem hCw hE.le
    hUpper hWeight hMask

end
end SilverAudit.Transport
