-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcTraceCaps

namespace SilverAudit.Arc
noncomputable section

theorem budget_from_radius (m u r C q : ℝ) (hm : 0 ≤ m) (hu : 0 < u) (hC : 0 ≤ C)
    (hr : r ≤ 1+C/u) : r*m+q*(1+m)/u ≤ (1+(C+q)/u)*(1+m) := by
  have hmul := mul_le_mul_of_nonneg_right hr hm
  have he : (1+(C+q)/u)*(1+m)-((1+C/u)*m+q*(1+m)/u)=1+C/u := by ring
  have hn : 0 ≤ 1+C/u := by positivity
  linarith

theorem reciprocal_height_mono (ε W : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : 0 ≤ W) :
    W/ε ≤ W/ε^2 := by
  calc
    W/ε=W*ε/ε^2 := by field_simp <;> ring
    _ ≤ W/ε^2 := div_le_div_of_nonneg_right (mul_le_of_le_one_right hW hε1) (sq_nonneg ε)

theorem small_domain_budget (A E a u m : ℝ) (hA : 0 ≤ A) (hu : 0 < u)
    (hsmall : u*E ≤ a) (hscale : a*A ≤ 1+m) : A*E ≤ (1+m)/u := by
  apply (le_div_iff₀ hu).mpr
  have hh := mul_le_mul_of_nonneg_right hsmall hA
  nlinarith

theorem checkpoint_budget (A B a u m b ε : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 < u)
    (hb : 0 ≤ b) (hbA : b ≤ B*A) (heps : ε ≤ 1/u^2)
    (hlarge : B ≤ a*u) (hscale : a*A ≤ 1+m) : b*ε ≤ (1+m)/u := by
  calc
    b*ε ≤ b*(1/u^2) := mul_le_mul_of_nonneg_left heps hb
    _ ≤ B*A/u^2 := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hbA (by positivity : 0 ≤ 1/u^2)
    _ ≤ (a*u)*A/u^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlarge hA) (sq_nonneg u)
    _ = a*A/u := by field_simp <;> ring
    _ ≤ (1+m)/u := div_le_div_of_nonneg_right hscale hu.le

theorem special_checkpoint_allowed (X W E A L b ε : ℝ) (hX : 0 ≤ X) (hA : 0 ≤ A) (hε : 0 < ε)
    (hcap : X+W/ε^2 ≤ A*E) (hsmall : E ≤ L/2) (hlarge : 2 ≤ L*A) (hb : L*A ≤ b) :
    W ≤ (b-1)*ε^2 := by
  have hh := mul_le_mul_of_nonneg_left hsmall hA
  have hquot : W/ε^2 ≤ b-1 := by nlinarith
  exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hquot

theorem special_denominator_admissible (X₀ W₀ W b ε : ℝ) (hε : 0 < ε) (hW : W₀ ≤ W)
    (hsmall : W ≤ (b-1)*ε^2) : X₀+W₀/ε ≤ X₀+(b-1)*ε := by
  have hh : W₀/ε ≤ (b-1)*ε := by
    apply (div_le_iff₀ hε).mpr
    have he : ((b-1)*ε)*ε=(b-1)*ε^2 := by ring
    rw [he]
    exact hW.trans hsmall
  linarith

theorem special_ratio (X₀ b ε : ℝ) (hX : 0 ≤ X₀) (hb : 1 < b) (hε : 0 < ε) :
    0 < X₀+(b-1)*ε ∧ (b-1)*ε/(X₀+(b-1)*ε) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < X₀+(b-1)*ε := add_pos_of_nonneg_of_pos hX (mul_pos (sub_pos.mpr hb) hε)
  exact ⟨hpos,⟨(div_pos (mul_pos (sub_pos.mpr hb) hε) hpos).le,(div_le_one hpos).mpr (by linarith)⟩⟩

end
end SilverAudit.Arc
