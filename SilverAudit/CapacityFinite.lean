-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutPrepend

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1200000

def coarseMultiplier : ℝ := max 5 (ArcCost.phi 0)
def coarseBound (n : ℕ) (Λ : ℝ) : ℝ := coarseMultiplier^n*ArcCost.phi Λ

theorem coarseMultiplier_positive : 0 < coarseMultiplier := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
theorem coarseBound_positive (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) : 0 < coarseBound n Λ :=
  mul_pos (pow_pos coarseMultiplier_positive _) (ArcCost.phi_positive Λ hΛ)

theorem coarseBound_succ (n : ℕ) (Λ : ℝ) : coarseBound (n+1) Λ=coarseMultiplier*coarseBound n Λ := by
  unfold coarseBound
  rw [pow_succ]
  ring

/-- Uniform finiteness of the checkpoint capacity is proved before choosing
any maximizing schedule. The bound here is deliberately coarse. -/
theorem cutValue_coarse_bound (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) :
    cutValue n h Λ ≤ ENNReal.ofReal (coarseBound n Λ) := by
  induction n with
  | zero =>
    rw [cutValue_zero_length,ArcCost.nonnegativePhi_eq Λ hΛ]
    simp [coarseBound]
  | succ n ih =>
    let q := h 0
    let tail := fun i : Fin n => h i.succ
    have hq : 0 ≤ q := hh 0
    have htail : ∀ i, 0 ≤ tail i := fun i => hh i.succ
    have hcons : Fin.cons q tail=h := by ext i; induction i using Fin.cases <;> rfl
    have hbound := ih tail htail
    have hstep : cutValue (n+1) h Λ ≤ ENNReal.ofReal coarseMultiplier*cutValue n tail Λ := by
      by_cases hq4 : q ≤ 4
      · have h0 := cutValue_prepend_le n tail q Λ htail hq hΛ
        rw [hcons] at h0
        have hcoef : 1+q ≤ coarseMultiplier := by have h : (5 : ℝ) ≤ coarseMultiplier := le_max_left _ _; linarith
        exact h0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
      · have hq4' : 4 < q := lt_of_not_ge hq4
        have h0 := cutValue_select_head_le n tail q Λ (by linarith)
        rw [hcons] at h0
        have hratio : ArcCost.phi 0/(q-2) ≤ coarseMultiplier := by
          have hφ := (ArcCost.phi_positive 0 le_rfl).le
          have hφle : ArcCost.phi 0/(q-2) ≤ ArcCost.phi 0 :=
            div_le_self hφ (by linarith)
          exact hφle.trans (le_max_right _ _)
        have hcoef : ENNReal.ofReal (ArcCost.phi 0)/ENNReal.ofReal (q-2) ≤ ENNReal.ofReal coarseMultiplier := by
          rw [← ENNReal.ofReal_div_of_pos (by linarith : 0 < q-2)]
          exact ENNReal.ofReal_le_ofReal hratio
        exact h0.trans (mul_le_mul' hcoef le_rfl)
    have hfinal := hstep.trans (mul_le_mul' le_rfl hbound)
    rw [← ENNReal.ofReal_mul coarseMultiplier_positive.le,← coarseBound_succ] at hfinal
    exact hfinal

theorem capacity_coarse_bound (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) : capacity n Λ ≤ ENNReal.ofReal (coarseBound n Λ) := by
  apply iSup_le
  intro h
  exact cutValue_coarse_bound n h.val Λ h.property hΛ

theorem capacity_finite (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) : capacity n Λ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (capacity_coarse_bound n Λ hΛ)

end
end SilverAudit.Capacity
