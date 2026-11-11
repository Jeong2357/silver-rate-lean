-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CapacityFinite

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1400000

/-- Every fixed-horizon minimum tends uniformly to zero outside large bounded
boxes. This replaces the subsequence argument in the paper by an explicit
induction over the schedule length. -/
theorem cutValue_coercive (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∀ ε : ℝ, 0 < ε → ∃ B > 0, ∀ h : Fin n → ℝ, (∀ i, 0 ≤ h i) →
      (∃ i, B ≤ h i) → cutValue n h Λ ≤ ENNReal.ofReal ε := by
  induction n with
  | zero =>
    intro ε hε
    exact ⟨1,by norm_num,fun h hh hi => by obtain ⟨i,hi⟩ := hi; exact Fin.elim0 i⟩
  | succ n ih =>
    intro ε hε
    let M := coarseBound n Λ
    have hM : 0 < M := coarseBound_positive n Λ hΛ
    have hφ : 0 < ArcCost.phi 0 := ArcCost.phi_positive 0 le_rfl
    let H := 3+ArcCost.phi 0*M/ε
    have hH : 3 < H := by
      have hp : 0 < ArcCost.phi 0*M/ε := div_pos (mul_pos hφ hM) hε
      dsimp [H]
      linarith
    have hH0 : 0 < H := by linarith
    have hε' : 0 < ε/(1+H) := div_pos hε (by linarith)
    obtain ⟨B₀,hB₀,hTail⟩ := ih (ε/(1+H)) hε'
    let B := max H B₀
    refine ⟨B,lt_of_lt_of_le hH0 (le_max_left _ _),fun h hh hi => ?_⟩
    let q := h 0
    let tail := fun i : Fin n => h i.succ
    have hq0 : 0 ≤ q := hh 0
    have htail : ∀ i, 0 ≤ tail i := fun i => hh i.succ
    have hcons : Fin.cons q tail=h := by ext i; induction i using Fin.cases <;> rfl
    by_cases hqH : H ≤ q
    · have hq2 : 2 < q := by linarith
      have hd : 0 < q-2 := sub_pos.mpr hq2
      have hcut := cutValue_select_head_le n tail q Λ hq2
      rw [hcons] at hcut
      have htailBound : cutValue n tail Λ ≤ ENNReal.ofReal M := cutValue_coarse_bound n tail Λ htail hΛ
      have hreal : ArcCost.phi 0/(q-2)*M ≤ ε := by
        rw [show ArcCost.phi 0/(q-2)*M=ArcCost.phi 0*M/(q-2) by ring]
        apply (div_le_iff₀ hd).mpr
        have he : ε*(ArcCost.phi 0*M/ε)=ArcCost.phi 0*M := by field_simp
        have h := mul_le_mul_of_nonneg_left hqH hε.le
        dsimp [H] at h
        nlinarith
      have hproduct := mul_le_mul' (le_refl (ENNReal.ofReal (ArcCost.phi 0)/ENNReal.ofReal (q-2))) htailBound
      have hresult := hcut.trans hproduct
      rw [← ENNReal.ofReal_div_of_pos hd,← ENNReal.ofReal_mul (div_nonneg hφ.le hd.le)] at hresult
      exact hresult.trans (ENNReal.ofReal_le_ofReal hreal)
    · have hqSmall : q < H := lt_of_not_ge hqH
      have hiTail : ∃ i : Fin n, B₀ ≤ tail i := by
        obtain ⟨i,hi⟩ := hi
        induction i using Fin.cases with
        | zero =>
          have hB : H ≤ B := le_max_left _ _
          change B ≤ q at hi
          exact False.elim (by linarith)
        | succ i => exact ⟨i,(le_max_right _ _).trans hi⟩
      have htailBound := hTail tail htail hiTail
      have hcut := cutValue_prepend_le n tail q Λ htail hq0 hΛ
      rw [hcons] at hcut
      have hprod := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith : 1+q ≤ 1+H)) htailBound
      have hresult := hcut.trans hprod
      rw [← ENNReal.ofReal_mul (show 0 ≤ 1+H by linarith)] at hresult
      have he : (1+H)*(ε/(1+H))=ε := by field_simp
      rw [he] at hresult
      exact hresult

end
end SilverAudit.Capacity
