-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CapacityCoercive

namespace SilverAudit.Capacity
open Set
noncomputable section
set_option maxHeartbeats 1400000

/-- The actual supremum over all nonnegative schedules is attained. Finiteness,
continuity, and a uniform boundary estimate have already been proved. -/
theorem capacity_attained (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ h : Fin n → ℝ, (∀ i, 0 ≤ h i) ∧ capacity n Λ=cutValue n h Λ := by
  have hφ := ArcCost.phi_positive Λ hΛ
  obtain ⟨B,hB,houtside⟩ := cutValue_coercive n Λ hΛ (ArcCost.phi Λ/2) (by linarith)
  let K : Set (Fin n → ℝ) := Icc (fun _ => 0) (fun _ => B)
  have hcompact : IsCompact K := isCompact_Icc
  have hzero : (fun _ : Fin n => (0 : ℝ)) ∈ K := ⟨fun _ => le_rfl,fun _ => hB.le⟩
  obtain ⟨p,hp,hmax⟩ := hcompact.exists_isMaxOn ⟨(fun _ => 0),hzero⟩ (cutValue_real_continuous n Λ).continuousOn
  have hpnonneg : ∀ i, 0 ≤ p i := hp.1
  have hmaxPhi : ArcCost.phi Λ ≤ (cutValue n p Λ).toReal := by
    have h := hmax hzero
    change (cutValue n (fun _ => 0) Λ).toReal ≤ (cutValue n p Λ).toReal at h
    rw [cutValue_zero n Λ hΛ,ENNReal.toReal_ofReal hφ.le] at h
    exact h
  have hglobal (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) : cutValue n h Λ ≤ cutValue n p Λ := by
    apply (ENNReal.toReal_le_toReal (cutValue_ne_top n h Λ) (cutValue_ne_top n p Λ)).mp
    by_cases hK : h ∈ K
    · exact hmax hK
    · have hlarge : ∃ i, B ≤ h i := by
        by_contra hn
        push_neg at hn
        apply hK
        exact ⟨hh,fun i => (hn i).le⟩
      have hcut := houtside h hh hlarge
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcut
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ ArcCost.phi Λ/2)] at hreal
      linarith
  refine ⟨p,hpnonneg,le_antisymm ?_ ?_⟩
  · apply iSup_le
    intro h
    exact hglobal h.val h.property
  · exact le_iSup (fun h : {h : Fin n → ℝ // ∀ i, 0 ≤ h i} => cutValue n h.val Λ) ⟨p,hpnonneg⟩

end
end SilverAudit.Capacity
