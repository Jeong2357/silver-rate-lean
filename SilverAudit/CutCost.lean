-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CheckpointFactor
import SilverAudit.PhiClamp
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Finset.Lattice.Fold

namespace SilverAudit.Capacity
open Set
noncomputable section
set_option maxHeartbeats 1000000

/-- The original chronological checkpoint cost, evaluated by accumulating the
current gap. Selecting an ineligible step has cost infinity. The terminal
padding is added exactly once, at the final gap. -/
def cutCost : (n : ℕ) → (Fin n → ℝ) → (Fin n → Bool) → ℝ → ℝ → ENNReal
  | 0,_,_,acc,Λ => ENNReal.ofReal (ArcCost.nonnegativePhi (acc+Λ))
  | n+1,h,mask,acc,Λ => if mask 0 then
      (ENNReal.ofReal (ArcCost.nonnegativePhi acc)/ENNReal.ofReal (max (h 0-2) 0))*
        cutCost n (fun i => h i.succ) (fun i => mask i.succ) 0 Λ
    else cutCost n (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0) Λ

/-- A finite infimum over all 2^n cuts. Empty selection is always available. -/
def cutValue (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) : ENNReal :=
  Finset.univ.inf' Finset.univ_nonempty (fun mask : Fin n → Bool => cutCost n h mask 0 Λ)

def capacity (n : ℕ) (Λ : ℝ) : ENNReal :=
  ⨆ h : {h : Fin n → ℝ // ∀ i, 0 ≤ h i}, cutValue n h.val Λ

theorem cutCost_positive (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc Λ : ℝ) :
    0 < cutCost n h mask acc Λ := by
  induction n generalizing acc with
  | zero => exact ENNReal.ofReal_pos.mpr (ArcCost.nonnegativePhi_positive _)
  | succ n ih =>
    rw [cutCost]
    split_ifs
    · have hleft : 0 < ENNReal.ofReal (ArcCost.nonnegativePhi acc)/ENNReal.ofReal (max (h 0-2) 0) :=
        ENNReal.div_pos (ENNReal.ofReal_pos.mpr (ArcCost.nonnegativePhi_positive acc)).ne' ENNReal.ofReal_ne_top
      exact ENNReal.mul_pos_iff.mpr ⟨hleft,ih (fun i => h i.succ) (fun i => mask i.succ) 0⟩
    · exact ih (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0)

theorem cutCost_empty (n : ℕ) (h : Fin n → ℝ) (acc Λ : ℝ) :
    cutCost n h (fun _ => false) acc Λ=ENNReal.ofReal (ArcCost.nonnegativePhi (acc+(List.ofFn h).sum+Λ)) := by
  induction n generalizing acc with
  | zero => simp [cutCost]
  | succ n ih =>
    rw [cutCost,if_neg Bool.false_ne_true,ih]
    rw [List.ofFn_succ,List.sum_cons]
    congr 2
    ring

theorem cutValue_le_cut (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (mask : Fin n → Bool) :
    cutValue n h Λ ≤ cutCost n h mask 0 Λ := Finset.inf'_le _ (Finset.mem_univ mask)

theorem cutValue_le_empty (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) :
    cutValue n h Λ ≤ ENNReal.ofReal (ArcCost.nonnegativePhi ((List.ofFn h).sum+Λ)) := by
  have hbound := cutValue_le_cut n h Λ (fun _ => false)
  rw [cutCost_empty,zero_add] at hbound
  exact hbound

theorem cutValue_ne_top (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) : cutValue n h Λ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cutValue_le_empty n h Λ)

theorem cutValue_positive (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) :
    0 < cutValue n h Λ := by
  apply (Finset.lt_inf'_iff _).mpr
  intro mask hm
  exact cutCost_positive n h mask 0 Λ

theorem cutValue_zero_length (h : Fin 0 → ℝ) (Λ : ℝ) : cutValue 0 h Λ=ENNReal.ofReal (ArcCost.nonnegativePhi Λ) := by
  unfold cutValue
  simp [cutCost]

end
end SilverAudit.Capacity
