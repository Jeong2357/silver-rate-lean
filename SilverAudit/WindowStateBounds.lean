-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankIntervalSum

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2200000

/-- Pointwise bounds at every intermediate ranked cut in a consecutive
window, simultaneously for signed and positive masses. -/
theorem window_state_bounds : ∃ C : ℝ,0 < C ∧ ∀ (n r a m : ℕ) (h : Fin n → ℝ) (B Λ W δ : ℝ),
    r<a → a+m<n → 2 ≤ B → 0 < W → Λ^Silver.nu ≤ W →
    (∀ i : Fin n,r ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) →
    (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m → 2*B ≤ rankedValue n h i ∧ rankedValue n h i ≤ Λ) →
    0 ≤ δ → (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) →
    Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)) →
    ∀ j : ℕ,1 ≤ j → j ≤ m+1 →
      rankPaddedPotential n h (a+j) B Λ ≤ C*W ∧
      -δ*((a+j : ℕ)+1 : ℕ) ≤ rankPaddedLog n h (a+j) B Λ-Real.log Λ ∧
      rankPaddedPotential n (fun i => max (h i) 0) (a+j) B Λ ≤ C*W ∧
      -δ*((a+j : ℕ)+1 : ℕ) ≤ rankPaddedLog n (fun i => max (h i) 0) (a+j) B Λ-Real.log Λ := by
  obtain ⟨C,hC,hpoint⟩ := threshold_pointwise_bounds
  refine ⟨C,hC,fun n r a m h B Λ W δ hra ham hB hW hterminal henv hband hδ hphi herror j hj hjm => ?_⟩
  have hK0 : 0 < a+j := by omega
  have hKn : a+j ≤ n := by omega
  have hlast : a+j-1<n := by omega
  have hia : a ≤ a+j-1 := by omega
  have him : a+j-1 ≤ a+m := by omega
  have hθbounds := hband ⟨a+j-1,hlast⟩ hia him
  let θ := rankedValue n h ⟨a+j-1,hlast⟩
  have hθ : 2 < θ := by dsimp [θ]; linarith [hθbounds.1]
  have hBp : B ≤ θ/2 := by dsimp [θ]; linarith [hθbounds.1]
  have hΛ : θ ≤ Λ := hθbounds.2
  have hT := thresholdPrefix_after_rank n (a+j) h hK0 hKn
  have hb := hpoint n r (a+j) h θ B Λ W δ hθ hB hBp hΛ hW hterminal hT (by omega)
    henv hδ hphi herror
  refine ⟨hb.2.2.1,?_,hb.2.2.2.2.1,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using hb.2.2.2.1.1
  · simpa only [Nat.cast_add,Nat.cast_one] using hb.2.2.2.2.2.1

end
end SilverAudit.Bands
