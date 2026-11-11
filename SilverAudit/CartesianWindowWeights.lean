-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRankWeights

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2800000

/-- The original logarithmic window-weight bound transferred to arbitrary
actual distinct Cartesian vertices through their proved original ranks. -/
theorem cartesian_window_weights (T : ScheduleTree) (hT : T.Cartesian) (n r : ℕ)
    (v : Fin n → List Bool) (hv : ∀ i,v i ∈ T.vertexPaths) (hinj : Function.Injective v)
    (B L H W : ℝ) (hB : 0 ≤ B) (hLH : L ≤ H) (hW : 0 ≤ W)
    (hstart : ∀ i,r ≤ T.vertexRank (v i)) (hstep : ∀ i,B < T.vertexValue (v i))
    (hwindow : ∀ i,Real.log (T.vertexValue (v i)-B) ∈ Icc L H)
    (henv : ∀ i : Fin T.schedule.length,r ≤ i.val →
      ((i.val : ℝ)+1)*(rankedValue T.schedule.length (fun j => T.schedule[j.val]) i)^Silver.nu ≤ W) :
    (∑ i : Fin n,T.effectiveWeight B (v i)) ≤ Real.exp Silver.nu*W*(H-L+1) := by
  let ranks : Fin n → Fin T.schedule.length := fun i => ⟨T.vertexRank (v i),T.vertexRank_lt (v i) (hv i)⟩
  let S := Finset.univ.image ranks
  have hsum := (cartesian_rank_weight_sum T hT n v hv hinj B hstep).2
  change (∑ i ∈ S,rankPaddedWeight T.schedule.length (fun j => T.schedule[j.val]) i.val B)=
    ∑ i : Fin n,T.effectiveWeight B (v i) at hsum
  have hs : ∀ i ∈ S,r ≤ i.val := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact hstart j
  have hpositive : ∀ i ∈ S,B < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [T.vertexRank_value hT (v j) (hv j)]
    exact hstep j
  have hlogs : ∀ i ∈ S,Real.log (rankedValue T.schedule.length (fun j => T.schedule[j.val]) i-B) ∈ Icc L H := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [T.vertexRank_value hT (v j) (hv j)]
    exact hwindow j
  have hb := actual_rank_window_weights T.schedule.length r (fun j => T.schedule[j.val]) B L H W S
    hB hLH hW hs hpositive hlogs henv
  rw [hsum] at hb
  exact hb

end
end SilverAudit.Bands
