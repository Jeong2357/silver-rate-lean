-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankTreeStates

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

theorem ScheduleTree.sum_vertices (left right : ScheduleTree) (q : ℝ) (f : List Bool → ℝ) :
    (∑ p ∈ (ScheduleTree.node left q right).vertexPaths,f p)=
      f []+(∑ p ∈ left.vertexPaths,f (false::p))+(∑ p ∈ right.vertexPaths,f (true::p)) := by
  classical
  have hnil : [] ∉ (left.vertexPaths.image (fun p => false::p))∪(right.vertexPaths.image (fun p => true::p)) := by simp
  rw [vertexPaths,Finset.sum_insert hnil,Finset.sum_union (cons_false_true_images_disjoint _ _),
    Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
    Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2)]
  ring

theorem ScheduleTree.descend_nil (T : ScheduleTree) : T.descend []=T := by cases T <;> rfl

theorem ScheduleTree.paddedMass_left (left right : ScheduleTree) (q B Λ : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).paddedMass (false::p) B Λ=left.paddedMass p B 0 := by
  simp only [paddedMass,descend,terminalPathPadding_cons_false,terminalPathPadding_zero]

theorem ScheduleTree.paddedMass_right (left right : ScheduleTree) (q B Λ : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).paddedMass (true::p) B Λ=right.paddedMass p B Λ := by
  simp only [paddedMass,descend,terminalPathPadding_cons_true]

theorem ScheduleTree.splitGain_left (left right : ScheduleTree) (q B Λ : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).splitGain (false::p) B Λ=left.splitGain p B 0 := by
  simp only [splitGain,List.cons_append,paddedMass_left,vertexValue]

theorem ScheduleTree.splitGain_right (left right : ScheduleTree) (q B Λ : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).splitGain (true::p) B Λ=right.splitGain p B Λ := by
  simp only [splitGain,List.cons_append,paddedMass_right,vertexValue]

def ScheduleTree.splitDrop (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  (T.paddedMass p B Λ)^Silver.nu-(T.paddedMass (p++[false]) B Λ)^Silver.nu-
    (T.paddedMass (p++[true]) B Λ)^Silver.nu

theorem ScheduleTree.splitDrop_left (left right : ScheduleTree) (q B Λ : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).splitDrop (false::p) B Λ=left.splitDrop p B 0 := by
  simp only [splitDrop,List.cons_append,paddedMass_left]

theorem ScheduleTree.splitDrop_right (left right : ScheduleTree) (q B Λ : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).splitDrop (true::p) B Λ=right.splitDrop p B Λ := by
  simp only [splitDrop,List.cons_append,paddedMass_right]

theorem split_gain_logs (a b t z : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hz : 0 < z) :
    Silver.gain a b t z=Real.log t+Real.log z-Real.log a-Real.log b := by
  unfold Silver.gain
  rw [Real.log_div (mul_pos ht hz).ne' (mul_pos ha hb).ne',Real.log_mul ht.ne' hz.ne',Real.log_mul ha.ne' hb.ne']
  ring

theorem ScheduleTree.paddedMass_positive (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    0 < T.paddedMass p B Λ := by
  unfold paddedMass
  have hm := SignedIntervals.prefixMax_nonneg (T.descend p).schedule
  have hp := terminalPathPadding_nonneg p Λ hΛ
  linarith

end
end SilverAudit.Bands
