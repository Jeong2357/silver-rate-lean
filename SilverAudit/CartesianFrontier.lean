-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianBadExcess

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- The actual intervals present at a threshold pruning, including terminal
leaves with no positive root. -/
def ScheduleTree.frontierPaths : ScheduleTree → ℝ → Finset (List Bool)
  | .leaf _,_ => {[]}
  | .node left q right,θ => if θ<q then
      (left.frontierPaths θ).image (fun p => false::p) ∪ (right.frontierPaths θ).image (fun p => true::p)
    else {[]}

theorem ScheduleTree.frontier_root_mem (T : ScheduleTree) (θ : ℝ) (hroot : T.vertexValue [] ≤ θ) :
    [] ∈ T.frontierPaths θ := by
  cases T with
  | leaf xs => simp [frontierPaths]
  | node left q right => simp only [vertexValue] at hroot; simp [frontierPaths,not_lt.mpr hroot]

theorem ScheduleTree.frontier_value_le (T : ScheduleTree) (hT : T.Cartesian) (θ : ℝ) (hθ : 0 ≤ θ)
    (p : List Bool) (hp : p ∈ T.frontierPaths θ) : T.vertexValue p ≤ θ := by
  induction T generalizing p with
  | leaf xs => exact hθ
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [frontierPaths,if_pos hq] at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
        exact ihL hT.1 r hr
      · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
        exact ihR hT.2.1 r hr
    · rw [frontierPaths,if_neg hq] at hp
      have hp0 : p=[] := Finset.mem_singleton.mp hp
      rw [hp0]
      exact le_of_not_gt hq

theorem cons_false_true_images_disjoint (L R : Finset (List Bool)) :
    Disjoint (L.image (fun p => false::p)) (R.image (fun p => true::p)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨l,hl,heq⟩ := Finset.mem_image.mp hp
  obtain ⟨r,hr,heq'⟩ := Finset.mem_image.mp hq
  have hc := heq.trans heq'.symm
  simp at hc

/-- Frontier paths and chronological cut gaps have the same exact count. -/
theorem ScheduleTree.frontier_card (T : ScheduleTree) (θ : ℝ) :
    (T.frontierPaths θ).card=(T.thresholdGaps θ).length := by
  induction T with
  | leaf xs => simp [frontierPaths,thresholdGaps]
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [frontierPaths,if_pos hq,thresholdGaps,if_pos hq,
        Finset.card_union_of_disjoint (cons_false_true_images_disjoint _ _),
        Finset.card_image_of_injective _ (fun p q heq => (List.cons.inj heq).2),
        Finset.card_image_of_injective _ (fun p q heq => (List.cons.inj heq).2),ihL,ihR,List.length_append]
    · simp only [frontierPaths,thresholdGaps,hq,if_false,Finset.card_singleton,List.length_singleton]

/-- The exact root-weight envelope at an actual threshold cut. -/
theorem ScheduleTree.frontier_weight_bound (T : ScheduleTree) (hT : T.Cartesian) (B θ : ℝ)
    (hθ : 0 ≤ θ) :
    (∑ p ∈ T.frontierPaths θ,T.effectiveWeight B p) ≤
      ((T.thresholdGaps θ).length : ℝ)*(max (θ-B) 0)^Silver.nu := by
  have hh := Finset.sum_le_sum (s := T.frontierPaths θ) (fun p hp =>
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max
      (sub_le_sub_right (T.frontier_value_le hT θ hθ p hp) B) le_rfl) Silver.nu_positive.le)
  simpa only [ScheduleTree.effectiveWeight,Finset.sum_const,nsmul_eq_mul,ScheduleTree.frontier_card] using hh

end
end SilverAudit.Bands
