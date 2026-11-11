-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutPlanLowerBound

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6000000

def CutBlock.cost (T : ScheduleTree) (I : CutBlock) : ℝ :=
  ArcCost.phi (prefixMax (T.descend I.gap).schedule)/(T.vertexValue I.pivot-2)

def blockCutCost (T : ScheduleTree) (Is : List CutBlock) (tail : List ℝ) (Λ : ℝ) : ℝ :=
  ArcCost.phi (Λ+prefixMax tail)*(Is.map (CutBlock.cost T)).prod

theorem cut_block_product_positive (T : ScheduleTree) (Is : List CutBlock)
    (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot) : 0<(Is.map (CutBlock.cost T)).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hx
  exact div_pos (ArcCost.phi_positive _ (prefixMax_nonneg _)) (by linarith [helig I hI])

theorem blockCutCost_positive (T : ScheduleTree) (Is : List CutBlock) (tail : List ℝ) (Λ : ℝ)
    (hΛ : 0 ≤ Λ) (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot) : 0<blockCutCost T Is tail Λ :=
  mul_pos (ArcCost.phi_positive _ (add_nonneg hΛ (prefixMax_nonneg tail)))
    (cut_block_product_positive T Is helig)

theorem cut_block_product_cancel (T : ScheduleTree) (Is : List CutBlock)
    (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot) :
    (Is.map (CutBlock.cost T)).prod^2*(Is.map (CutBlock.approxFactor T 0)).prod=1 := by
  induction Is with
  | nil => norm_num
  | cons I Is ih =>
    have hI : 2<T.vertexValue I.pivot := helig I (List.mem_cons_self)
    have htail : ∀ J ∈ Is,2<T.vertexValue J.pivot := fun J hJ => helig J (List.mem_cons_of_mem _ hJ)
    have hsingle : (CutBlock.cost T I)^2*CutBlock.approxFactor T 0 I=1 := by
      have hp := (ArcCost.phi_positive _ (prefixMax_nonneg (T.descend I.gap).schedule)).ne'
      have hh : T.vertexValue I.pivot-2 ≠ 0 := by linarith
      dsimp only [CutBlock.cost,CutBlock.approxFactor]
      rw [add_zero]
      field_simp <;> ring
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = ((CutBlock.cost T I)^2*CutBlock.approxFactor T 0 I)*
          ((Is.map (CutBlock.cost T)).prod^2*(Is.map (CutBlock.approxFactor T 0)).prod) := by ring
      _ = 1 := by rw [hsingle,ih htail]; norm_num

theorem block_cut_huber_comparison (T : ScheduleTree) (Is : List CutBlock) (tail : List ℝ) (Λ : ℝ)
    (hΛ : 1 ≤ Λ) (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot) :
    (Λ-1)/(blockCutCost T Is tail Λ)^2 ≤
      (1/(1+2*prefixMax tail))*(Is.map (CutBlock.approxFactor T 0)).prod := by
  have hp := cut_block_product_positive T Is helig
  have hunit := cut_block_product_cancel T Is helig
  have hfactor : (Is.map (CutBlock.approxFactor T 0)).prod=1/(Is.map (CutBlock.cost T)).prod^2 := by
    apply (eq_div_iff (pow_ne_zero _ hp.ne')).mpr
    nlinarith only [hunit]
  have hphi := ArcCost.phi_positive (Λ+prefixMax tail) (by linarith [prefixMax_nonneg tail])
  have hid : (Λ-1)/(blockCutCost T Is tail Λ)^2=
      ((Λ-1)/ArcCost.phi (Λ+prefixMax tail)^2)*(Is.map (CutBlock.approxFactor T 0)).prod := by
    rw [hfactor]
    unfold blockCutCost
    field_simp <;> ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (Glue.mixed_tail_comparison Λ _ hΛ (prefixMax_nonneg tail))
    (by rw [hfactor]; positivity)

theorem PlannedPair.blocks_above {T : ScheduleTree} {u Λ C cstar : ℝ}
    (P : PlannedPair T u Λ C cstar) : ∀ I ∈ P.blocks,2<T.vertexValue I.pivot := by
  intro I hI
  rcases List.mem_cons.mp hI with rfl | hI
  · exact P.first_above
  rcases List.mem_cons.mp hI with rfl | hI
  · exact P.second_above
  · exact P.ordinary_above I hI

theorem planned_blocks_above {T : ScheduleTree} {u Λ C cstar : ℝ}
    (front : List CutBlock) (pairs : List (PlannedPair T u Λ C cstar))
    (hfront : ∀ I ∈ front,2<T.vertexValue I.pivot) :
    ∀ I ∈ front++pairs.flatMap PlannedPair.blocks,2<T.vertexValue I.pivot := by
  intro I hI
  rcases List.mem_append.mp hI with hI | hI
  · exact hfront I hI
  · obtain ⟨P,hP,hI⟩ := List.mem_flatMap.mp hI
    exact P.blocks_above I hI

/-- The exact source cut-cost bound with the exponential sum of all
selected-pair scores, obtained from one actual smooth GD construction. -/
theorem planned_chain_exponential_lower (T : ScheduleTree) (u Λ C cstar : ℝ)
    (front : List CutBlock) (pairs : List (PlannedPair T u Λ C cstar))
    (hfront : ∀ I ∈ front,2<T.vertexValue I.pivot) (tail : List ℝ) (hΛ : 1 ≤ Λ) :
    ENNReal.ofReal (((Λ-1)/(blockCutCost T (front++pairs.flatMap PlannedPair.blocks) tail Λ)^2)*
      Real.exp (pairs.map PlannedPair.score).sum) ≤
      Problem.worstCase ((front++pairs.flatMap PlannedPair.blocks).flatMap (CutBlock.steps T)++tail) := by
  have hbase := block_cut_huber_comparison T _ tail Λ hΛ (planned_blocks_above front pairs hfront)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le)).trans
    (planned_chain_lower_bound T u Λ C cstar front pairs hfront tail)

end
end SilverAudit.Tiles
