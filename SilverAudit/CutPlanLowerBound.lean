-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutPairPlan

namespace SilverAudit.Tiles
open Bands Glue SignedIntervals Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem planned_chain_approx_lower (T : ScheduleTree) (u Λ C cstar : ℝ)
    (front : List CutBlock) (pairs : List (PlannedPair T u Λ C cstar))
    (hfront : ∀ I ∈ front,2<T.vertexValue I.pivot) (tail : List ℝ) (ε : ℝ) (hε : 0<ε) :
    ENNReal.ofReal ((1/(1+2*prefixMax tail))*
      ((front++pairs.flatMap PlannedPair.blocks).map (CutBlock.approxFactor T ε)).prod*
      Real.exp (pairs.map PlannedPair.score).sum) ≤
      Problem.worstCase ((front++pairs.flatMap PlannedPair.blocks).flatMap (CutBlock.steps T)++tail) := by
  obtain ⟨arcs,hsteps,hfactor⟩ := approximate_cut_blocks T front hfront ε hε
  obtain ⟨actual,hactual,hprod,hscore⟩ := approximate_planned_pairs pairs ε hε
  have hr := pair_chain_lower_bound actual arcs tail
  rw [hsteps,hactual,hscore] at hr
  have hnonneg (Is : List CutBlock) : 0 ≤ (Is.map (CutBlock.approxFactor T ε)).prod :=
    List.prod_nonneg (fun x hx => by
      obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hx
      exact CutBlock.approxFactor_nonneg T ε I)
  have hcombine : ((front++pairs.flatMap PlannedPair.blocks).map (CutBlock.approxFactor T ε)).prod ≤
      (actual.map SourcePair.factor).prod*(∏ i : Fin front.length,((arcs i).b-1)/(arcs i).D)^2 := by
    rw [List.map_append,List.prod_append]
    have hh := mul_le_mul hfactor hprod (hnonneg _) (sq_nonneg _)
    nlinarith only [hh]
  have hbase : 0 ≤ 1/(1+2*prefixMax tail) := by
    exact div_nonneg (by norm_num) (by linarith [prefixMax_nonneg tail])
  have hscalar := mul_le_mul_of_nonneg_left hcombine (mul_nonneg hbase (Real.exp_pos (pairs.map PlannedPair.score).sum).le)
  have hfinal : (1/(1+2*prefixMax tail))*
      ((front++pairs.flatMap PlannedPair.blocks).map (CutBlock.approxFactor T ε)).prod*
      Real.exp (pairs.map PlannedPair.score).sum ≤
      (1/(1+2*prefixMax tail))*(actual.map SourcePair.factor).prod*
        Real.exp (pairs.map PlannedPair.score).sum*(∏ i : Fin front.length,((arcs i).b-1)/(arcs i).D)^2 := by
    nlinarith only [hscalar]
  apply (ENNReal.ofReal_le_ofReal hfinal).trans
  simpa only [List.flatMap_append,List.append_assoc] using hr

theorem cut_factor_continuousAt_zero (T : ScheduleTree) (Is : List CutBlock) :
    ContinuousAt (fun ε : ℝ => (Is.map (CutBlock.approxFactor T ε)).prod) 0 := by
  induction Is with
  | nil => simpa only [List.map_nil,List.prod_nil] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) 0)
  | cons I Is ih =>
    have hI : ContinuousAt (fun ε : ℝ => CutBlock.approxFactor T ε I) 0 := by
      unfold CutBlock.approxFactor
      apply ContinuousAt.pow
      apply ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id)
      simpa only [Pi.add_apply,id_eq,add_zero] using (ArcCost.phi_positive _ (prefixMax_nonneg (T.descend I.gap).schedule)).ne'
    change ContinuousAt (fun ε : ℝ => CutBlock.approxFactor T ε I*
      (Is.map (CutBlock.approxFactor T ε)).prod) 0
    convert hI.mul ih using 1
    ext ε
    rfl

/-- The exact cut construction after taking the finitely many ordinary
arc denominators to phi. Every finite approximation is an actual single
smooth GD example, and the limit is taken only in the scalar lower bound. -/
theorem planned_chain_lower_bound (T : ScheduleTree) (u Λ C cstar : ℝ)
    (front : List CutBlock) (pairs : List (PlannedPair T u Λ C cstar))
    (hfront : ∀ I ∈ front,2<T.vertexValue I.pivot) (tail : List ℝ) :
    ENNReal.ofReal ((1/(1+2*prefixMax tail))*
      ((front++pairs.flatMap PlannedPair.blocks).map (CutBlock.approxFactor T 0)).prod*
      Real.exp (pairs.map PlannedPair.score).sum) ≤
      Problem.worstCase ((front++pairs.flatMap PlannedPair.blocks).flatMap (CutBlock.steps T)++tail) := by
  let f : ℝ → ℝ := fun ε => (1/(1+2*prefixMax tail))*
    ((front++pairs.flatMap PlannedPair.blocks).map (CutBlock.approxFactor T ε)).prod*
    Real.exp (pairs.map PlannedPair.score).sum
  have hf : ContinuousAt f 0 :=
    (continuousAt_const.mul (cut_factor_continuousAt_zero T _)).mul continuousAt_const
  have hlim : Tendsto (fun ε => ENNReal.ofReal (f ε)) (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (f 0))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp hf).tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),ε ∈ Ioi 0 := self_mem_nhdsWithin
  exact le_of_tendsto hlim (hmem.mono (fun ε hε => planned_chain_approx_lower T u Λ C cstar front pairs hfront tail ε hε))

end
end SilverAudit.Tiles
