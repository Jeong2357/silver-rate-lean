-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ChronologicalCutBlocks

namespace SilverAudit.Tiles
open Bands Glue SignedIntervals
noncomputable section
set_option maxHeartbeats 5600000

def CutBlock.approxFactor (T : ScheduleTree) (ε : ℝ) (I : CutBlock) : ℝ :=
  ((T.vertexValue I.pivot-2)/(ArcCost.phi (prefixMax (T.descend I.gap).schedule)+ε))^2

theorem approximate_cut_blocks (T : ScheduleTree) (Is : List CutBlock)
    (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot) (ε : ℝ) (hε : 0<ε) :
    ∃ arcs : Fin Is.length → ArcBlock,
      blockPrefix arcs (Fin.last Is.length)=Is.flatMap (CutBlock.steps T) ∧
      (Is.map (CutBlock.approxFactor T ε)).prod ≤ (∏ i : Fin Is.length,((arcs i).b-1)/(arcs i).D)^2 := by
  classical
  have hbig (i : Fin Is.length) : 2<T.vertexValue Is[i.val].pivot := helig _ (List.getElem_mem i.isLt)
  choose arcs ha using fun i : Fin Is.length => approximate_block
    (T.descend Is[i.val].gap).schedule (T.vertexValue Is[i.val].pivot) ε (by linarith [hbig i]) hε
  refine ⟨arcs,?_,?_⟩
  · rw [Shallow.blockPrefix_full]
    have hlist : List.ofFn (fun i : Fin Is.length => List.ofFn (arcs i).data.steps)=Is.map (CutBlock.steps T) := by
      have heq : (fun i : Fin Is.length => List.ofFn (arcs i).data.steps)=
          (fun i : Fin Is.length => CutBlock.steps T Is[i.val]) := funext (fun i => (ha i).2.1)
      rw [heq]
      simpa only [List.map_ofFn,Function.comp_def] using
        congrArg (List.map (CutBlock.steps T)) (List.ofFn_getElem (xs := Is))
    rw [hlist]
    rfl
  · have hlist : List.ofFn (fun i : Fin Is.length => CutBlock.approxFactor T ε Is[i.val])=
        Is.map (CutBlock.approxFactor T ε) := by
      simpa only [List.map_ofFn,Function.comp_def] using
        congrArg (List.map (CutBlock.approxFactor T ε)) (List.ofFn_getElem (xs := Is))
    rw [← hlist,List.prod_ofFn]
    have hpoint (i : Fin Is.length) : CutBlock.approxFactor T ε Is[i.val] ≤ (((arcs i).b-1)/(arcs i).D)^2 := by
      have hphi : 0<ArcCost.phi (prefixMax (T.descend Is[i.val].gap).schedule) :=
        ArcCost.phi_positive _ (prefixMax_nonneg _)
      have hn : 0 ≤ T.vertexValue Is[i.val].pivot-2 := by linarith [hbig i]
      have hratio : (T.vertexValue Is[i.val].pivot-2)/(ArcCost.phi (prefixMax (T.descend Is[i.val].gap).schedule)+ε) ≤
          ((arcs i).b-1)/(arcs i).D := by
        rw [(ha i).1]
        calc
          _ ≤ (T.vertexValue Is[i.val].pivot-2)/(arcs i).D :=
            div_le_div_of_nonneg_left hn (arcs i).denominator_positive (ha i).2.2.2.le
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (arcs i).denominator_positive.le
      have hnonneg : 0 ≤ (T.vertexValue Is[i.val].pivot-2)/
          (ArcCost.phi (prefixMax (T.descend Is[i.val].gap).schedule)+ε) := div_nonneg hn (by linarith)
      exact sq_le_sq₀ hnonneg (hnonneg.trans hratio) |>.mpr hratio
    have hp := Finset.prod_le_prod (s := Finset.univ) (fun i hi => sq_nonneg _) (fun i hi => hpoint i)
    simpa only [← Finset.prod_pow] using hp

end
end SilverAudit.Tiles
