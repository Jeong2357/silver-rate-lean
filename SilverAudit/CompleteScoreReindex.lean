-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WeightedAncestorApproximation

namespace SilverAudit.Transport
open Bands Tiles
open scoped Classical
noncomputable section
set_option maxHeartbeats 11000000

/-- Exact finite Fubini identity for the paper's full alpha_j score and
all three terminal absolute-gain levels, on the literal protected set. -/
theorem complete_score_reindex (T : ScheduleTree) (A V : Finset (List Bool))
    (B Λ η u W c0 a ε rem Cw cstar : ℝ) (H : List Bool → ℝ)
    (hWeights : WeightsConclusion T A V B Λ η u W c0 a ε rem Cw H) :
    let d := tileDepth u
    let R := V.filter (fun v => 0<H v)
    let I := selectedDescendants R (d+2)
    (∑ v ∈ R,T.effectiveWeight B v*H v*completeScore T v d Λ cstar)=
      ∑ b ∈ I,
        ((∑ j ∈ Finset.range (d+3),depthCoefficient d j*T.effectiveWeight B (ancestorPath b j)*H (ancestorPath b j))*T.effectiveGain b Λ+
          cstar*(∑ j ∈ Finset.range 3,T.effectiveWeight B (ancestorPath b (d+j))*H (ancestorPath b (d+j)))*|T.effectiveGain b Λ|) := by
  dsimp only
  let d := tileDepth u
  let R := V.filter (fun v => 0<H v)
  let I := selectedDescendants R (d+2)
  let w := T.effectiveWeight B
  let f := fun v => T.effectiveGain v Λ
  obtain ⟨hIV,hAnc⟩ := weights_descendant_geometry T A V B Λ η u W c0 a ε rem Cw H hWeights
  have hCover : ∀ j : ℕ,j ≤ d+2 → ∀ v ∈ R,∀ q ∈ levelWords j,v++q ∈ I := by
    intro j hj v hv q hq
    exact selectedDescendants_mem R (d+2) v hv q ((mem_levelWords q j).mp hq |>.le.trans hj)
  have hLength : ∀ j : ℕ,j ≤ d+2 → ∀ b ∈ I,j ≤ b.length := fun j hj b hb => (hAnc b hb j hj).1
  have hSupport : ∀ j : ℕ,j ≤ d+2 → ∀ b ∈ I,0<H (ancestorPath b j) → ancestorPath b j ∈ R := by
    intro j hj b hb hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hAnc b hb j hj).2).1,hp⟩
  have hH : ∀ j : ℕ,j ≤ d+2 → ∀ b ∈ I,0 ≤ H (ancestorPath b j) := by
    intro j hj b hb
    exact (hWeights.bounds _ (Finset.mem_filter.mp (hAnc b hb j hj).2).1).1
  have hGain := weighted_levels_reindex R I (Finset.range (d+3)) id (depthCoefficient d) w H f
    (fun j hj => hCover j (by have hh := Finset.mem_range.mp hj; omega))
    (fun j hj => hLength j (by have hh := Finset.mem_range.mp hj; omega))
    (fun j hj => hSupport j (by have hh := Finset.mem_range.mp hj; omega))
    (fun j hj => hH j (by have hh := Finset.mem_range.mp hj; omega))
  dsimp only [id] at hGain
  have hTail0 := weighted_levels_reindex R I (Finset.range 3) (fun j => d+j) (fun _ => 1) w H (fun v => |f v|)
    (fun j hj => hCover (d+j) (by have hh := Finset.mem_range.mp hj; omega))
    (fun j hj => hLength (d+j) (by have hh := Finset.mem_range.mp hj; omega))
    (fun j hj => hSupport (d+j) (by have hh := Finset.mem_range.mp hj; omega))
    (fun j hj => hH (d+j) (by have hh := Finset.mem_range.mp hj; omega))
  have hTail : (∑ v ∈ R,w v*H v*(∑ j ∈ Finset.range 3,∑ q ∈ levelWords (d+j),|f (v++q)|))=
      ∑ b ∈ I,(∑ j ∈ Finset.range 3,w (ancestorPath b (d+j))*H (ancestorPath b (d+j)))*|f b| := by
    simpa only [one_mul] using hTail0
  have hSplit : (∑ v ∈ R,w v*H v*completeScore T v d Λ cstar)=
      (∑ v ∈ R,w v*H v*(∑ j ∈ Finset.range (d+3),depthCoefficient d j*(∑ q ∈ levelWords j,f (v++q))))+
        cstar*(∑ v ∈ R,w v*H v*(∑ j ∈ Finset.range 3,∑ q ∈ levelWords (d+j),|f (v++q)|)) := by
    calc
      _ = ∑ v ∈ R,((w v*H v*(∑ j ∈ Finset.range (d+3),depthCoefficient d j*(∑ q ∈ levelWords j,f (v++q))))+
          cstar*(w v*H v*(∑ j ∈ Finset.range 3,∑ q ∈ levelWords (d+j),|f (v++q)|))) := by
        apply Finset.sum_congr rfl
        intro v hv
        unfold completeScore
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]
  change (∑ v ∈ R,w v*H v*completeScore T v d Λ cstar)=_
  rw [hSplit,hGain,hTail]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  ring

end
end SilverAudit.Transport
