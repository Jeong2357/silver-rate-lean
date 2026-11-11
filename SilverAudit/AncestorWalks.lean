-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DepthScoreCompensation

namespace SilverAudit.Transport
open Bands Tiles SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000

/-- Every protected ancestor is connected to its actual descendant by a
literal path with exactly the claimed number of good parent-child edges. -/
theorem ancestor_walk (V : Finset (List Bool)) (Good : List Bool → Prop) (b : List Bool)
    (hb : b ∈ V) (j : ℕ) (hj : j ≤ b.length)
    (hAnc : ∀ i : ℕ,i ≤ j → ancestorPath b i ∈ V)
    (hGood : ∀ i : ℕ,i ≤ j → Good (ancestorPath b i)) :
    ∃ p : (bandForestGraph V).Walk ⟨ancestorPath b j,hAnc j le_rfl⟩ ⟨b,hb⟩,
      p.length=j ∧ ∀ d ∈ p.darts,Good d.fst.val ∧ Good d.snd.val := by
  induction j with
  | zero =>
    change ∃ p : (bandForestGraph V).Walk ⟨b,hb⟩ ⟨b,hb⟩,
      p.length=0 ∧ ∀ d ∈ p.darts,Good d.fst.val ∧ Good d.snd.val
    refine ⟨Walk.nil,rfl,?_⟩
    intro d hd
    cases hd
  | succ j ih =>
    obtain ⟨p,hplen,hpGood⟩ := ih (by omega) (fun i hi => hAnc i (by omega)) (fun i hi => hGood i (by omega))
    have hne : ancestorPath b j ≠ [] := by
      apply List.length_pos_iff.mp
      rw [ancestorPath_length]
      omega
    have hedge : (bandForestGraph V).Adj ⟨ancestorPath b (j+1),hAnc (j+1) le_rfl⟩
        ⟨ancestorPath b j,hAnc j (by omega)⟩ := Or.inr ⟨hne,(ancestorPath_parent b j).symm⟩
    refine ⟨Walk.cons hedge p,?_,?_⟩
    · simp only [Walk.length_cons,hplen,Nat.add_comm]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨hGood (j+1) le_rfl,hGood j (by omega)⟩
      · exact hpGood d hd

theorem weights_descendant_geometry (T : ScheduleTree) (A V : Finset (List Bool))
    (B Λ η u W c0 a ε rem C : ℝ) (H : List Bool → ℝ)
    (hW : WeightsConclusion T A V B Λ η u W c0 a ε rem C H) :
    let R := V.filter (fun v => 0<H v)
    let I := selectedDescendants R (tileDepth u+2)
    I ⊆ T.jointGoodVertices V B Λ η ∧
      ∀ b ∈ I,∀ j : ℕ,j ≤ tileDepth u+2 → j ≤ b.length ∧ ancestorPath b j ∈ T.jointGoodVertices V B Λ η := by
  dsimp only
  have hdata : ∀ b ∈ selectedDescendants (V.filter (fun v => 0<H v)) (tileDepth u+2),
      b ∈ T.jointGoodVertices V B Λ η ∧
        ∀ j : ℕ,j ≤ tileDepth u+2 → j ≤ b.length ∧ ancestorPath b j ∈ T.jointGoodVertices V B Λ η := by
    intro b hb
    obtain ⟨v,hv,hb⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hvV,hpos⟩ := Finset.mem_filter.mp hv
    have hlen := (mem_prefixWords q (tileDepth u+2)).mp hq
    exact ⟨hW.descendants v hvV hpos q hlen,hW.ancestors v hvV hpos q hlen⟩
  exact ⟨fun b hb => (hdata b hb).1,fun b hb => (hdata b hb).2⟩

end
end SilverAudit.Transport
