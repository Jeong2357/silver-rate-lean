-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorExceptionCover

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 4200000

/-- Removing a fixed right suffix gives an injective assignment to its
ancestors, and hence a geometric estimate for the entire finite family. -/
theorem right_tail_weight_budget : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree)
    (V A : Finset (List Bool)) (k : ℕ) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    (∀ v ∈ V,∃ b ∈ A,v=b++List.replicate k true ∧
      T.GoodPath b (List.replicate k true) B Λ η) →
    (∑ v ∈ V,T.effectiveWeight B v) ≤ (3/4:ℝ)^k*(∑ b ∈ A,T.effectiveWeight B b) := by
  obtain ⟨δ,hδ,hcontract⟩ := good_path_contraction
  refine ⟨δ,hδ,fun T V A k B Λ η hB hΛ hη hηδ hpaths => ?_⟩
  classical
  have hex : ∀ v : V,∃ b ∈ A,v.val=b++List.replicate k true ∧
      T.GoodPath b (List.replicate k true) B Λ η := fun v => hpaths v.val v.property
  choose base hbase using hex
  have hinj : Function.Injective base := by
    intro v w heq
    apply Subtype.ext
    exact (hbase v).2.1.trans (by rw [heq]; exact (hbase w).2.1.symm)
  have hs := partial_injective_sum_le (Finset.univ : Finset V) (fun _ => True) base A
    (T.effectiveWeight B) (fun v hv w hw heq => hinj heq)
    (fun v hv ht => (hbase v).1) (fun b hb => T.effectiveWeight_nonneg B b)
  simp only [ite_true] at hs
  have hp : ∀ v : V,T.effectiveWeight B v.val ≤ (3/4:ℝ)^k*T.effectiveWeight B (base v) := by
    intro v
    have hh := (hcontract T (base v) (List.replicate k true) B Λ η hB hΛ hη hηδ (hbase v).2.2).1
    simpa only [List.length_replicate,← (hbase v).2.1] using hh
  have hb : (∑ v : V,T.effectiveWeight B v.val) ≤ (3/4:ℝ)^k*(∑ b ∈ A,T.effectiveWeight B b) := by
    calc
      _ ≤ ∑ v : V,(3/4:ℝ)^k*T.effectiveWeight B (base v) := Finset.sum_le_sum (fun v _ => hp v)
      _ = (3/4:ℝ)^k*(∑ v : V,T.effectiveWeight B (base v)) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  simpa only [Finset.sum_coe_sort] using hb

theorem exterior_nonexception_line (T : ScheduleTree) (p v : List Bool) (j : ℕ) (B Λ η l r : ℝ)
    (hgood : v ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η)
    (hnot : v ∉ T.exteriorExceptions B Λ η l r) (heq : v=exteriorLine p (j+1)) :
    p ∈ T.effectiveVertexBand B l r ∧
      (∀ i : ℕ,i ≤ j+1 → T.IsJointGood (exteriorLine p i) B Λ η) ∧ ¬T.Cancels p η := by
  classical
  have hn : ¬(p ∉ T.effectiveVertexBand B l r ∨
      (∃ i : ℕ,i ≤ j+1 ∧ ¬T.IsJointGood (exteriorLine p i) B Λ η) ∨ T.Cancels p η) := by
    intro hh
    exact hnot (Finset.mem_filter.mpr ⟨hgood,p,j,heq,hh⟩)
  push_neg at hn
  exact hn

def ScheduleTree.exteriorLongVertices (T : ScheduleTree) (B Λ η l r : ℝ) (k : ℕ) : Finset (List Bool) := by
  classical
  exact (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η).filter (fun v =>
    v ∉ T.exteriorExceptions B Λ η l r ∧ ∃ p : List Bool,∃ j : ℕ,v=exteriorLine p (j+1) ∧ k<j+1)

theorem exterior_long_weight : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (B Λ η l r : ℝ) (k : ℕ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    (∑ v ∈ T.exteriorLongVertices B Λ η l r k,T.effectiveWeight B v) ≤
      (3/4:ℝ)^k*(∑ b ∈ T.effectiveVertexBand B l r,T.effectiveWeight B b) := by
  obtain ⟨δ,hδ,hbudget⟩ := right_tail_weight_budget
  refine ⟨δ,hδ,fun T B Λ η l r k hT hB hΛ hη hηδ => ?_⟩
  classical
  apply hbudget T _ _ k B Λ η hB hΛ hη hηδ
  intro v hv
  obtain ⟨hgood,hnot,p,j,heq,hkj⟩ := Finset.mem_filter.mp hv
  obtain ⟨hparent,hall,hcancel⟩ := exterior_nonexception_line T p v j B Λ η l r hgood hnot heq
  let s := j+1-k
  have hs0 : 0 < s := by dsimp [s]; omega
  have hsN : s ≤ j+1 := Nat.sub_le _ _
  have hend : exteriorLine p (j+1) ∈ T.effectiveVertexBand B l r := by
    rw [← heq]
    exact (Finset.mem_filter.mp hgood).1
  have hbase := exteriorLine_band_suffix T hT p (j+1) B l r hend 0 s (Nat.zero_le _) hsN hparent
  refine ⟨exteriorLine p s,hbase,?_,?_⟩
  · rw [heq,exteriorLine_right_extension p s (j+1) hs0 hsN]
    have hsub : j+1-s=k := by dsimp [s]; omega
    rw [hsub]
  · intro i hi
    have hi' : i ≤ k := by simpa only [List.length_replicate] using hi
    rw [List.take_replicate,min_eq_left hi']
    have hext := exteriorLine_right_extension p s (s+i) hs0 (by omega)
    rw [Nat.add_sub_cancel_left] at hext
    rw [← hext]
    exact (hall (s+i) (by dsimp [s]; omega)).1

end
end SilverAudit.Bands
