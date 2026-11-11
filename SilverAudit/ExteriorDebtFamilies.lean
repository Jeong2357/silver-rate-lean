-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorMassComparison

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

def followingExterior (v : List Bool) : List Bool :=
  if hv : v.all id=true then [] else exteriorAddress v hv

theorem followingExterior_eq (v p : List Bool) (j : ℕ)
    (heq : v=exteriorLine p (j+1)) : followingExterior v=p := by
  have hv : v.all id ≠ true := by simp [heq,exteriorLine,List.all_append]
  rw [followingExterior,dif_neg hv]
  exact exteriorAddress_eq v p j hv heq

/-- The exterior drawdown sum is grouped by the actual following pivot.
Every fiber is one good right chain and costs at most four parent weights. -/
theorem exterior_debt_family_budget : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree)
    (V P : Finset (List Bool)) (B Λ η : ℝ),T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    (∀ p ∈ P,T.IsGood p B Λ η) →
    (∀ v ∈ V,∃ j : ℕ,v=exteriorLine (followingExterior v) (j+1) ∧ followingExterior v ∈ P ∧
      T.GoodPath (followingExterior v++[false]) (List.replicate j true) B Λ η) →
    (∑ v ∈ V,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤
      4*(∑ p ∈ P,T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) := by
  obtain ⟨δ,hδ,hbranch⟩ := right_branch_weight_budget
  refine ⟨δ,hδ,fun T V P B Λ η hT hB hΛ hη hηδ hgood hpaths => ?_⟩
  classical
  have hmap : ∀ v ∈ V,followingExterior v ∈ P := fun v hv => (hpaths v hv).choose_spec.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hf : ∀ p ∈ P,
      (∑ v ∈ V.filter (fun v => followingExterior v=p),T.effectiveWeight B v*
        (drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤
      4*(T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) := by
    intro p hp
    let F := V.filter (fun v => followingExterior v=p)
    have ht : 0<T.vertexValue p-B := sub_pos.mpr (hgood p hp).1
    have hhp : 0<T.vertexValue p := by linarith
    have hFpaths : ∀ v ∈ F,∃ j : ℕ,v=(p++[false])++List.replicate j true ∧
        T.GoodPath (p++[false]) (List.replicate j true) B Λ η := by
      intro v hv
      obtain ⟨hvV,hvp⟩ := Finset.mem_filter.mp hv
      obtain ⟨j,heq,hP,hpath⟩ := hpaths v hvV
      rw [hvp] at heq hpath
      exact ⟨j,by simpa only [exteriorLine,List.append_assoc,List.singleton_append] using heq,hpath⟩
    have hw := hbranch T p false F B Λ η hT hB hΛ hη hηδ hFpaths
    have hpoint : ∀ v ∈ F,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v)) ≤
        T.effectiveWeight B v*(T.leftDebt p/(T.vertexValue p-B)) := by
      intro v hv
      obtain ⟨j,heq,hpath⟩ := hFpaths v hv
      have hd := (exterior_interval_debt T p j).1
      rw [← heq] at hd
      have hratio : drawdown (T.descend v).schedule/T.vertexValue p ≤ T.leftDebt p/(T.vertexValue p-B) := by
        calc
          _ ≤ T.leftDebt p/T.vertexValue p := div_le_div_of_nonneg_right hd hhp.le
          _ ≤ _ := div_le_div_of_nonneg_left (T.leftDebt_nonneg p) ht (by linarith)
      rw [(Finset.mem_filter.mp hv).2]
      exact mul_le_mul_of_nonneg_left hratio (T.effectiveWeight_nonneg B v)
    calc
      _ ≤ ∑ v ∈ F,T.effectiveWeight B v*(T.leftDebt p/(T.vertexValue p-B)) := Finset.sum_le_sum hpoint
      _ = (∑ v ∈ F,T.effectiveWeight B v)*(T.leftDebt p/(T.vertexValue p-B)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hw (div_nonneg (T.leftDebt_nonneg p) ht.le)
        nlinarith only [hh]
  have hs := Finset.sum_le_sum hf
  simpa only [Finset.mul_sum] using hs

end
end SilverAudit.Bands
