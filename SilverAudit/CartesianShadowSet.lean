-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianAbsoluteFinite
import Mathlib.Data.Fintype.EquivFin

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3200000

theorem sum_finset_equivFin {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ i : Fin S.card,f (S.equivFin.symm i).val)=∑ p ∈ S,f p := by
  have hh := Equiv.sum_comp S.equivFin.symm (fun p : S => f p.val)
  simpa only [Finset.sum_coe_sort] using hh

/-- Set-wise actual shadow charging: parent choices and finite enumeration
are constructed from the proved actual good-parent membership data. -/
theorem cartesian_shadow_positive_set : ∃ d > 0,∀ (xs : List ℝ) (S : Finset (List Bool))
    (B Λ η F u W C P l r : ℝ),
    let T := cartesianTree xs
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ d → 0 ≤ F → 0 < u → l ≤ r →
    (∀ v ∈ S,T.IsGood v B Λ η ∧ ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η) →
    (∀ v ∈ S,Real.log (T.vertexValue v-B) ∈ Icc l r) →
    (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+F/u)*(s+B)) →
    (∑ v ∈ S,T.effectiveWeight B v) ≤ P*W*u →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y) ≤ C*W →
    (∑ v ∈ S,T.effectiveWeight B v*max (T.splitGain v B Λ) 0) ≤
      (C/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)+2*F*P)*W := by
  obtain ⟨d,hd,hbound⟩ := cartesian_shadow_positive_budget
  refine ⟨d,hd,?_⟩
  intro xs S B Λ η F u W C P l r
  dsimp only
  intro hB hΛ hη hηd hF hu hlr hgood ht hphi hweight hbudget
  classical
  let T := cartesianTree xs
  let e := S.equivFin.symm
  have hchoose : ∀ i : Fin S.card,∃ p : List Bool,∃ b : Bool,
      (e i).val=p++[b] ∧ T.IsGood p B Λ η := fun i => (hgood _ (e i).property).2
  choose parents sides hEq hParent using hchoose
  have hinj : Function.Injective (fun i : Fin S.card => parents i++[sides i]) := by
    intro i j heq
    apply e.injective
    apply Subtype.ext
    rw [hEq i,hEq j]
    exact heq
  have hg : ∀ i : Fin S.card,T.IsGood (parents i) B Λ η ∧ T.IsGood (parents i++[sides i]) B Λ η := by
    intro i
    exact ⟨hParent i,by rw [← hEq i]; exact (hgood _ (e i).property).1⟩
  have ht' : ∀ i : Fin S.card,Real.log (T.vertexValue (parents i++[sides i])-B) ∈ Icc l r := by
    intro i
    rw [← hEq i]
    exact ht _ (e i).property
  have hw' : (∑ i : Fin S.card,T.effectiveWeight B (parents i++[sides i])) ≤ P*W*u := by
    rw [← sum_finset_equivFin S (T.effectiveWeight B)] at hweight
    change (∑ i : Fin S.card,T.effectiveWeight B (e i).val) ≤ P*W*u at hweight
    simpa only [hEq] using hweight
  have hb := hbound xs S.card parents sides B Λ η F u W C P l r hinj hB hΛ hη hηd hF hu hlr hg ht' hphi hw' hbudget
  simp_rw [← hEq] at hb
  change (∑ i : Fin S.card,T.effectiveWeight B (S.equivFin.symm i).val*
    max (T.splitGain (S.equivFin.symm i).val B Λ) 0) ≤ _ at hb
  rw [sum_finset_equivFin S (fun p => T.effectiveWeight B p*max (T.splitGain p B Λ) 0)] at hb
  exact hb

end
end SilverAudit.Bands
