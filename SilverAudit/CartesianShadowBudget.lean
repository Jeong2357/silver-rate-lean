-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShadowCharging

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3200000

theorem ScheduleTree.exp_effectiveWeight (T : ScheduleTree) (B : ℝ) (p : List Bool) (hp : B < T.vertexValue p) :
    Real.exp (Silver.nu*Real.log (T.vertexValue p-B))=T.effectiveWeight B p := by
  unfold effectiveWeight
  rw [max_eq_left (sub_nonneg.mpr hp.le),Real.rpow_def_of_pos (sub_pos.mpr hp)]
  congr 1
  ring

/-- Actual good-edge shadow charging, including the exact frontier identity
and the already proved literal refinement-budget integral. -/
theorem cartesian_shadow_positive_budget : ∃ d > 0,∀ (xs : List ℝ) (n : ℕ)
    (parents : Fin n → List Bool) (side : Fin n → Bool) (B Λ η F u W C P l r : ℝ),
    let T := cartesianTree xs
    let v := fun i => parents i++[side i]
    Function.Injective v → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ d → 0 ≤ F → 0 < u → l ≤ r →
    (∀ i,T.IsGood (parents i) B Λ η ∧ T.IsGood (v i) B Λ η) →
    (∀ i,Real.log (T.vertexValue (v i)-B) ∈ Icc l r) →
    (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+F/u)*(s+B)) →
    (∑ i : Fin n,T.effectiveWeight B (v i)) ≤ P*W*u →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y) ≤ C*W →
    (∑ i : Fin n,T.effectiveWeight B (v i)*max (T.splitGain (v i) B Λ) 0) ≤
      (C/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)+2*F*P)*W := by
  obtain ⟨d,hd,hfrontier⟩ := good_edge_shadow_frontier
  refine ⟨d,hd,?_⟩
  intro xs n parents side B Λ η F u W C P l r
  dsimp only
  intro hinj hB hΛ hη hηd hF hu hlr hgood ht hphi hweight hbudget
  let T := cartesianTree xs
  let v := fun i => parents i++[side i]
  let a := Real.log Silver.rho/4
  let b := Real.log Silver.rho/2
  let t : Fin n → ℝ := fun i => Real.log (T.vertexValue (v i)-B)
  let g : Fin n → ℝ := fun i => max (T.splitGain (v i) B Λ) 0
  let R : ℝ → ℝ := fun y => effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y
  have hω : 0 < Real.log Silver.rho := Real.log_pos (by linarith [Silver.rho_bounds.1])
  have hab : a<b := by dsimp [a,b]; linarith
  have hR : IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*R y) volume (l+a) (r+b) :=
    weighted_thresholdState_integrable xs.length (fun j => xs[j.val]) B (l+a) (r+b)
      (fun K => rankRefinementBudget xs.length (fun j => xs[j.val]) K B Λ)
  have heq : ∀ i : Fin n,Real.exp (Silver.nu*t i)=T.effectiveWeight B (v i) := by
    intro i
    exact T.exp_effectiveWeight B (v i) (hgood i).2.1
  have hpoint : ∀ y ∈ Icc (l+a) (r+b),
      (∑ i ∈ activeShadows n t a b y,g i) ≤ R y+(2*F/u)*(activeShadows n t a b y).card := by
    intro y hy
    let S := activeShadows n t a b y
    let active := S.image v
    have hfront : active ⊆ T.frontierPaths (B+Real.exp y) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      have hshadow := (Finset.mem_filter.mp hi).2
      exact hfrontier T (parents i) (side i) B Λ η (cartesianTree_valid xs) hB hΛ hη hηd
        (hgood i).1 (hgood i).2 y ⟨hshadow.1.le,hshadow.2⟩
    have hsteps : ∀ p ∈ active,B < T.vertexValue p := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact (hgood i).2.1
    have hb := cartesian_frontier_positive_gain_sum xs active B Λ (F/u) y hB hΛ (div_nonneg hF hu.le) hfront hsteps hphi
    rw [Finset.sum_image (fun i hi j hj heq => hinj heq),Finset.card_image_of_injective _ hinj] at hb
    dsimp only [active,S,R,g] at *
    convert hb using 1 <;> ring
  have hb := shadow_charging n t g R Silver.nu a b l r (2*F/u) (C*W)
    Silver.nu_positive hab hlr ht hR hbudget hpoint
  simp_rw [heq] at hb
  have hscale := mul_le_mul_of_nonneg_left hweight (div_nonneg (by positivity : 0 ≤ 2*F) hu.le)
  have hid : (2*F/u)*(P*W*u)=2*F*P*W := by field_simp <;> ring
  rw [hid] at hscale
  calc
    _ ≤ C*W/shadowMass Silver.nu a b+2*F*P*W := by exact hb.trans (add_le_add le_rfl hscale)
    _ = _ := by ring

end
end SilverAudit.Bands
