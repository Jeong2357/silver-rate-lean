-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighPhase
import SilverAudit.HighSignedSuffix

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood SignedIntervals
noncomputable section
set_option maxHeartbeats 0

theorem source_gradient_bounds (θ : Param) (ξ : Coordinates)
    (hp : ParametersPositive θ) (hf : FiniteConditions θ ξ) (i : Fin 8) :
    0 ≤ HighNeighborhood.inner ξ (position θ 0) (gradient θ i) ∧
    HighNeighborhood.inner ξ (position θ 0) (gradient θ i) ≤ 11*sourceNorm θ ξ/(10*H1 θ) := by
  by_cases hi : i=7
  · subst i
    have he : HighNeighborhood.inner ξ (position θ 0) (gradient θ 7)=0 := by
      change HighNeighborhood.inner ξ (position θ 0) (fun j => -(rq/θ 5)*HighNeighborhood.Y j)=0
      rw [HighNeighborhood.inner_smul_right,hf.1.2.2.2,mul_zero]
    rw [he]
    refine ⟨le_rfl,?_⟩
    exact div_nonneg (mul_nonneg (by norm_num) (source_norm_positive θ ξ hf.2.1 hf.2.2.1).le)
      (mul_nonneg (by norm_num) hp.2.2.1.le)
  · have hit : i.val < 7 := by have := i.isLt; by_contra hh; have : i=7 := Fin.ext (by omega); contradiction
    have h := (slope_bounds θ ξ hp hf.2.2.1 ⟨i.val,hit⟩).2.2
    exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mapped_phase_left (θ : Param) (T : Vector →ₗ[ℝ] E) (η : ℝ) (i : Fin 8)
    (hμ : θ 15 ≠ 0) : T (shifted θ η i)=T (position θ i)-(θ 15 • T (gradient θ i))-
      (-η/θ 15) • (θ 15 • T (gradient θ i)) := by
  rw [map_shifted,map_endpoint]
  simp only [ite_true]
  rw [smul_smul,div_mul_cancel₀ _ hμ]
  module

theorem mapped_phase_right (θ : Param) (T : Vector →ₗ[ℝ] E) (i : Fin 8) (S : ℝ)
    (hgap : gap θ i=θ 15*(1+S)) : T (endpoint θ i 1)=T (position θ i)-(θ 15 • T (gradient θ i))-
      S • (θ 15 • T (gradient θ i)) := by
  rw [map_endpoint]
  simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false]
  rw [hgap]
  module

theorem mapped_height_bound (θ : Param) (ξ : Coordinates) (T : Vector →ₗ[ℝ] E)
    (hT : ∀ u v, Inner.inner ℝ (T u) (T v)=HighNeighborhood.inner ξ u v)
    (ha : AffineConditions θ ξ) (hμ : 0 ≤ θ 15) (i : Fin 8) (z : Vector)
    (hh : 3*HighNeighborhood.inner ξ (position θ 0) z/(7*H1 θ) ≤ plane θ ξ i z) :
    (3*θ 15/(7*H1 θ))*Inner.inner ℝ (T (position θ 0)) (T z) ≤
      θ 15*HighNeighborhood.inner ξ (gradient θ i) z := by
  have h := mul_le_mul_of_nonneg_left hh hμ
  simp only [plane,all_offsets_zero θ ξ ha,sub_zero] at h
  calc
    _ = θ 15*(3*HighNeighborhood.inner ξ (position θ 0) z/(7*H1 θ)) := by rw [hT]; ring
    _ ≤ _ := h

/-- The source interface bounds hold at every actual proximal query in a signed
phase, including the interval between its extreme queries. -/
theorem signed_phase_interface (θ : Param) (ξ : Coordinates) (T : Vector →ₗ[ℝ] E)
    (hT : ∀ u v, Inner.inner ℝ (T u) (T v)=HighNeighborhood.inner ξ u v)
    (rows : List (E × ℝ)) (hr : ∀ r ∈ rows, 0 ≤ r.2)
    (hp : ParametersPositive θ) (hf : FiniteConditions θ ξ) (η : ℝ)
    (hshift : ShiftGood θ ξ η) (hμ : 0 < θ 15) (i : Fin 8) (h : List ℝ)
    (hgap : gap θ i=θ 15*(1+prefixMax h)) (hneg : θ 15*negativeMass h ≤ η)
    (hl : Moreau.Supports (Moreau.planeEpigraph rows hr) (T (shifted θ η i))
      (θ 15*HighNeighborhood.inner ξ (gradient θ i) (shifted θ η i)) (θ 15 • T (gradient θ i)))
    (hright : Moreau.Supports (Moreau.planeEpigraph rows hr) (T (endpoint θ i 1))
      (θ 15*HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i 1)) (θ 15 • T (gradient θ i))) :
    ∀ p : List ℝ, p.IsPrefix h →
    let X := T (position θ 0)
    let G := θ 15 • T (gradient θ i)
    let z := T (position θ i)-G-p.sum • G
    0 ≤ Inner.inner ℝ X z ∧ 0 ≤ Inner.inner ℝ X G ∧
      Inner.inner ℝ X G ≤ 11*θ 15*‖X‖^2/(10*H1 θ) ∧
      (3*θ 15/(7*H1 θ))*Inner.inner ℝ X z ≤ Moreau.planeMaximum rows z := by
  have hxl : 0 ≤ Inner.inner ℝ (T (position θ 0)) (T (shifted θ η i)) := by
    rw [hT]
    exact shifted_nonnegative θ ξ η hf.1 hshift i 10 (by simp)
  have hxr : 0 ≤ Inner.inner ℝ (T (position θ 0)) (T (endpoint θ i 1)) := by
    rw [hT]
    exact (hf.2.2.2.2 hμ.le).1 i 1 10
  have hdl := mapped_height_bound θ ξ T hT hf.1 hμ.le i (shifted θ η i) (by
    have hh := shifted_nonnegative θ ξ η hf.1 hshift i 11 (by simp)
    change 0 ≤ plane θ ξ i (shifted θ η i)-3*HighNeighborhood.inner ξ (position θ 0) (shifted θ η i)/(7*H1 θ) at hh
    linarith)
  have hdr := mapped_height_bound θ ξ T hT hf.1 hμ.le i (endpoint θ i 1) (by
    have hh := (hf.2.2.2.2 hμ.le).1 i 1 11
    change 0 ≤ plane θ ξ i (endpoint θ i 1)-3*HighNeighborhood.inner ξ (position θ 0) (endpoint θ i 1)/(7*H1 θ) at hh
    linarith)
  have hleftEq := mapped_phase_left θ T η i (ne_of_gt hμ)
  have hrightEq := mapped_phase_right θ T i (prefixMax h) hgap
  rw [hleftEq] at hl hxl hdl
  rw [hrightEq] at hright hxr hdr
  intro p hprefix
  have hn : -η/θ 15 ≤ -negativeMass h := by
    have hh : negativeMass h ≤ η/θ 15 := (le_div_iff₀ hμ).mpr (by nlinarith [hneg])
    simpa only [neg_div] using neg_le_neg hh
  obtain ⟨d,hd,hX,hdX⟩ := Moreau.line_supports_interface (Moreau.planeEpigraph rows hr)
    (T (position θ i)) (θ 15 • T (gradient θ i)) (θ 15 • T (gradient θ i)) (T (position θ 0))
    (-η/θ 15) (prefixMax h) p.sum _ _ (3*θ 15/(7*H1 θ))
    (hn.trans (SignedPhase.prefix_sum_lower p h hprefix)) (prefix_sum_le_prefixMax p h hprefix)
    hl hright hxl hxr hdl hdr
  have hv := Moreau.plane_value_of_supports rows hr _ _ d hd
  have hG := source_gradient_bounds θ ξ hp hf i
  have hG0 := mul_nonneg hμ.le hG.1
  have hG1 := mul_le_mul_of_nonneg_left hG.2 hμ.le
  have hnorm : ‖T (position θ 0)‖^2=sourceNorm θ ξ := by rw [← real_inner_self_eq_norm_sq,hT]; rfl
  refine ⟨hX,?_,?_,by simpa only [hv] using hdX⟩
  · simpa only [real_inner_smul_right,hT] using hG0
  · rw [real_inner_smul_right,hT,hnorm]
    calc
      _ ≤ θ 15*(11*sourceNorm θ ξ/(10*H1 θ)) := hG1
      _ = _ := by ring

end
end SilverAudit.HighInterpolation
