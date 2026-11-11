-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighAuxiliary
import SilverAudit.HighSuffix

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood GramRealization
noncomputable section
set_option maxHeartbeats 0

theorem first_shifted_suffix_scalar (μ β η ν K α s c p q : ℝ)
    (hμ : 0 ≤ μ) (hβ : 0 < β) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hsb : s ≤ μ*K/β) (hηb : η ≤ ν*β)
    (hp : ν*K*α ≤ p) (hq : p ≤ q) :
    s*((η-μ)*α)-c ≤ μ*q := by
  have hsβ := (le_div_iff₀ hβ).mp hsb
  have h1 := mul_le_mul_of_nonneg_left hηb hs
  have h2 := mul_le_mul_of_nonneg_right hsβ hν
  have h3 : s*η ≤ μ*K*ν := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hα
  have h5 := mul_le_mul_of_nonneg_left (hp.trans hq) hμ
  have h6 : 0 ≤ s*μ*α := mul_nonneg (mul_nonneg hs hμ) hα
  nlinarith

theorem inner_shifted (θ : Param) (ξ : Coordinates) (η : ℝ) (i : Fin 8) (u : Vector) :
    HighNeighborhood.inner ξ u (shifted θ η i)=
      HighNeighborhood.inner ξ u (endpoint θ i 0)+η*HighNeighborhood.inner ξ u (gradient θ i) := by
  simp only [shifted,HighNeighborhood.inner,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem plane_shifted (θ : Param) (ξ : Coordinates) (η : ℝ) (i j : Fin 8) :
    plane θ ξ j (shifted θ η i)=plane θ ξ j (endpoint θ i 0)+
      η*HighNeighborhood.inner ξ (gradient θ j) (gradient θ i) := by
  unfold plane
  rw [inner_shifted]
  ring

theorem shifted_comparison (θ : Param) (ξ : Coordinates) (η : ℝ) (i j : Fin 8) :
    shiftedResidual θ ξ η i (comparisonIndex j)=
      plane θ ξ i (shifted θ η i)-plane θ ξ j (shifted θ η i) := by
  fin_cases j <;> rfl

theorem first_shifted_old_height (θ : Param) (ξ : Coordinates) (η : ℝ)
    (ha : AffineConditions θ ξ) :
    HighNeighborhood.inner ξ HighNeighborhood.Y (shifted θ η 0)=
      (η-θ 15)*HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ 0) := by
  have hb := source_boundary θ ξ ha
  change -HighNeighborhood.inner ξ HighNeighborhood.Y (endpoint θ 0 0)=
    θ 15*HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ 0) at hb
  rw [inner_shifted]
  nlinarith

theorem normalized_suffix_slope (θ : Param) (ξ : Coordinates) (ε ν β : ℝ)
    (hp : ParametersPositive θ) (hf : AffineConditions θ ξ) (ha : AuxGood θ ξ ε ν)
    (hμ : 0 ≤ θ 15) (hβ : 0 < β) (hmax : β ≤ rq+ε) (i : Fin 8) :
    θ 15*HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ i) ≤
      θ 15*(3*rq/(7*β*H2 θ)) := by
  have h := upper_bound_of_auxGood θ ξ ε ν β hp hf ha hβ.le hmax i
  have hH : 0 < H2 θ := hp.2.2.2.1
  have hq : rq ≠ 0 := ne_of_gt rq_positive
  have hscale : 0 ≤ θ 15*rq/(β*H2 θ) :=
    div_nonneg (mul_nonneg hμ rq_positive.le) (mul_pos hβ hH).le
  have hh := mul_le_mul_of_nonneg_left h hscale
  have he1 : (θ 15*rq/(β*H2 θ))*((β*H2 θ/rq)*HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ i)) =
      θ 15*HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ i) := by field_simp
  have he2 : (θ 15*rq/(β*H2 θ))*(3/7)=θ 15*(3*rq/(7*β*H2 θ)) := by ring
  rw [he1,he2] at hh
  exact hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem aligned_signed_suffix_supports (θ : Param) (ξ : Coordinates) (ε ν β η : ℝ)
    (hp : ParametersPositive θ) (hf : FiniteConditions θ ξ) (ha : AuxGood θ ξ ε ν)
    (hshift : ShiftGood θ ξ η) (hμ : 0 ≤ θ 15) (hβ : 0 < β) (hmax : β ≤ rq+ε)
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hηb : η ≤ ν*β)
    (Yold : E) (hY : Inner.inner ℝ Yold Yold=1)
    (n : ℕ) (z g : Fin n → E) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, d i ≤ Inner.inner ℝ (g i) (z i))
    (hi : ∀ i j, d i+Inner.inner ℝ (g i) (z j-z i) ≤ d j)
    (hgz : ∀ i, 0 ≤ Inner.inner ℝ Yold (g i))
    (hzz : ∀ i, 0 ≤ Inner.inner ℝ Yold (z i))
    (hheight : ∀ i, θ 15*(3*rq/(7*β*H2 θ))*Inner.inner ℝ Yold (z i) ≤ d i)
    (hgslope : ∀ i, Inner.inner ℝ Yold (g i) ≤ θ 15*(11*rq/(10*H2 θ))/β) :
    ∃ T : Vector →ₗ[ℝ] Extended E,
    ∃ hr : ∀ r ∈ mergedRows θ T n z g d, 0 ≤ r.2,
      T HighNeighborhood.Y=embedOld Yold ∧
      (∀ u v, Inner.inner ℝ (T u) (T v)=HighNeighborhood.inner ξ u v) ∧
      (∀ (i : Fin 8) (e : Fin 2), Moreau.Supports (Moreau.planeEpigraph (mergedRows θ T n z g d) hr)
        (T (endpoint θ i e)) (θ 15*HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e))
        (θ 15 • T (gradient θ i))) ∧
      (∀ i : Fin 8, Moreau.Supports (Moreau.planeEpigraph (mergedRows θ T n z g d) hr)
        (T (shifted θ η i)) (θ 15*HighNeighborhood.inner ξ (gradient θ i) (shifted θ η i))
        (θ 15 • T (gradient θ i))) ∧
      (∀ i, Moreau.Supports (Moreau.planeEpigraph (mergedRows θ T n z g d) hr)
        (embedOld (z i)) (d i) (embedOld (g i))) ∧
      (∀ v : E, Inner.inner ℝ (T (position θ 0)) (embedOld v)=0) := by
  obtain ⟨T,rows,hr,hTY,hT,hcross,hrows,hend,hold,horth⟩ :=
    aligned_endpoint_suffix_supports θ ξ hf hμ Yold hY n z g d (θ 15*(3*rq/(7*β*H2 θ)))
      hd hc hi hgz hzz hheight (normalized_suffix_slope θ ξ ε ν β hp hf.1 ha hμ hβ hmax)
  subst rows
  refine ⟨T,hr,hTY,hT,hend,?_,hold,horth⟩
  intro i
  have hpi : 0 ≤ plane θ ξ i (shifted θ η i) :=
    shifted_nonnegative θ ξ η hf.1 hshift i 0 (by simp)
  have hpin : 0 ≤ HighNeighborhood.inner ξ (gradient θ i) (shifted θ η i) := by
    simpa only [plane,all_offsets_zero θ ξ hf.1,sub_zero] using hpi
  apply merged_plane_supports θ ξ T hT n z g d hr (shifted θ η i) i (mul_nonneg hμ hpin)
  · intro j
    have h := shifted_nonnegative θ ξ η hf.1 hshift i (comparisonIndex j) (by
      intro hh
      have hj := congrArg Fin.val hh.2
      dsimp [comparisonIndex] at hj
      omega)
    rw [shifted_comparison] at h
    simp only [plane,all_offsets_zero θ ξ hf.1,sub_zero] at h
    exact mul_le_mul_of_nonneg_left (by linarith) hμ
  · intro j
    rw [real_inner_comm (T (shifted θ η i)) (embedOld (g j)),hcross]
    by_cases hi0 : i=0
    · subst i
      rw [first_shifted_old_height θ ξ η hf.1]
      have hα : 0 ≤ HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ 0) := hf.2.2.2.1.le
      have hK : 0 ≤ 11*rq/(10*H2 θ) := by
        exact div_nonneg (mul_nonneg (by norm_num) rq_positive.le)
          (mul_nonneg (by norm_num) hp.2.2.2.1.le)
      have hb := first_bound_of_auxGood θ ξ ε ν ν hp ha le_rfl
      simp only [firstCoefficient,abs_of_nonneg hα] at hb
      have hn : 0 ≤ HighNeighborhood.inner ξ (gradient θ 0) (gradient θ 0) := by
        rw [← hT]
        exact real_inner_self_nonneg
      have hinc : plane θ ξ 0 (endpoint θ 0 0) ≤ plane θ ξ 0 (shifted θ η 0) := by
        rw [plane_shifted]
        exact le_add_of_nonneg_right (mul_nonneg hη hn)
      have hh := first_shifted_suffix_scalar (θ 15) β η ν (11*rq/(10*H2 θ))
        (HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ 0))
        (Inner.inner ℝ Yold (g j)) (Inner.inner ℝ (g j) (z j)-d j)
        (plane θ ξ 0 (endpoint θ 0 0)) (plane θ ξ 0 (shifted θ η 0))
        hμ hβ hη hν hK hα (hgz j) (sub_nonneg.mpr (hc j)) (hgslope j) hηb
        (by simpa only [mul_assoc] using hb) hinc
      simpa only [plane,all_offsets_zero θ ξ hf.1,sub_zero,mul_comm] using hh
    · have hy : HighNeighborhood.inner ξ HighNeighborhood.Y (shifted θ η i) ≤ 0 := by
        have h := shifted_nonnegative θ ξ η hf.1 hshift i 9 (by simp [hi0])
        change 0 ≤ -HighNeighborhood.inner ξ HighNeighborhood.Y (shifted θ η i) at h
        linarith
      have h := mul_nonpos_of_nonpos_of_nonneg hy (hgz j)
      have hpos := mul_nonneg hμ hpin
      linarith [hc j]

end
end SilverAudit.HighInterpolation
