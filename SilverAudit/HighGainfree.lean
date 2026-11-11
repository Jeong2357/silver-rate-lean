-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EightStageCollapse
import SilverAudit.HighInterpolation

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 0

theorem active_comparisons (B : Fin 8 → Fin 8 → ℝ)
    (h : ∀ r : Fin 16, B (pair r).1 (pair r).1 = B (pair r).2 (pair r).1)
    (hz : ∀ j, B j 7 = 0) (i : Fin 7) (j : Fin 8)
    (hi : i.val ≤ j.val) (hj : j.val < (EightStage.after i).val) :
    B j i.castSucc-B (EightStage.after i) i.castSucc=0 ∧
    B j (EightStage.after i)-B (EightStage.after i) (EightStage.after i)=0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  have h12 := h 12; have h13 := h 13; have h14 := h 14; have h15 := h 15
  norm_num [pair] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  fin_cases i <;> fin_cases j <;> simp_all [EightStage.after]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mapped_position (θ : Param) (T : Vector →ₗ[ℝ] E) (i : Fin 8) :
    T (position θ i) = EightStage.position (gap θ) (pivot θ) (fun j => T (gradient θ j)) i := by
  have he : position θ i = gap θ 7 • gradient θ 7 +
      ∑ k : Fin 7, if i.val ≤ k.val then phase θ k • gradient θ k.castSucc else 0 := by
    ext j
    simp [position,Finset.sum_apply,apply_ite (fun v : Vector => v j)]
  rw [he,map_add,map_smul,map_sum]
  simp only [EightStage.position,apply_ite T,map_smul,map_zero,phase]

theorem mapped_endpoint (θ : Param) (T : Vector →ₗ[ℝ] E) (i : Fin 8) :
    T (endpoint θ i 1) = EightStage.endpoint (gap θ) (pivot θ) (fun j => T (gradient θ j)) i := by
  have he : endpoint θ i 1 = position θ i-gap θ i • gradient θ i := rfl
  rw [he,map_sub,map_smul,mapped_position]
  rfl

theorem affine_implies_active (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ)
    (T : Vector →ₗ[ℝ] E)
    (hT : ∀ u v, Inner.inner ℝ (T u) (T v) = inner ξ u v) :
    EightStage.Active (gap θ) (pivot θ) (fun j => T (gradient θ j)) := by
  let B : Fin 8 → Fin 8 → ℝ := fun j k => inner ξ (gradient θ j) (endpoint θ k 1)
  have hB (r : Fin 16) : B (pair r).1 (pair r).1 = B (pair r).2 (pair r).1 := by
    have h := ha.2.1 r
    simpa only [plane,all_offsets_zero θ ξ ha,sub_zero] using h
  have hz (j : Fin 8) : B j 7=0 := by
    dsimp [B]
    rw [endpoint_last,inner_zero_right]
  intro i j hi hj
  have h := active_comparisons B hB hz i j hi hj
  simp only [← mapped_endpoint, _root_.inner_sub_left,hT]
  exact h

theorem gainfree_source_norm (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ)
    (hpd : (gramOf ξ).PosDef) (hb : ∀ i, pivot θ i ≠ 0)
    (hg : ∀ i, pivot θ i * EightStage.totalMass (gap θ) (pivot θ) i =
      EightStage.leftMass (gap θ) (pivot θ) i * EightStage.rightMass (gap θ) (pivot θ) i) :
    sourceNorm θ ξ = (EightStage.totalMass (gap θ) (pivot θ) 3)^2 * (rq/θ 5)^2 := by
  let T := GramRealization.realize 8 (gramOf ξ) hpd
  have hT (u v : Vector) : Inner.inner ℝ (T u) (T v) = inner ξ u v :=
    GramRealization.realize_inner 8 (gramOf ξ) hpd u v
  have h := EightStage.full_collapse (gap θ) (pivot θ) (fun j => T (gradient θ j))
    (affine_implies_active θ ξ ha T hT) hb hg
  rw [← mapped_position] at h
  have hy : ‖T Y‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq,hT,ha.2.2.1]
  have he : gradient θ 7 = -(rq/θ 5) • Y := rfl
  rw [he,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,neg_sq,hy,mul_one] at h
  rw [sourceNorm,← hT,real_inner_self_eq_norm_sq,h]

def Gainfree (θ : Param) : Prop :=
  ∀ i, pivot θ i * EightStage.totalMass (gap θ) (pivot θ) i =
    EightStage.leftMass (gap θ) (pivot θ) i * EightStage.rightMass (gap θ) (pivot θ) i

theorem gainfree_target (θ : Param) (hp : ParametersPositive θ) (hg : Gainfree θ) :
    target θ = (EightStage.totalMass (gap θ) (pivot θ) 3)^2 * (rq/θ 5)^2 := by
  let L := θ 1+θ 2+θ 3
  let R := θ 4+θ 5+θ 6
  let M := EightStage.totalMass (gap θ) (pivot θ) 3
  have hm : M=L+R+θ 2/θ 0 := by
    dsimp [M,L,R,EightStage.totalMass,EightStage.leftMass,EightStage.rightMass,gap,pivot]
    ring
  have h1 : θ 3*L=θ 1*θ 2 := by
    have h := hg 1
    dsimp [EightStage.totalMass,EightStage.leftMass,EightStage.rightMass,gap,pivot] at h
    dsimp [L]
    nlinarith [h]
  have h5 : θ 6*R=θ 4*θ 5 := by
    have h := hg 5
    dsimp [EightStage.totalMass,EightStage.leftMass,EightStage.rightMass,gap,pivot] at h
    dsimp [R]
    nlinarith [h]
  have h3 : θ 2/θ 0*M=L*R := by
    have h := hg 3
    change θ 2/θ 0*M=_ at h
    convert h using 1 <;>
      dsimp [L,R,EightStage.leftMass,EightStage.rightMass,gap,pivot] <;> ring
  have ha : θ 0 ≠ 0 := ne_of_gt hp.1
  have hu : θ 5 ≠ 0 := ne_of_gt hp.2.1
  have hk1 : θ 3 ≠ 0 := ne_of_gt (hp.2.2.2.2.2 1)
  have hk2 : θ 6 ≠ 0 := ne_of_gt (hp.2.2.2.2.2 5)
  have hu1 : θ 2 ≠ 0 := by
    have ha := hp.2.2.2.2.1 2
    have hb := hp.2.2.2.2.1 3
    have hc := hp.2.2.2.2.2 2
    change 0 < θ 9 at ha
    change 0 < θ 2-θ 9-θ 10 at hb
    change 0 < θ 10 at hc
    linarith
  have hd1 : θ 1*L/(θ 3*θ 2)=L^2/θ 2^2 := by
    apply (div_eq_div_iff (mul_ne_zero hk1 hu1) (pow_ne_zero 2 hu1)).mpr
    linear_combination -L*θ 2*h1
  have hd2 : θ 4*R/(θ 6*θ 5)=R^2/θ 5^2 := by
    apply (div_eq_div_iff (mul_ne_zero hk2 hu) (pow_ne_zero 2 hu)).mpr
    linear_combination -R*θ 5*h5
  have hr : θ 0*L*R=θ 2*M := by
    have hh := h3
    field_simp at hh
    nlinarith [hh]
  change rq^2*θ 0^2*(θ 1*L/(θ 3*θ 2))*(θ 4*R/(θ 6*θ 5)) = _
  rw [hd1,hd2]
  calc
    rq^2*θ 0^2*(L^2/θ 2^2)*(R^2/θ 5^2) =
        rq^2*(θ 0*L*R)^2/(θ 2^2*θ 5^2) := by ring
    _ = M^2*(rq/θ 5)^2 := by rw [hr]; field_simp <;> ring

theorem gainfree_norm_eq_target (θ : Param) (ξ : Coordinates) (hp : ParametersPositive θ)
    (ha : AffineConditions θ ξ) (hpd : (gramOf ξ).PosDef) (hg : Gainfree θ) :
    sourceNorm θ ξ=target θ := by
  rw [gainfree_source_norm θ ξ ha hpd (fun i => ne_of_gt (hp.2.2.2.2.2 i)) hg,
    gainfree_target θ hp hg]

theorem gainfree_logScore (seed : Coordinates) (θ : Param) (hp : ParametersPositive θ)
    (hf : FiniteConditions θ (solution seed θ)) (hg : Gainfree θ) :
    logScore seed θ=0 := by
  have hn : 0 < sourceNorm θ (solution seed θ) := source_norm_positive θ _ hf.2.1 hf.2.2.1
  unfold logScore
  rw [← gainfree_norm_eq_target θ (solution seed θ) hp hf.1 hf.2.1 hg,
    div_self (ne_of_gt hn),Real.log_one]

end
end SilverAudit.HighNeighborhood
