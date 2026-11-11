-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ProjectionInverse
import Mathlib.Topology.Order.Compact

namespace SilverAudit.CompactConstraints
open Set
noncomputable section
variable {I : Type*} [TopologicalSpace I] [CompactSpace I] [Nonempty I]

/-- A single positive step works for every member of a compact family of linear
inequalities, when the direction is strict at every active constraint. -/
theorem feasible_step (slack speed : I → ℝ) (hc : Continuous slack) (hv : Continuous speed)
    (hn : ∀ i, 0 ≤ slack i) (hs : ∀ i, slack i=0 → speed i < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, t*speed i ≤ slack i := by
  let K := {i : I | 0 ≤ speed i}
  have hK : IsCompact K := (isClosed_le continuous_const hv).isCompact
  by_cases he : K.Nonempty
  · obtain ⟨i,hi,hmin⟩ := hK.exists_isMinOn he hc.continuousOn
    have hδ : 0 < slack i := by
      have hh := hn i
      by_contra h
      have hz : slack i=0 := le_antisymm (le_of_not_gt h) hh
      have hneg := hs i hz
      change 0 ≤ speed i at hi
      linarith
    obtain ⟨j,hj,hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set I).Nonempty) hv.continuousOn
    let M := max (speed j) 0+1
    have hM : 0 < M := by dsimp [M]; have := le_max_right (speed j) 0; linarith
    have hb (k : I) : speed k ≤ M := by
      have h := hmax (mem_univ k)
      change speed k ≤ speed j at h
      have hm := le_max_left (speed j) 0
      dsimp [M]
      linarith
    refine ⟨slack i/M,div_pos hδ hM,fun k => ?_⟩
    by_cases hk : 0 ≤ speed k
    · have hl := hmin hk
      have hh := mul_le_mul_of_nonneg_left (hb k) (div_nonneg hδ.le hM.le)
      rw [div_mul_cancel₀ _ hM.ne'] at hh
      exact hh.trans hl
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hδ.le hM.le) (le_of_not_ge hk)).trans (hn k)
  · refine ⟨1,zero_lt_one,fun i => ?_⟩
    have hh : speed i < 0 := by
      by_contra h
      exact he ⟨i,le_of_not_gt h⟩
    simpa only [one_mul] using hh.le.trans (hn i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normal_orthogonal (n : I → E) (b : I → ℝ) (hn : Continuous n) (hb : Continuous b)
    (x s p Z : E) (hx : ∀ i, inner ℝ (n i) x ≤ b i) (hs : ∀ i, inner ℝ (n i) s < b i)
    (hp : ∀ i, inner ℝ (n i) x=b i → inner ℝ (n i) p=0)
    (hZ : ∀ w : E, (∀ i, inner ℝ (n i) w ≤ b i) → inner ℝ Z (w-x) ≤ 0) :
    inner ℝ Z p=0 := by
  have hdir (q : E) (hq : ∀ i, inner ℝ (n i) x=b i → inner ℝ (n i) q=0)
      (ε : ℝ) (hε : 0 < ε) : inner ℝ Z q+ε*inner ℝ Z (s-x) ≤ 0 := by
    let d := q+ε • (s-x)
    have hslack : Continuous (fun i => b i-inner ℝ (n i) x) := hb.sub (hn.inner continuous_const)
    have hspeed : Continuous (fun i => inner ℝ (n i) d) := hn.inner continuous_const
    obtain ⟨t,ht,hstep⟩ := feasible_step (fun i => b i-inner ℝ (n i) x)
      (fun i => inner ℝ (n i) d) hslack hspeed (fun i => sub_nonneg.mpr (hx i)) (by
        intro i hi
        have he : inner ℝ (n i) x=b i := (sub_eq_zero.mp hi).symm
        dsimp [d]
        rw [inner_add_right,inner_smul_right,hq i he,zero_add,inner_sub_right,he]
        exact mul_neg_of_pos_of_neg hε (sub_neg.mpr (hs i)))
    have hmem : ∀ i, inner ℝ (n i) (x+t • d) ≤ b i := by
      intro i
      rw [inner_add_right,inner_smul_right]
      linarith [hstep i]
    have hh := hZ (x+t • d) hmem
    rw [add_sub_cancel_left,real_inner_smul_right] at hh
    have hle : inner ℝ Z d ≤ 0 := by
      exact nonpos_of_mul_nonpos_right hh ht
    simpa only [d,inner_add_right,real_inner_smul_right] using hle
  have hle (q : E) (hq : ∀ i, inner ℝ (n i) x=b i → inner ℝ (n i) q=0) : inner ℝ Z q ≤ 0 := by
    by_contra h
    have ha : 0 < inner ℝ Z q := lt_of_not_ge h
    let B := |inner ℝ Z (s-x)|+1
    have hB : 0 < B := by dsimp [B]; positivity
    have h := hdir q hq (inner ℝ Z q/(2*B)) (div_pos ha (by positivity))
    have hbound : -B ≤ inner ℝ Z (s-x) := by
      have hh := neg_abs_le (inner ℝ Z (s-x))
      dsimp [B]
      linarith
    have hm := mul_le_mul_of_nonneg_left hbound (div_nonneg ha.le (by positivity : 0 ≤ 2*B))
    have he : (inner ℝ Z q/(2*B))*B=inner ℝ Z q/2 := by field_simp
    nlinarith
  apply le_antisymm (hle p hp)
  have h := hle (-p) (by intro i hi; rw [inner_neg_right,hp i hi,neg_zero])
  simpa only [inner_neg_right,neg_nonpos] using h

end
end SilverAudit.CompactConstraints
