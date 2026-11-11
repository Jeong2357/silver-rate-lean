-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighInterpolation
import SilverAudit.AlignedGram
import SilverAudit.MoreauSegment

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood GramRealization
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 0
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Extended (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  WithLp 2 (E × EuclideanSpace ℝ (Fin 8))

def mergedRows (θ : Param) (T : Vector →ₗ[ℝ] Extended E)
    (n : ℕ) (z g : Fin n → E) (d : Fin n → ℝ) : List (Extended E × ℝ) :=
  List.ofFn (fun i : Fin 8 => (θ 15 • T (gradient θ i),0)) ++
  List.ofFn (fun i : Fin n => (embedOld (g i),Inner.inner ℝ (g i) (z i)-d i))

theorem mergedOffsets_nonnegative (θ : Param) (T : Vector →ₗ[ℝ] Extended E)
    (n : ℕ) (z g : Fin n → E) (d : Fin n → ℝ)
    (hc : ∀ i, d i ≤ Inner.inner ℝ (g i) (z i)) :
    ∀ r ∈ mergedRows θ T n z g d, 0 ≤ r.2 := by
  intro r h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact le_rfl
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact sub_nonneg.mpr (hc i)

theorem merged_plane_supports (θ : Param) (ξ : Coordinates) (T : Vector →ₗ[ℝ] Extended E)
    (hT : ∀ u v, Inner.inner ℝ (T u) (T v)=HighNeighborhood.inner ξ u v)
    (n : ℕ) (z g : Fin n → E) (d : Fin n → ℝ)
    (hr : ∀ r ∈ mergedRows θ T n z g d, 0 ≤ r.2)
    (u : Vector) (i : Fin 8)
    (hn : 0 ≤ θ 15*HighNeighborhood.inner ξ (gradient θ i) u)
    (hnew : ∀ j, θ 15*HighNeighborhood.inner ξ (gradient θ j) u ≤
      θ 15*HighNeighborhood.inner ξ (gradient θ i) u)
    (hold : ∀ j, Inner.inner ℝ (embedOld (g j)) (T u)-
      (Inner.inner ℝ (g j) (z j)-d j) ≤ θ 15*HighNeighborhood.inner ξ (gradient θ i) u) :
    Moreau.Supports (Moreau.planeEpigraph (mergedRows θ T n z g d) hr)
      (T u) (θ 15*HighNeighborhood.inner ξ (gradient θ i) u) (θ 15 • T (gradient θ i)) := by
  apply Moreau.active_plane_supports _ hr _ _ _ hn
  · have he : Inner.inner ℝ (θ 15 • T (gradient θ i)) (T u)-
        θ 15*HighNeighborhood.inner ξ (gradient θ i) u=0 := by rw [real_inner_smul_left,hT,sub_self]
    rw [he]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro r h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      simpa only [real_inner_smul_left,hT,sub_zero] using hnew j
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact hold j

theorem endpoint_old_height_nonpositive (θ : Param) (ξ : Coordinates)
    (hf : FiniteConditions θ ξ) (hμ : 0 ≤ θ 15) (i : Fin 8) (e : Fin 2) :
    HighNeighborhood.inner ξ HighNeighborhood.Y (endpoint θ i e) ≤ 0 := by
  have h := (hf.2.2.2.2 hμ).1 i e 9
  change 0 ≤ -HighNeighborhood.inner ξ HighNeighborhood.Y (endpoint θ i e) at h
  linarith

/-- The new endpoint planes and all old suffix planes fit in a single finite
convex potential in an extension of the old space. The cross inequalities are
proved from the old interface bounds and the actual new Gram conditions. -/
theorem aligned_endpoint_suffix_supports (θ : Param) (ξ : Coordinates)
    (hf : FiniteConditions θ ξ) (hμ : 0 ≤ θ 15)
    (Yold : E) (hY : Inner.inner ℝ Yold Yold=1)
    (n : ℕ) (z g : Fin n → E) (d : Fin n → ℝ) (c : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, d i ≤ Inner.inner ℝ (g i) (z i))
    (hi : ∀ i j, d i+Inner.inner ℝ (g i) (z j-z i) ≤ d j)
    (hgz : ∀ i, 0 ≤ Inner.inner ℝ Yold (g i))
    (hzz : ∀ i, 0 ≤ Inner.inner ℝ Yold (z i))
    (hheight : ∀ i, c*Inner.inner ℝ Yold (z i) ≤ d i)
    (hslope : ∀ i : Fin 8, θ 15*HighNeighborhood.inner ξ HighNeighborhood.Y (gradient θ i) ≤ c) :
    ∃ T : Vector →ₗ[ℝ] Extended E, ∃ rows : List (Extended E × ℝ),
    ∃ hrows : ∀ r ∈ rows, 0 ≤ r.2,
      T HighNeighborhood.Y=embedOld Yold ∧
      (∀ u v, Inner.inner ℝ (T u) (T v)=HighNeighborhood.inner ξ u v) ∧
      (∀ u v, Inner.inner ℝ (T u) (embedOld v)=
        HighNeighborhood.inner ξ HighNeighborhood.Y u*Inner.inner ℝ Yold v) ∧
      rows=mergedRows θ T n z g d ∧
      (∀ (i : Fin 8) (e : Fin 2), Moreau.Supports (Moreau.planeEpigraph rows hrows)
        (T (endpoint θ i e)) (θ 15*HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e))
        (θ 15 • T (gradient θ i))) ∧
      (∀ i, Moreau.Supports (Moreau.planeEpigraph rows hrows) (embedOld (z i)) (d i) (embedOld (g i))) ∧
      (∀ v : E, Inner.inner ℝ (T (position θ 0)) (embedOld v)=0) := by
  obtain ⟨T,hTY,hT,hcross⟩ := aligned_realization 8 (gramOf ξ) hf.2.1
    HighNeighborhood.Y hf.1.2.2.1 Yold hY
  let newRows : List (Extended E × ℝ) := List.ofFn (fun i : Fin 8 => (θ 15 • T (gradient θ i),0))
  let oldRows : List (Extended E × ℝ) := List.ofFn (fun i : Fin n =>
    (embedOld (g i),Inner.inner ℝ (g i) (z i)-d i))
  let rows := newRows++oldRows
  have hr : ∀ r ∈ rows, 0 ≤ r.2 := by
    intro r h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact le_rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact sub_nonneg.mpr (hc i)
  have hTN (u v : Vector) : Inner.inner ℝ (T u) (T v)=HighNeighborhood.inner ξ u v := hT u v
  have hTO (u : Vector) (v : E) : Inner.inner ℝ (T u) (embedOld v)=
      HighNeighborhood.inner ξ HighNeighborhood.Y u*Inner.inner ℝ Yold v := hcross u v
  refine ⟨T,rows,hr,hTY,hTN,hTO,rfl,?_,?_,?_⟩
  · intro i e
    apply Moreau.active_plane_supports rows hr
    · exact mul_nonneg hμ (endpoint_plane_nonnegative θ ξ hf hμ i e)
    · have he : Inner.inner ℝ (θ 15 • T (gradient θ i)) (T (endpoint θ i e))-
          θ 15*HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e)=0 := by
        rw [real_inner_smul_left,hTN,sub_self]
      rw [he]
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro r h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
        simp only [real_inner_smul_left,hTN,sub_zero]
        exact mul_le_mul_of_nonneg_left (endpoint_plane_dominates θ ξ hf hμ i j e) hμ
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
        change Inner.inner ℝ (embedOld (g j)) (T (endpoint θ i e))-
          (Inner.inner ℝ (g j) (z j)-d j) ≤ _
        rw [real_inner_comm (T (endpoint θ i e)) (embedOld (g j)),hTO]
        have ha := mul_nonpos_of_nonpos_of_nonneg
          (endpoint_old_height_nonpositive θ ξ hf hμ i e) (hgz j)
        have hb := mul_nonneg hμ (endpoint_plane_nonnegative θ ξ hf hμ i e)
        linarith [hc j]
  · intro i
    apply Moreau.active_plane_supports rows hr _ _ _ (hd i)
    · rw [embedOld_inner]
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro r h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
        simp only [real_inner_smul_left,hTO,sub_zero]
        have hh := (mul_le_mul_of_nonneg_right (hslope j) (hzz i)).trans (hheight i)
        simpa only [mul_assoc] using hh
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
        simp only [embedOld_inner]
        have hh := hi j i
        simp only [_root_.inner_sub_right] at hh
        linarith
  · intro v
    rw [hTO,HighNeighborhood.inner_comm ξ HighNeighborhood.Y (position θ 0),hf.1.2.2.2,zero_mul]

end
end SilverAudit.HighInterpolation
