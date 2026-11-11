-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CollarBellmanEstimate

namespace SilverAudit.Transport
open Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

structure CollarGeometry (T : ScheduleTree) (V Bad : Finset (List Bool))
    (U : ℕ → Finset (List Bool)) (B Λ η : ℝ) : Prop where
  monotone : Monotone U
  subset : ∀ j,U j ⊆ V
  eligible : ∀ v ∈ V,B<T.vertexValue v
  targets : ∀ j,Bad ⊆ U j
  join : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),v.dropLast ∈ U (j+1)
  bad_roots : ∀ j,∀ v ∈ forestRoots (U j),v ∈ Bad → v ∈ forestRoots V
  loss : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),
    (1/4:ℝ)*T.effectiveWeight B v ≤ T.effectiveWeight B v.dropLast-T.effectiveWeight B v
  good : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),
    ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η ∧ T.IsGood v B Λ η

theorem actual_transport_collar_geometry : ∃ δ ell : ℝ,0<δ ∧ Real.log Silver.rho<ell ∧
    ∀ (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r L τ0 : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ L → L ≤ τ0 →
    (∀ v ∈ A,T.IsJointGood v B Λ η) →
    let V := T.effectiveOpenBand B l r
    let Bad := transportExcluded T A B Λ η l r L
    let U := fun j : ℕ => collarSet V (bandDistance T V Bad B) (τ0+j*ell)
    CollarGeometry T V Bad U B Λ η := by
  obtain ⟨δj,ell,hδj,hell,hjoin⟩ := regular_collar_parent_enters
  obtain ⟨δg,hδg,hg⟩ := good_forest_edge_constants
  refine ⟨min δj δg,ell,lt_min hδj hδg,hell,?_⟩
  intro T A B Λ η l r L τ0 hT hB hΛ hη hηδ hL hτ0 hA
  dsimp only
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let distance := bandDistance T V Bad B
  let U := fun j : ℕ => collarSet V distance (τ0+j*ell)
  have hell0 : 0<ell := Silver.log_rho_positive.trans hell
  have hτ0pos : 0 ≤ τ0 := hL.trans hτ0
  have hτ : ∀ j : ℕ,0 ≤ τ0+j*ell := fun j => by positivity
  have hroots : forestRoots V ⊆ Bad := transportExcluded_roots T A B Λ η l r L
  have hBad : Bad ⊆ V := transportExcluded_subset T A B Λ η l r L
  have htargets : ∀ j,Bad ⊆ U j := by
    intro j v hv
    exact Finset.mem_filter.mpr ⟨hBad hv,by
      change bandDistance T V Bad B v ≤ τ0+j*ell
      rw [bandDistance_bad T V Bad B v hv]
      exact hτ j⟩
  have hsubset : ∀ j,U j ⊆ V := fun j => collarSet_subset _ _ _
  have hgood : ∀ v ∈ V\Bad,T.IsJointGood v B Λ η := outside_transport_good T A B Λ η l r L hA
  have hparentGood : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),
      ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η ∧ T.IsGood v B Λ η := by
    intro j v hv
    obtain ⟨hvU,hvBad,hvne,hpV,hpU⟩ := regularCollarRoots_parent V Bad (U j) (hsubset j) v hv
    have hpBad : v.dropLast ∉ Bad := fun h => hpU (htargets j h)
    have heq := List.dropLast_append_getLast hvne
    exact ⟨v.dropLast,v.getLast hvne,heq.symm,
      (hgood _ (Finset.mem_sdiff.mpr ⟨hpV,hpBad⟩)).1,
      (hgood _ (Finset.mem_sdiff.mpr ⟨hsubset j hvU,hvBad⟩)).1⟩
  refine {
    monotone := ?_
    subset := hsubset
    eligible := fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
    targets := htargets
    join := ?_
    bad_roots := ?_
    loss := ?_
    good := hparentGood
  }
  · intro i j hij
    apply collarSet_mono V distance
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hell0.le)
  · intro j v hv
    have hh := hjoin T V Bad B Λ η (τ0+j*ell) hB hΛ hη (hηδ.trans (min_le_left _ _))
      (hτ j) hroots (fun v hv => (hgood v hv).1) v hv
    have heq : τ0+(j+1:ℕ)*ell=τ0+j*ell+ell := by push_cast; ring
    simpa only [heq] using hh
  · intro j v hv hvBad
    apply bad_collar_root_is_band_root T V Bad B (τ0+j*ell) L hroots
      (hτ0.trans (le_add_of_nonneg_right (by positivity)))
      ?_ v hv hvBad
    intro w hw hwne hpV hpBad
    have hp : w.dropLast ∈ V\Bad := Finset.mem_sdiff.mpr ⟨hpV,hpBad⟩
    have heq := List.dropLast_append_getLast hwne
    have hh := outside_transport_child_gap T hT A B Λ η l r L (by linarith) hA
      w.dropLast hp (w.getLast hwne)
    rw [heq] at hh
    rw [abs_sub_comm,abs_of_nonneg hh.2.1]
    exact hh.2.2
  · intro j v hv
    obtain ⟨p,b,heq,hp,hvG⟩ := hparentGood j v hv
    have hh := (hg T p b B Λ η hB hΛ hη (hηδ.trans (min_le_right _ _)) hp (by rwa [← heq])).2.2
    rw [← heq] at hh
    have hpEq : v.dropLast=p := by rw [heq]; simp
    rwa [hpEq]

end
end SilverAudit.Transport
