-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueHeight

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000

structure FirstBounds (B : ArcBlock) (ell D c Z : ℝ) : Prop where
  floor_nonpositive : ell ≤ 0
  denominator_positive : 0 < D
  coefficient_nonnegative : 0 ≤ c
  offset_nonnegative : 0 ≤ Z
  checkpoint_zero : (B.data.x (Fin.last B.n)) 0=0
  query_floor : ∀ t : Fin B.n, ell ≤ (B.data.z t.castSucc) 1
  zero_first : ∀ y, ell ≤ y → B.ψ (Arc.vec 0 y)=0
  height : ∀ t : Fin B.n, D⁻¹*max ((B.data.z t.castSucc) 0-Z) 0 ≤ B.data.d t.castSucc
  gradient : ∀ t : Fin B.n, 0 ≤ (B.data.g t.castSucc) 0 ∧ (B.data.g t.castSucc) 0 ≤ c/D

theorem localBlock_firstBounds (ε : ℝ) (hε : 0 < ε) (n : ℕ) (steps : Fin n → ℝ)
    (b D X₀ W₀ W c : ℝ) (A : Arc.LocalWitness ε n steps b D X₀ W₀ W c)
    (hD : 0 < D) (hb : 1 < b) (hW₀ : 0 ≤ W₀) (hW : W₀ ≤ W) (hc : 0 ≤ c)
    (hsmall : W ≤ (b-1)*ε^2) (hden : D=X₀+(b-1)*ε) :
    FirstBounds (localBlock ε n steps b D X₀ W₀ W c A hD hb hW₀)
      (-(W-W₀)/D) D c ((b-1)*ε/D) := by
  obtain ⟨hfinal,hfloor,hzero,hquery⟩ := A.special hsmall hden
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le,hD,hc,
    div_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) hε.le) hD.le,hfinal,hfloor,hzero,?_,?_⟩
  · intro t
    have h := (hquery t).1
    have he := Moreau.plane_value_of_supports A.rows A.offsets _ _ _ (A.supported t.castSucc)
    exact he ▸ h
  · exact fun t => (hquery t).2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

def SourceInterface (S : Moreau.Epigraph (Space k F)) (D c Z : ℝ) (x : Space k F) : Prop :=
  0 ≤ (Moreau.proximal S x).ofLp.1 0 ∧
  D⁻¹*max ((Moreau.proximal S x).ofLp.1 0-Z) 0 ≤ (Moreau.minimizingPair S x).2 ∧
  0 ≤ (Moreau.gradient S x).ofLp.1 0 ∧ (Moreau.gradient S x).ofLp.1 0 ≤ c/D

namespace Chain

theorem frozen_run (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (hA : C.A 0=1) (hB : C.B 0=0)
    (hzero : ∀ y, ell ≤ y → C.ψ ⟨0,by omega⟩ (Arc.vec 0 y)=0)
    (h : List ℝ) (x : Space k F) (hx : x.ofLp.1 0=0) :
    (SignedPhase.run h (Moreau.gradient (C.epigraph hk ell hell)) x).ofLp.1 0=0 := by
  induction h generalizing x with
  | nil => exact hx
  | cons a h ih =>
    change (SignedPhase.run h _ (x-a • Moreau.gradient (C.epigraph hk ell hell) x)).ofLp.1 0=0
    apply ih
    have hg := (C.first_coordinate_frozen hk ell hell hA hB hzero x hx).2
    change x.ofLp.1 0-a*(Moreau.gradient (C.epigraph hk ell hell) x).ofLp.1 0=0
    rw [hx,hg,mul_zero,sub_self]

theorem zero_source_interface (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (hA : C.A 0=1) (hB : C.B 0=0)
    (hzero : ∀ y, ell ≤ y → C.ψ ⟨0,by omega⟩ (Arc.vec 0 y)=0)
    (D c Z : ℝ) (hD : 0 < D) (hc : 0 ≤ c) (hZ : 0 ≤ Z)
    (x : Space k F) (hx : x.ofLp.1 0=0) : SourceInterface (C.epigraph hk ell hell) D c Z x := by
  obtain ⟨hz,hg⟩ := C.first_coordinate_frozen hk ell hell hA hB hzero x hx
  unfold SourceInterface
  rw [hz,hg,zero_sub,max_eq_right (neg_nonpos.mpr hZ),mul_zero]
  exact ⟨le_rfl,(C.epigraph hk ell hell).nonnegative _ (Moreau.minimizingPair_mem _ _),le_rfl,div_nonneg hc hD.le⟩

/-- Every query, including all queries after the first checkpoint and any
signed continuation, obeys the original frozen-height interface. -/
theorem first_block_interface (hk : 1 ≤ k) (ell D c Z : ℝ) (B : ArcBlock)
    (hbounds : FirstBounds B ell D c Z) (hA : C.A 0=1) (hB : C.B 0=0)
    (hψ : C.ψ ⟨0,by omega⟩=B.ψ) (hτ : C.τ ⟨0,by omega⟩=B.τ) :
    ∀ rest : List ℝ, ∀ t : ℕ,
      SourceInterface (C.epigraph hk ell hbounds.floor_nonpositive) D c Z
        (SignedPhase.run ((List.ofFn B.data.steps++rest).take t)
          (Moreau.gradient (C.epigraph hk ell hbounds.floor_nonpositive)) (chainBasis k 0)) := by
  let i : Fin k := ⟨0,by omega⟩
  have hi : i.castSucc=(0 : Fin (k+1)) := Fin.ext rfl
  have hAz : C.A i.castSucc=1 := hi ▸ hA
  have hBz : C.B i.castSucc=0 := hi ▸ hB
  have hsource := start_initial C hk hA hB
  have halign := C.active_orbit hk ell hbounds.floor_nonpositive i B.n B.data
    (fun t => by rw [hψ]; exact ⟨B.value t.castSucc,B.support t.castSucc⟩)
    (by rw [hτ]; exact B.region)
    (fun t _ => by rw [hAz,one_mul]; exact hbounds.query_floor t) (chainBasis k 0)
    (by rw [B.initial]; exact start_pair C i _ hsource)
    (fun j hj => hsource.2.1 j (by change 0 < j.val; omega)) hsource.2.2
  have hfinal : (SignedPhase.run (List.ofFn B.data.steps)
      (Moreau.gradient (C.epigraph hk ell hbounds.floor_nonpositive)) (chainBasis (F := F) k 0)).ofLp.1 0=0 := by
    have h := (halign (Fin.last B.n)).1
    rw [Trajectory.orbit_last,hAz,hBz,one_smul] at h
    have hz := congrArg (fun v : Arc.Plane => v 0) h
    change (SignedPhase.run (List.ofFn B.data.steps) (Moreau.gradient (C.epigraph hk ell hbounds.floor_nonpositive)) (chainBasis (F := F) k 0)).ofLp.1 0=0+(B.data.x (Fin.last B.n)) 0 at hz
    rw [hbounds.checkpoint_zero,add_zero] at hz
    exact hz
  intro rest t
  by_cases ht : t < B.n
  · have hx := halign ⟨t,by omega⟩
    have hp := hx.1
    rw [hAz,hBz,one_smul] at hp
    have hvec : Arc.vec 0 0=0 := by ext j; fin_cases j <;> simp [Arc.vec]
    rw [hvec,zero_add,B.data.split] at hp
    rw [List.take_append_of_le_length (by simp; omega)]
    apply C.first_query_interface hk ell hbounds.floor_nonpositive hA hB D c Z
      (B.data.z ⟨t,by omega⟩) (B.data.g ⟨t,by omega⟩) (B.data.d ⟨t,by omega⟩)
      (by rw [hψ]; exact B.value _) (by rw [hψ]; exact B.support _) (B.region ⟨t,ht⟩).1
      (by rw [hτ]; exact (B.region ⟨t,ht⟩).2) (hbounds.query_floor ⟨t,ht⟩)
      (hbounds.height ⟨t,ht⟩) (hbounds.gradient ⟨t,ht⟩) _ hp hx.2.1 hx.2.2
  · rw [List.take_append,List.take_of_length_le (by simp; omega),SignedPhase.run_append]
    apply C.zero_source_interface hk ell hbounds.floor_nonpositive hA hB
      (by rw [hψ]; exact hbounds.zero_first) D c Z hbounds.denominator_positive hbounds.coefficient_nonnegative hbounds.offset_nonnegative
    exact C.frozen_run hk ell hbounds.floor_nonpositive hA hB (by rw [hψ]; exact hbounds.zero_first) _ _ hfinal

end Chain
end
end SilverAudit.Glue
