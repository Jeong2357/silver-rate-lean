-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WorstCaseBasics
import SilverAudit.TrajectoryRealization

namespace SilverAudit.Problem
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any compatible finite trajectory in any finite-dimensional real inner
product space is realized in an actual Euclidean space in the original problem. -/
theorem data_realized {n : ℕ} (D : Trajectory.Data E n) (hx : D.x 0 ≠ 0) :
    2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2 ∈ realizedErrors (List.ofFn D.steps) := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.x 0,hx⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hm' : Module.finrank ℝ E=m+1 := hm
  let U : E ≃ₗᵢ[ℝ] Space m := by
    unfold Space
    rw [← hm']
    exact (stdOrthonormalBasis ℝ E).repr
  let T := D.isometry U.toLinearIsometry
  let P := Moreau.planeEpigraph T.rows T.rows_nonnegative
  have hT0 : T.x 0 ≠ 0 := by
    change U (D.x 0) ≠ 0
    intro he
    exact hx (U.injective (by simpa only [map_zero] using he))
  have hlast := T.realization (Fin.last n)
  simp only [Fin.val_last] at hlast
  have htake : (List.ofFn T.steps).take n=List.ofFn D.steps := by
    change (List.ofFn D.steps).take n=List.ofFn D.steps
    rw [List.take_of_length_le (by simp)]
  rw [htake] at hlast
  refine ⟨m,Moreau.envelope P,Moreau.gradient P,T.x 0,0,
    ⟨Moreau.envelope_convex P,Moreau.envelope_hasGradientAt P,Moreau.gradient_lipschitz P⟩,
    ?_,hT0,?_⟩
  · intro x
    rw [Moreau.envelope_zero]
    exact Moreau.envelope_nonnegative P x
  · change 2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2=
      2*(Moreau.envelope P (SignedPhase.run (List.ofFn D.steps) (Moreau.gradient P) (T.x 0))-
        Moreau.envelope P 0)/‖T.x 0-0‖^2
    rw [Moreau.envelope_zero,sub_zero,sub_zero,hlast.1,hlast.2.2]
    change _=2*(D.d (Fin.last n)+‖U (D.g (Fin.last n))‖^2/2)/‖U (D.x 0)‖^2
    rw [U.norm_map,U.norm_map]

/-- A genuine envelope in any finite dimension supplies a lower bound for the
paper's exact worst-case definition. -/
theorem envelope_lower_bound (S : Moreau.Epigraph E) (n : ℕ) (steps : Fin n → ℝ) (x : E) (hx : x ≠ 0) :
    ENNReal.ofReal (2*Moreau.envelope S (SignedPhase.run (List.ofFn steps) (Moreau.gradient S) x)/‖x‖^2) ≤
      worstCase (List.ofFn steps) := by
  let D := Trajectory.actualData n steps S x
  have hD0 : D.x 0=x := Trajectory.orbit_zero n steps (Moreau.gradient S) x
  have hr := data_realized D (hD0 ▸ hx)
  have he : Moreau.envelope S (D.x (Fin.last n))=D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 := by
    change Moreau.objective (D.x (Fin.last n)) (Moreau.minimizingPair S (D.x (Fin.last n)))=_
    rfl
  have hxlast : D.x (Fin.last n)=SignedPhase.run (List.ofFn steps) (Moreau.gradient S) x :=
    Trajectory.orbit_last n steps (Moreau.gradient S) x
  rw [← he,hD0,hxlast] at hr
  exact realized_le_worstCase _ _ hr


theorem envelope_list_lower_bound (S : Moreau.Epigraph E) (h : List ℝ) (x : E) (hx : x ≠ 0) :
    ENNReal.ofReal (2*Moreau.envelope S (SignedPhase.run h (Moreau.gradient S) x)/‖x‖^2) ≤ worstCase h := by
  have hbound := envelope_lower_bound S h.length (fun i => h[i.val]) x hx
  simpa only [List.ofFn_getElem] using hbound

end
end SilverAudit.Problem
