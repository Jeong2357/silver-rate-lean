-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowLemma

namespace SilverAudit.Shallow
open Set Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 3400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The output of shallow_lemma is realized by an explicit convex
1-smooth function, with minimum zero at zero and the literal source
interface at every actual original signed GD query. -/
theorem smooth_source_realization {n : ℕ} (R : Trajectory.Data E n) (H : ℝ) (hsource : Trajectory.SourceBounds R H) :
    let ψ := Moreau.planeMaximum R.rows
    let P := Moreau.planeEpigraph R.rows R.rows_nonnegative
    Continuous ψ ∧ ConvexOn ℝ univ ψ ∧ ψ 0=0 ∧ (∀ x,0 ≤ ψ x) ∧
      ConvexOn ℝ univ (Moreau.envelope P) ∧
      (∀ x,HasGradientAt (Moreau.envelope P) (Moreau.gradient P x) x) ∧
      (∀ x y,‖Moreau.gradient P x-Moreau.gradient P y‖ ≤ ‖x-y‖) ∧
      Moreau.envelope P 0=0 ∧ (∀ x,0 ≤ Moreau.envelope P x) ∧
      ∀ i : Fin (n+1),SignedPhase.run ((List.ofFn R.steps).take i.val) (Moreau.gradient P) (R.x 0)=R.x i ∧
        Moreau.gradient P (R.x i)=R.g i ∧ Moreau.envelope P (R.x i)=R.d i+‖R.g i‖^2/2 ∧
        SourceInterface R.rows (R.x 0) H (R.z i) (R.g i) := by
  dsimp only
  let P := Moreau.planeEpigraph R.rows R.rows_nonnegative
  refine ⟨Moreau.planeMaximum_continuous _,Moreau.planeMaximum_convex _,Moreau.planeMaximum_zero _ R.rows_nonnegative,
    Moreau.planeMaximum_nonnegative _,Moreau.envelope_convex P,Moreau.envelope_hasGradientAt P,Moreau.gradient_lipschitz P,
    Moreau.envelope_zero P,Moreau.envelope_nonnegative P,fun i => ?_⟩
  obtain ⟨htrace,hgrad,hvalue⟩ := R.realization i
  have hp := Moreau.plane_value_of_supports R.rows R.rows_nonnegative (R.z i) (R.g i) (R.d i) (R.rows_support i)
  refine ⟨htrace,hgrad,hvalue,?_⟩
  unfold SourceInterface
  rw [hp]
  exact hsource i

theorem shallow_height_positive (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hL : T.IsGood (p++[false]) B Λ η) :
    0<T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false]) :=
  add_pos (intervalMass_positive T _) (T.record_virtual_split _ B Λ η hB hΛ hη hL).1

end
end SilverAudit.Shallow
