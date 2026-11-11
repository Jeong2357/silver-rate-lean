-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SuffixPreservation
import SilverAudit.FiniteOrbit

namespace SilverAudit.Trajectory
open SignedPhase
noncomputable section
set_option maxHeartbeats 5000000
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

/-- Exact retained suffix data for an actual finite-plane trajectory,
derived from its original trace, gradients and function values. -/
theorem actualData_preserves_suffix {n : ℕ} (D : Data E n) (front : List ℝ)
    (P : Moreau.Epigraph F) (X : F) (U : E →ₗᵢ[ℝ] F)
    (htrace : ∀ i : Fin (n+1),run (front++(List.ofFn D.steps).take i.val) (Moreau.gradient P) X=U (D.x i))
    (hgrad : ∀ i,Moreau.gradient P (U (D.x i))=U (D.g i))
    (hvalue : ∀ i,Moreau.envelope P (U (D.x i))=D.d i+‖D.g i‖^2/2) :
    let h := front++List.ofFn D.steps
    PreservesSuffix (actualData h.length (fun i => h[i.val]) P X) D := by
  dsimp only
  let h := front++List.ofFn D.steps
  let steps : Fin h.length → ℝ := fun i => h[i.val]
  let R := actualData h.length steps P X
  have hlen : front.length+n=h.length := by simp only [h,List.length_append,List.length_ofFn]
  refine ⟨U,front.length,hlen,?_⟩
  intro i
  let j := suffixIndex front.length hlen i
  have htake : h.take j.val=front++(List.ofFn D.steps).take i.val := by
    change (front++List.ofFn D.steps).take (front.length+i.val)=_
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hx : R.x j=U (D.x i) := by
    change orbit h.length steps (Moreau.gradient P) X j=_
    unfold orbit
    have hs : List.ofFn steps=h := List.ofFn_getElem
    rw [hs,htake]
    exact htrace i
  have hg : R.g j=U (D.g i) := by
    change Moreau.gradient P (R.x j)=_
    rw [hx]
    exact hgrad i
  have he : R.d j+‖R.g j‖^2/2=D.d i+‖D.g i‖^2/2 := by
    change Moreau.envelope P (R.x j)=_
    rw [hx]
    exact hvalue i
  rw [hg,U.norm_map] at he
  have hd : R.d j=D.d i := by linarith only [he]
  have hz : R.z j=U (D.z i) := by
    apply add_right_cancel (b := U (D.g i))
    calc
      R.z j+U (D.g i)=R.x j := by rw [← hg]; exact (R.split j).symm
      _ = U (D.x i) := hx
      _ = U (D.z i)+U (D.g i) := by rw [D.split i,U.map_add]
  exact ⟨hx,hz,hg,hd⟩

end
end SilverAudit.Trajectory
