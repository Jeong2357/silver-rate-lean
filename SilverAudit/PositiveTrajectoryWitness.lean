-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningLemma

namespace SilverAudit.Tiles
open Trajectory
noncomputable section
set_option maxHeartbeats 5000000

/-- An actual finite-dimensional compatible trajectory, with the positive
source interface needed to prepend another shallow/complete pair. -/
def PositiveWitness (h : List ℝ) (lower : ℝ) : Prop :=
  ∃ m n : ℕ,∃ D : Data (Problem.Space m) n,List.ofFn D.steps=h ∧ D.x 0 ≠ 0 ∧
    (∀ i,0 ≤ inner ℝ (D.x 0) (D.z i)) ∧ (∀ i,0 ≤ inner ℝ (D.x 0) (D.g i)) ∧
    lower ≤ 2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2

theorem positiveWitness_of_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (D : Data E n) (lower : ℝ) (hx : D.x 0 ≠ 0)
    (hz : ∀ i,0 ≤ inner ℝ (D.x 0) (D.z i)) (hg : ∀ i,0 ≤ inner ℝ (D.x 0) (D.g i))
    (hcost : lower ≤ 2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2) :
    PositiveWitness (List.ofFn D.steps) lower := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.x 0,hx⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hm' : Module.finrank ℝ E=m+1 := hm
  let U : E ≃ₗᵢ[ℝ] Problem.Space m := by
    unfold Problem.Space
    rw [← hm']
    exact (stdOrthonormalBasis ℝ E).repr
  let Q := D.isometry U.toLinearIsometry
  refine ⟨m,n,Q,rfl,?_,?_,?_,?_⟩
  · change U (D.x 0) ≠ 0
    exact fun he => hx (U.injective (by simpa only [map_zero] using he))
  · intro i
    change 0 ≤ inner ℝ (U (D.x 0)) (U (D.z i))
    rw [U.inner_map_map]
    exact hz i
  · intro i
    change 0 ≤ inner ℝ (U (D.x 0)) (U (D.g i))
    rw [U.inner_map_map]
    exact hg i
  · change lower ≤ 2*(D.d (Fin.last n)+‖U (D.g (Fin.last n))‖^2/2)/‖U (D.x 0)‖^2
    simpa only [U.norm_map] using hcost

theorem PositiveWitness.mono {h : List ℝ} {a b : ℝ} (hw : PositiveWitness h a) (hab : b ≤ a) :
    PositiveWitness h b := by
  obtain ⟨m,n,D,hsteps,hx,hz,hg,hcost⟩ := hw
  exact ⟨m,n,D,hsteps,hx,hz,hg,hab.trans hcost⟩

theorem PositiveWitness.worstCase {h : List ℝ} {a : ℝ} (hw : PositiveWitness h a) :
    ENNReal.ofReal a ≤ Problem.worstCase h := by
  obtain ⟨m,n,D,hsteps,hx,hz,hg,hcost⟩ := hw
  rw [← hsteps]
  exact (ENNReal.ofReal_le_ofReal hcost).trans
    (Problem.realized_le_worstCase _ _ (Problem.data_realized D hx))

theorem huber_positiveWitness (h : List ℝ) :
    PositiveWitness h (1/(1+2*SignedIntervals.prefixMax h)) := by
  let F := EuclideanSpace ℝ (Fin 0)
  let steps : Fin h.length → ℝ := fun i => h[i.val]
  let D := Huber.suffixData (F := F) h.length steps
  have hs : List.ofFn D.steps=h := List.ofFn_getElem
  have hnorm : ‖D.x 0‖^2=1 := by
    rw [Huber.suffix_source,← real_inner_self_eq_norm_sq,Huber.axis_inner]
  have hx : D.x 0 ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_pow (by decide)] at hnorm
    norm_num at hnorm
  have hz : ∀ i,0 ≤ inner ℝ (D.x 0) (D.z i) := by
    intro i
    rw [Huber.suffix_source]
    change 0 ≤ inner ℝ (WithLp.toLp 2 (1,(0:F))) (D.z i)
    simpa using (Huber.suffix_positive (F := F) h.length steps i).1
  have hg : ∀ i,0 ≤ inner ℝ (D.x 0) (D.g i) := by
    intro i
    rw [Huber.suffix_source]
    change 0 ≤ inner ℝ (WithLp.toLp 2 (1,(0:F))) (D.g i)
    simpa using (Huber.suffix_positive (F := F) h.length steps i).2
  have hc : 1/(1+2*SignedIntervals.prefixMax h) ≤
      2*(D.d (Fin.last h.length)+‖D.g (Fin.last h.length)‖^2/2)/‖D.x 0‖^2 := by
    rw [hnorm,div_one]
    have hh := Huber.suffix_final_lower (F := F) h.length steps
    simpa only [Huber.slope,show List.ofFn steps=h from List.ofFn_getElem,one_div] using hh
  have hw := positiveWitness_of_data D (1/(1+2*SignedIntervals.prefixMax h)) hx hz hg hc
  simpa only [hs] using hw

end
end SilverAudit.Tiles
