-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualMaskVariation

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 9000000

theorem masked_sum_le_supported {α : Type*} [DecidableEq α] (V S : Finset α) (H f : α → ℝ)
    (hH : ∀ v ∈ V,0 ≤ H v ∧ H v ≤ 1) (hsupport : ∀ v ∈ V,0<H v → v ∈ S)
    (hf : ∀ v ∈ S,0 ≤ f v) : (∑ v ∈ V,H v*f v) ≤ ∑ v ∈ S,f v := by
  classical
  let R := V.filter (fun v => 0<H v)
  have hRV : R ⊆ V := Finset.filter_subset _ _
  have hRS : R ⊆ S := fun v hv => hsupport v (hRV hv) (Finset.mem_filter.mp hv).2
  have heq : (∑ v ∈ V,H v*f v)=∑ v ∈ R,H v*f v := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hp : 0<H v
    · simp only [if_pos hp]
    · have hz : H v=0 := le_antisymm (le_of_not_gt hp) (hH v hv).1
      simp [hz]
  rw [heq]
  exact (Finset.sum_le_sum (fun v hv => by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH v (hRV hv)).2 (hf v (hRS hv)))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hRS (fun v hv hn => hf v hv))

theorem finite_masked_power_transfer {α : Type*} (V : Finset α) (w Δ g G H e : α → ℝ)
    (Cf M E : ℝ) (hCf : 0 ≤ Cf) (hH : ∀ v ∈ V,0 ≤ H v ∧ H v ≤ 1)
    (hAll : ∀ v ∈ V,Δ v ≤ Cf*w v*g v)
    (hGood : ∀ v ∈ V,0<H v → Δ v ≤ Cf*w v*G v+e v)
    (hMarked : (∑ v ∈ V,(1-H v)*w v*g v) ≤ M)
    (hError : (∑ v ∈ V,H v*e v) ≤ E) :
    (∑ v ∈ V,Δ v) ≤ Cf*(∑ v ∈ V,w v*H v*G v)+Cf*M+E := by
  classical
  have hpoint : ∀ v ∈ V,Δ v ≤ Cf*((1-H v)*w v*g v)+Cf*(w v*H v*G v)+H v*e v := by
    intro v hv
    have hfirst := mul_le_mul_of_nonneg_left (hAll v hv) (sub_nonneg.mpr (hH v hv).2)
    have hsecond : H v*Δ v ≤ Cf*(w v*H v*G v)+H v*e v := by
      by_cases hp : 0<H v
      · have hh := mul_le_mul_of_nonneg_left (hGood v hv hp) (hH v hv).1
        nlinarith only [hh]
      · have hz : H v=0 := le_antisymm (le_of_not_gt hp) (hH v hv).1
        simp only [hz,mul_zero,zero_mul,zero_add,le_refl]
    nlinarith only [hfirst,hsecond]
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hMarkedCf := mul_le_mul_of_nonneg_left hMarked hCf
  linarith only [hs,hMarkedCf,hError]

theorem actual_split_drop_le_gain (T : ScheduleTree) (B Λ : ℝ) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ)
    (v : List Bool) (hv : B<T.vertexValue v) :
    T.splitDrop v B Λ ≤ Silver.coefficient*T.effectiveWeight B v*T.splitGain v B Λ := by
  have hExcess := T.splitExcess_nonneg v B Λ hB hΛ hv
  have hid : T.splitExcess v B Λ=
      Silver.coefficient*T.effectiveWeight B v*T.splitGain v B Λ-T.splitDrop v B Λ := by
    unfold ScheduleTree.splitExcess Silver.excess ScheduleTree.effectiveWeight ScheduleTree.splitDrop ScheduleTree.splitGain
    rw [max_eq_left (sub_nonneg.mpr hv.le)]
    ring
  rw [hid] at hExcess
  linarith only [hExcess]

end
end SilverAudit.Transport
