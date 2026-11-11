-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DescentDisjoint

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

theorem two_scale_power_budget (c : ℝ) (hc : 0<c) : ∃ C : ℝ,0<C ∧
    ∀ S M E A : ℝ,0<S → 0 ≤ M → 0 ≤ E → 0 ≤ A →
      c*(S^nu-M^nu) ≤ E → (M<S/2 ∨ M^nu ≤ A) → S^nu ≤ C*(E+A) := by
  let q := (1/2:ℝ)^nu
  have hq : 0<q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q<1 := Real.rpow_lt_one (by norm_num) (by norm_num) nu_positive
  let d := c*(1-q)
  have hd : 0<d := mul_pos hc (by linarith)
  let C := d⁻¹+q⁻¹+1
  have hC : 0<C := by dsimp [C]; positivity
  have hdC : d⁻¹ ≤ C := by dsimp [C]; linarith [inv_pos.mpr hq]
  have hqC : q⁻¹ ≤ C := by dsimp [C]; linarith [inv_pos.mpr hd]
  refine ⟨C,hC,fun S M E A hS hM hE hA hpay hstop => ?_⟩
  have hid : (S/2)^nu=q*S^nu := by
    rw [show S/2=(1/2:ℝ)*S by ring,Real.mul_rpow (by norm_num) hS.le]
  by_cases hsmall : M<S/2
  · have hpow := Real.rpow_le_rpow hM hsmall.le nu_positive.le
    rw [hid] at hpow
    have hpay' : S^nu*d ≤ E := by dsimp only [d]; nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
    calc
      _ ≤ E/d := (le_div_iff₀ hd).mpr hpay'
      _ = d⁻¹*E := by ring
      _ ≤ C*E := mul_le_mul_of_nonneg_right hdC hE
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC.le
  · have hMA := hstop.resolve_left hsmall
    have hpow := Real.rpow_le_rpow (by linarith : 0 ≤ S/2) (le_of_not_gt hsmall) nu_positive.le
    rw [hid] at hpow
    have hpay' : S^nu*q ≤ A := by nlinarith
    calc
      _ ≤ A/q := (le_div_iff₀ hq).mpr hpay'
      _ = q⁻¹*A := by ring
      _ ≤ C*A := mul_le_mul_of_nonneg_right hqC hA
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC.le

/-- A delayed interval's initial power is charged to its descent excess
and, only when it is a threshold gap, to its terminal interval power. -/
theorem delayed_descent_budget : ∃ ε δ C : ℝ,0<ε ∧ ε ≤ 1/4 ∧ 0<δ ∧ 0<C ∧
    ∀ (T : ScheduleTree) (p d : List Bool) (B Λ θ η S : ℝ),
      2 ≤ B → 0 ≤ Λ → B ≤ θ → 0 ≤ η → η ≤ δ → 0<S →
      T.paddedMass p B Λ=S → MaxMassDescent T B Λ θ S p d →
      (∀ q ∈ descentVertices p d,T.vertexValue q-B ≤ ε*S) →
      (∀ q ∈ descentVertices p d,¬T.IsGood q B Λ η) ∧
      S^nu ≤ C*((∑ q ∈ descentVertices p d,T.splitExcess q B Λ)+
        if T.vertexValue (p++d) ≤ θ then (T.paddedMass (p++d) B Λ)^nu else 0) := by
  obtain ⟨ε,δ,c,hε,hε1,hδ,hc,hregion⟩ := small_pivot_region
  obtain ⟨C,hC,hbudget⟩ := two_scale_power_budget c hc
  refine ⟨ε,δ,C,hε,hε1,hδ,hC,fun T p d B Λ θ η S hB hΛ hBθ hη hηδ hS hstart hdesc hsmall => ?_⟩
  have hlocal : ∀ j : ℕ,j<d.length →
      ¬T.IsGood (p++d.take j) B Λ η ∧
      c*max ((T.paddedMass (p++d.take j) B Λ)^nu-
        (max (T.paddedMass ((p++d.take j)++[false]) B Λ)
          (T.paddedMass ((p++d.take j)++[true]) B Λ))^nu) 0 ≤ T.splitExcess (p++d.take j) B Λ := by
    intro j hj
    have hjmem : p++d.take j ∈ descentVertices p d := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    have hdata := hdesc.interior j hj
    exact hregion T (p++d.take j) B Λ η S hB hΛ hη hηδ hS (hBθ.trans_lt hdata.1) hdata.2.1 (hsmall _ hjmem)
  have hbad : ∀ q ∈ descentVertices p d,¬T.IsGood q B Λ η := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact (hlocal j (Finset.mem_range.mp hj)).1
  refine ⟨hbad,?_⟩
  have hpay := hdesc.energy c hc.le (fun j hj => (hlocal j hj).2)
  rw [hstart] at hpay
  have hnonneg : 0 ≤ ∑ q ∈ descentVertices p d,T.splitExcess q B Λ := by
    apply Finset.sum_nonneg
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact T.splitExcess_nonneg _ B Λ hB hΛ (hBθ.trans_lt (hdesc.interior j (Finset.mem_range.mp hj)).1)
  let M := T.paddedMass (p++d) B Λ
  let A := if T.vertexValue (p++d) ≤ θ then M^nu else 0
  have hM : 0 ≤ M := by
    dsimp [M,ScheduleTree.paddedMass]
    linarith [prefixMax_nonneg (T.descend (p++d)).schedule,terminalPathPadding_nonneg (p++d) Λ hΛ]
  have hA : 0 ≤ A := by dsimp only [A]; split_ifs <;> positivity
  have hstop : M<S/2 ∨ M^nu ≤ A := by
    rcases hdesc.endpoint with hg | hm
    · right
      dsimp only [A]
      rw [if_pos hg]
    · exact Or.inl hm
  exact hbudget S M _ A hS hM hnonneg hA hpay hstop

end
end SilverAudit.Bands
