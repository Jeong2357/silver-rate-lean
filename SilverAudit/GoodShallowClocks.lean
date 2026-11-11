-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowClockNeighborhood

namespace SilverAudit.Shallow
open Silver Bands
noncomputable section
set_option maxHeartbeats 4800000

theorem positive_product_perturbation (x y x0 y0 A B η : ℝ)
    (hy : 0 ≤ y) (hx0 : 0 ≤ x0) (hy0 : 0 ≤ y0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hx : |x-x0| ≤ A*η) (hyclose : |y-y0| ≤ B*η) :
    |x*y-x0*y0| ≤ (A*(y0+B)+x0*B)*η := by
  have hyupper : y ≤ y0+B := by nlinarith only [(abs_le.mp hyclose).2,mul_le_mul_of_nonneg_left hη1 hB]
  have heq : x*y-x0*y0=(x-x0)*y+x0*(y-y0) := by ring
  rw [heq]
  have htriangle := abs_add_le ((x-x0)*y) (x0*(y-y0))
  rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hx0] at htriangle
  have h1 := mul_le_mul_of_nonneg_right hx hy
  have h2 := mul_le_mul_of_nonneg_left hyclose hx0
  have h3 := mul_le_mul_of_nonneg_left hyupper (mul_nonneg hA hη)
  nlinarith only [htriangle,h1,h2,h3]

def actualClocks (T : ScheduleTree) (p : List Bool) (B : ℝ) : ClockParam :=
  let t := T.vertexValue p-B
  ![T.intervalMass ((p++[false])++[false])/t,
    T.virtualPivot (p++[false])/t,
    T.intervalMass ((p++[false])++[true])/t,
    T.virtualPivot p/t,
    T.intervalMass ((p++[true])++[false])/t,
    T.intervalMass p/t]

/-- Three actual good pivots place all shallow clocks in a common silver
box, with an explicit uniform O(eta) error once the relative padding is
at most eta. No reference-clock hypothesis is supplied. -/
theorem actual_good_shallow_clocks : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
      terminalPathPadding p Λ=0 →
      B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
      B/(T.vertexValue (p++[true])-B) ≤ η →
      ∀ i : Fin 6,|actualClocks T p B i-reference i| ≤ C*η := by
  obtain ⟨E,hE,δe,hδe,hedges⟩ := cartesian_good_edges
  let q := rho⁻¹
  let A := 2*rho+1
  let M := A*(q+E)+rho*E
  let V := 2*(q+E)+E
  let C := M+V+goodMassConstant+4
  let δ := min δe (1/2)
  have hq : 0<q := inv_pos.mpr rho_positive
  have hA : 0<A := by dsimp [A]; nlinarith [rho_positive]
  have hM : 0<M := add_pos (mul_pos hA (add_pos hq hE)) (mul_pos rho_positive hE)
  have hV : 0<V := by dsimp [V]; positivity
  have hC : 0<C := by dsimp [C]; linarith [goodMassConstant_positive]
  have hMC : M ≤ C := by dsimp [C]; linarith [goodMassConstant_positive]
  have hVC : V ≤ C := by dsimp [C]; linarith [goodMassConstant_positive]
  have h2C : 2 ≤ C := by dsimp [C]; linarith [goodMassConstant_positive]
  have hGC : goodMassConstant+1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,δ,hC,lt_min hδe (by norm_num),min_le_right _ _,fun T p B Λ η hB hΛ hη hηδ hp hL hR hterm hpad hpadL hpadR => ?_⟩
  have hηe := hηδ.trans (min_le_left _ _)
  have hηhalf : η ≤ 1/2 := hηδ.trans (min_le_right _ _)
  have hη1 : η ≤ 1 := by linarith
  let t := T.vertexValue p-B
  let tL := T.vertexValue (p++[false])-B
  let tR := T.vertexValue (p++[true])-B
  have ht : 0<t := sub_pos.mpr hp.1
  have htL : 0<tL := sub_pos.mpr hL.1
  have htR : 0<tR := sub_pos.mpr hR.1
  have hscaleL : |tL/t-q| ≤ E*η := (hedges T p false B Λ η hB hΛ hη hηe hp hL).1
  have hscaleR : |tR/t-q| ≤ E*η := (hedges T p true B Λ η hB hΛ hη hηe hp hR).1
  have hroot := good_virtual_mass_ratios T p B Λ η hB hΛ hη hηhalf hp hterm
  have hleft := good_virtual_mass_ratios T (p++[false]) B Λ η hB hΛ hη hηhalf hL (terminalPathPadding_left p Λ)
  have hright := good_virtual_mass_ratios T (p++[true]) B Λ η hB hΛ hη hηhalf hR
    (by rw [terminalPathPadding_right,hterm])
  have hgrandL : ∀ b : Bool,|T.intervalMass ((p++[false])++[b])/t-1| ≤ M*η := by
    intro b
    have hm : |T.intervalMass ((p++[false])++[b])/tL-rho| ≤ A*η := by
      have hh := hleft.1 b
      dsimp only [A]
      linarith only [hh,hpadL]
    have hh := positive_product_perturbation _ (tL/t) rho q A E η (div_nonneg htL.le ht.le)
      rho_positive.le hq.le hA.le hE.le hη hη1 hm hscaleL
    have heq : (T.intervalMass ((p++[false])++[b])/tL)*(tL/t)=T.intervalMass ((p++[false])++[b])/t := by
      field_simp <;> ring
    rw [heq,mul_inv_cancel₀ rho_positive.ne'] at hh
    exact hh
  have hgrandR : |T.intervalMass ((p++[true])++[false])/t-1| ≤ M*η := by
    have hm : |T.intervalMass ((p++[true])++[false])/tR-rho| ≤ A*η := by
      have hh := hright.1 false
      dsimp only [A]
      linarith only [hh,hpadR]
    have hh := positive_product_perturbation _ (tR/t) rho q A E η (div_nonneg htR.le ht.le)
      rho_positive.le hq.le hA.le hE.le hη hη1 hm hscaleR
    have heq : (T.intervalMass ((p++[true])++[false])/tR)*(tR/t)=T.intervalMass ((p++[true])++[false])/t := by
      field_simp <;> ring
    rw [heq,mul_inv_cancel₀ rho_positive.ne'] at hh
    exact hh
  have hvirtualL : |T.virtualPivot (p++[false])/t-q| ≤ V*η := by
    have hm : |T.virtualPivot (p++[false])/tL-1| ≤ 2*η := by linarith only [hleft.2.2,hpadL]
    have hh := positive_product_perturbation _ (tL/t) 1 q 2 E η (div_nonneg htL.le ht.le)
      (by norm_num) hq.le (by norm_num) hE.le hη hη1 hm hscaleL
    have heq : (T.virtualPivot (p++[false])/tL)*(tL/t)=T.virtualPivot (p++[false])/t := by field_simp <;> ring
    rw [heq,one_mul] at hh
    simpa only [one_mul] using hh
  have hvirtual : |T.virtualPivot p/t-1| ≤ 2*η := by linarith only [hroot.2.2,hpad]
  have hparent : |T.intervalMass p/t-rho^2| ≤ (goodMassConstant+1)*η := by linarith only [hroot.2.1,hpad]
  intro i
  fin_cases i
  · exact (hgrandL false).trans (mul_le_mul_of_nonneg_right hMC hη)
  · exact hvirtualL.trans (mul_le_mul_of_nonneg_right hVC hη)
  · exact (hgrandL true).trans (mul_le_mul_of_nonneg_right hMC hη)
  · exact hvirtual.trans (mul_le_mul_of_nonneg_right h2C hη)
  · exact hgrandR.trans (mul_le_mul_of_nonneg_right hMC hη)
  · exact hparent.trans (mul_le_mul_of_nonneg_right hGC hη)

end
end SilverAudit.Shallow
