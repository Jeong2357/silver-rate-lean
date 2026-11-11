-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SilverEnergy

namespace SilverAudit.SilverUpper
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 8000000
set_option maxRecDepth 2000

/-- The star-free energy identity underlying recursive silver gluing.
This is checked as an identity in arbitrary real inner product spaces. -/
theorem gluing_algebra (q : ℝ) (x a b o A B : E) (fa fb EA EB : ℝ) :
    let ρ := Silver.rho
    let α := 1+(ρ-2)*q
    let y := a-α • A
    let RA := ‖x-o‖^2-‖a-o‖^2-(q^2-q)*‖A‖^2-2*(q-1)*fa+EA
    let RB := ‖y-o‖^2-‖b-o‖^2-(q^2-q)*‖B‖^2-2*(q-1)*fb+EB
    let P := 2*(q-1)*(fa+fb)-2*EB+
      2*inner ℝ (y-b) (A+B-(a-o)-(b-o))-(q-1)*(‖A‖^2+‖B‖^2)
    let Qab := 2*(fa-fb)+2*inner ℝ B (b-a)-‖B-A‖^2
    let Qba := 2*(fb-fa)+2*inner ℝ A (a-b)-‖A-B‖^2
    ‖x-o‖^2-‖b-o‖^2-((ρ*q)^2-ρ*q)*‖B‖^2-2*(ρ*q-1)*fb+
      (EA+α*(2*fa-2*inner ℝ A (a-o)+‖A‖^2)+EB)=
      RA+ρ^2*RB+ρ*P+ρ*Qab+q*Qba := by
  dsimp only
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm]
  unfold Silver.rho
  have h2 : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt (2:ℝ))^3=2*Real.sqrt 2 := by calc
    _ = (Real.sqrt (2:ℝ))^2*Real.sqrt 2 := by ring
    _ = _ := by rw [h2]
  have h4 : (Real.sqrt (2:ℝ))^4=4 := by calc
    _ = ((Real.sqrt (2:ℝ))^2)^2 := by ring
    _ = _ := by rw [h2]; norm_num
  ring_nf
  simp only [h2,h3,h4]
  ring

end
end SilverAudit.SilverUpper
