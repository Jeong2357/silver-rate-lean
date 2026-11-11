-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighParameterPath

namespace SilverAudit.ClockSplit
open HighNeighborhood
noncomputable section
set_option maxHeartbeats 0

theorem fraction_unique (γ σ x : ℝ) (hx : 0 < x)
    (he : 2*Real.cosh σ*x+Real.exp γ*x^2=1) : x=fraction γ σ := by
  have hf := split_fraction_equation γ σ
  have hp := split_fraction_positive γ σ
  have hd : 0 < Real.exp γ*(x+fraction γ σ)+2*Real.cosh σ := by positivity
  have hz : (x-fraction γ σ)*(Real.exp γ*(x+fraction γ σ)+2*Real.cosh σ)=0 := by
    linear_combination he-hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt hd))

theorem recover_split (L R B : ℝ) (hL : 0 < L) (hR : 0 < R) (hB : 0 < B) :
    let M := L+R+B
    let γ := Real.log (B*M/(L*R))
    let σ := Real.log (L/R)/2
    M*fraction γ σ*Real.exp σ=L ∧
    M*fraction γ σ*Real.exp (-σ)=R ∧
    M*Real.exp γ*(fraction γ σ)^2=B := by
  let M := L+R+B
  let γ := Real.log (B*M/(L*R))
  let σ := Real.log (L/R)/2
  let u := Real.exp σ
  have hM : 0 < M := by dsimp [M]; positivity
  have hu : 0 < u := Real.exp_pos _
  have he : Real.exp γ=B*M/(L*R) := Real.exp_log (by positivity)
  have hu2 : u^2=L/R := by
    dsimp [u,σ]
    rw [pow_two,← Real.exp_add,add_halves,Real.exp_log (div_pos hL hR)]
  have hul : R*u^2=L := by rw [hu2]; field_simp
  let x := R*u/M
  have hx : 0 < x := div_pos (mul_pos hR hu) hM
  have hl : M*x*Real.exp σ=L := by
    change M*(R*u/M)*u=L
    field_simp
    nlinarith [hul]
  have hr : M*x*Real.exp (-σ)=R := by
    rw [Real.exp_neg]
    change M*(R*u/M)*u⁻¹=R
    field_simp
  have hb : M*Real.exp γ*x^2=B := by
    rw [he]
    change M*(B*M/(L*R))*(R*u/M)^2=B
    field_simp
    nlinarith [hul]
  have hf : x=fraction γ σ := by
    apply fraction_unique γ σ x hx
    have ht : M*(2*Real.cosh σ*x+Real.exp γ*x^2)=M := by
      rw [Real.cosh_eq]
      calc
        _ = M*x*Real.exp σ+M*x*Real.exp (-σ)+M*Real.exp γ*x^2 := by ring
        _ = M := by rw [hl,hr,hb]
    exact (mul_left_cancel₀ (ne_of_gt hM) (ht.trans (mul_one M).symm))
  change M*fraction γ σ*Real.exp σ=L ∧ M*fraction γ σ*Real.exp (-σ)=R ∧
    M*Real.exp γ*(fraction γ σ)^2=B
  rw [← hf]
  exact ⟨hl,hr,hb⟩

end
end SilverAudit.ClockSplit
