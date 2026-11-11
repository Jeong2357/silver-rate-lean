-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowNormChoice

namespace SilverAudit.Shallow
noncomputable section
set_option maxHeartbeats 4200000

/-- Restore physical units in the two-regime norm choice. All three
explicit plane constraints and the source factor-control estimate hold
for one positive squared source norm, uniformly in the tapered denominator. -/
theorem physical_norm_choice (K σ : ℝ) (hK : 1 ≤ K) (hσ : 0<σ) :
    ∃ e0 d0 C : ℝ,0<e0 ∧ 0<d0 ∧ 0<C ∧
      ∀ t k u H a D N F M Z ε c e : ℝ,
        0<k → 0<H → 0<a → 0<D → 0<N → 0<F → 0<M →
        D=t*(H+u)/(k*u) →
        0 ≤ H/(k*a*D) → H/(k*a*D) ≤ K →
        0 ≤ t/(k*D) → t/(k*D) ≤ K → t/(k*D) ≤ 4/7-σ →
        1/(a*D) ≤ K → 0 ≤ c → c ≤ K → 0 ≤ Z → Z ≤ 1 →
        0 ≤ ε → ε/M ≤ d0 → 0 ≤ e → e ≤ e0 → F/M ≤ 1+e → Z*(F/M) ≤ e →
        ∃ B : ℝ,0<B ∧
          a^2*D*N+(H^2/k)*(a*N*Z/H) ≤ B ∧
          (7/4)*((t/k)*a^2*N+(H^2/k)*(a*N*Z/H)) ≤ B ∧
          (ε/H)*a*(c*N/F) ≤ B/H-a*N*Z/H ∧
          (B/(a^2*D*N))*(F/M)^2 ≤ 1+C*e := by
  obtain ⟨e0,d0,C,he0,hd0,hC,hchoose⟩ := normalized_norm_choice K σ hK hσ
  refine ⟨e0,d0,C,he0,hd0,hC,fun t k u H a D N F M Z ε c e hk hH ha hD hN hF hM hDeq hr hrK hs hsK hsσ hzK hc hcK hZ hZ1 hε hd he he0' hf hZf => ?_⟩
  let A := a^2*D*N
  have hA : 0<A := mul_pos (mul_pos (sq_pos_of_pos ha) hD) hN
  obtain ⟨b,hb,hnorm,hheight,hroom,hfactor⟩ := hchoose (H/(k*a*D)) (t/(k*D)) (1/(a*D)) c (F/M) Z (ε/M) e
    hr hrK hs hsK hsσ (by positivity) hzK hc hcK (div_pos hF hM) hZ hZ1
    (div_nonneg hε hM.le) hd he he0' hf hZf
  let B := A*b
  have hnormId : A*(1+(H/(k*a*D))*Z)=a^2*D*N+(H^2/k)*(a*N*Z/H) := by
    dsimp only [A]
    field_simp
    <;> ring
  have hheightId : A*((7/4)*(t/(k*D)+(H/(k*a*D))*Z))=
      (7/4)*((t/k)*a^2*N+(H^2/k)*(a*N*Z/H)) := by
    dsimp only [A]
    field_simp
    <;> ring
  have hroomId : A*((1/(a*D))*(Z+c*(ε/M)/(F/M)))=a*N*Z+ε*a*(c*N/F) := by
    dsimp only [A]
    field_simp
    <;> ring
  refine ⟨B,mul_pos hA hb,?_,?_,?_,?_⟩
  · rw [← hnormId]
    exact mul_le_mul_of_nonneg_left hnorm hA.le
  · rw [← hheightId]
    exact mul_le_mul_of_nonneg_left hheight hA.le
  · have hh := mul_le_mul_of_nonneg_left hroom hA.le
    rw [hroomId] at hh
    have hdv := div_le_div_of_nonneg_right hh hH.le
    change (a*N*Z+ε*a*(c*N/F))/H ≤ B/H at hdv
    have heq : (a*N*Z+ε*a*(c*N/F))/H=a*N*Z/H+(ε/H)*a*(c*N/F) := by ring
    rw [heq] at hdv
    linarith only [hdv]
  · have heq : B/(a^2*D*N)=b := by change (A*b)/A=b; exact mul_div_cancel_left₀ b hA.ne'
    rwa [heq]

end
end SilverAudit.Shallow
