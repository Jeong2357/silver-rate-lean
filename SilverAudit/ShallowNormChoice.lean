-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowFiniteWitness

namespace SilverAudit.Shallow
noncomputable section
set_option maxHeartbeats 4200000

/-- The two denominator regimes in the shallow proof. B is the source
squared norm divided by a²DN, f is the tapered denominator divided by its
interval mass, and d is relative negative mass. The bound is independent
of how small the actual tapered denominator is. -/
theorem normalized_norm_choice (K σ : ℝ) (hK : 1 ≤ K) (hσ : 0<σ) :
    ∃ e0 d0 C : ℝ,0<e0 ∧ 0<d0 ∧ 0<C ∧
      ∀ r s z c f Z d e : ℝ,
        0 ≤ r → r ≤ K → 0 ≤ s → s ≤ K → s ≤ 4/7-σ →
        0 ≤ z → z ≤ K → 0 ≤ c → c ≤ K → 0<f → 0 ≤ Z → Z ≤ 1 →
        0 ≤ d → d ≤ d0 → 0 ≤ e → e ≤ e0 → f ≤ 1+e → Z*f ≤ e →
        ∃ B : ℝ,0<B ∧ 1+r*Z ≤ B ∧ (7/4)*(s+r*Z) ≤ B ∧
          z*(Z+c*d/f) ≤ B ∧ B*f^2 ≤ 1+C*e := by
  have hK0 : 0<K := by linarith
  let η := 1/(16*K)
  have hη : 0<η := div_pos (by norm_num) (by positivity)
  let e0 := min 1 (min (η/(4*K)) (σ*η/(2*K)))
  let d0 := min η (η/(4*K^2))
  let C := 3+2*K
  have he0 : 0<e0 := lt_min (by norm_num) (lt_min (div_pos hη (by positivity)) (div_pos (mul_pos hσ hη) (by positivity)))
  have hd0 : 0<d0 := lt_min hη (div_pos hη (by positivity))
  have hC : 0<C := by dsimp [C]; linarith
  refine ⟨e0,d0,C,he0,hd0,hC,fun r s z c f Z d e hr hrK hs hsK hsσ hz hzK hc hcK hf hZ hZ1 hd hdd he hee hfhi hZf => ?_⟩
  have he1 : e ≤ 1 := hee.trans (min_le_left _ _)
  have heK : e ≤ η/(4*K) := hee.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heσ : e ≤ σ*η/(2*K) := hee.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdη : d ≤ η := hdd.trans (min_le_left _ _)
  have hdK : d ≤ η/(4*K^2) := hdd.trans (min_le_right _ _)
  have hrZ : r*Z ≤ K := (mul_le_mul_of_nonneg_left hZ1 hr).trans (by simpa only [mul_one] using hrK)
  by_cases hfη : η ≤ f
  · have hηZ : η*Z ≤ e := (mul_le_mul_of_nonneg_right hfη hZ).trans (by simpa only [mul_comm f Z] using hZf)
    have hKZ : K*Z ≤ 1/4 := by
      have hh := (le_div_iff₀ (by positivity : 0<4*K)).mp heK
      have hm := mul_le_mul_of_nonneg_left hηZ (by positivity : 0 ≤ 4*K)
      nlinarith only [hh,hm,hη]
    have hKZσ : K*Z ≤ σ/2 := by
      have hh := (le_div_iff₀ (by positivity : 0<2*K)).mp heσ
      have hm := mul_le_mul_of_nonneg_left hηZ (by positivity : 0 ≤ 2*K)
      nlinarith only [hh,hm,hη]
    have hdf : 0 ≤ d/f := div_nonneg hd hf.le
    have hdfK : K^2*(d/f) ≤ 1/4 := by
      have hh := (le_div_iff₀ (by positivity : 0<4*K^2)).mp hdK
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      have heq : K^2*(d/f)*4=(4*K^2*d)/f := by ring
      rw [heq]
      exact (div_le_one hf).mpr (by simpa only [mul_comm d (4*K^2)] using hh.trans hfη)
    have hrZK : r*Z ≤ K*Z := mul_le_mul_of_nonneg_right hrK hZ
    have hinside : Z+c*d/f ≤ Z+K*(d/f) := by
      have hh := mul_le_mul_of_nonneg_right hcK hdf
      rw [mul_div_assoc]
      exact add_le_add le_rfl hh
    have hroom : z*(Z+c*d/f) ≤ 1 := by
      have hinner0 : 0 ≤ Z+c*d/f := by positivity
      have h1 := mul_le_mul_of_nonneg_right hzK hinner0
      have h2 := mul_le_mul_of_nonneg_left hinside hK0.le
      nlinarith only [h1,h2,hKZ,hdfK]
    have hheight : (7/4)*(s+r*Z) ≤ 1 := by linarith only [hsσ,hrZK,hKZσ,hσ]
    let B := 1+r*Z
    have hB1 : 1 ≤ B := by dsimp [B]; nlinarith only [mul_nonneg hr hZ]
    refine ⟨B,by linarith,le_rfl,hheight.trans hB1,hroom.trans hB1,?_⟩
    have hfsq : f^2 ≤ 1+3*e := by nlinarith only [hfhi,he,he1,hf,mul_nonneg (sub_nonneg.mpr hfhi) (by linarith : 0 ≤ 1+e+f)]
    have hzff := mul_le_mul_of_nonneg_right hZf hf.le
    have hrff := mul_le_mul_of_nonneg_left hzff hr
    have href := mul_le_mul_of_nonneg_right hrK (mul_nonneg he hf.le)
    have hKef := mul_le_mul_of_nonneg_left hfhi (mul_nonneg hK0.le he)
    have hee2 := mul_le_mul_of_nonneg_left he1 (mul_nonneg hK0.le he)
    dsimp only [B,C]
    nlinarith only [hfsq,hrff,href,hKef,hee2]
  · have hfsmall : f ≤ η := (lt_of_not_ge hfη).le
    have hdf : 0 ≤ d/f := div_nonneg hd hf.le
    let B := 8*K^2*(1+d/f)
    have hBbase : 8*K^2 ≤ B := by
      have hh := mul_nonneg (by positivity : (0:ℝ) ≤ 8*K^2) hdf
      dsimp only [B]
      nlinarith only [hh]
    have hKK : K ≤ K^2 := by nlinarith only [mul_nonneg hK0.le (sub_nonneg.mpr hK)]
    have hnorm : 1+r*Z ≤ B := by nlinarith only [hrZ,hK,hKK,hBbase]
    have hheight : (7/4)*(s+r*Z) ≤ B := by nlinarith only [hsK,hrZ,hKK,hBbase]
    have hroom0 : z*(Z+c*d/f) ≤ K^2*(1+d/f) := by
      have hinner0 : 0 ≤ Z+c*d/f := by positivity
      have h1 := mul_le_mul_of_nonneg_right hzK hinner0
      have h2 := mul_le_mul_of_nonneg_right hcK hdf
      have h3 := mul_le_mul_of_nonneg_left (show Z+c*d/f ≤ 1+K*(d/f) by
        rw [mul_div_assoc]
        exact add_le_add hZ1 h2) hK0.le
      nlinarith only [h1,h3,hKK]
    have hroom : z*(Z+c*d/f) ≤ B := hroom0.trans (by
      dsimp only [B]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K] : K^2 ≤ 8*K^2) (by linarith only [hdf]))
    refine ⟨B,by dsimp [B]; positivity,hnorm,hheight,hroom,?_⟩
    have hfsq : f^2 ≤ η^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hfsmall) (add_nonneg hη.le hf.le)]
    have hdfsmall : d*f ≤ η^2 := (mul_le_mul hdη hfsmall hf.le hη.le).trans_eq (pow_two η).symm
    have h1 := mul_le_mul_of_nonneg_left hfsq (by positivity : (0:ℝ) ≤ 8*K^2)
    have h2 := mul_le_mul_of_nonneg_left hdfsmall (by positivity : (0:ℝ) ≤ 8*K^2)
    have hid : B*f^2=8*K^2*(f^2+d*f) := by dsimp only [B]; field_simp <;> ring
    have hηid : 16*K^2*η^2=1/16 := by dsimp only [η]; field_simp <;> ring
    have hCe := mul_nonneg hC.le he
    rw [hid]
    nlinarith only [h1,h2,hηid,hCe]

end
end SilverAudit.Shallow
