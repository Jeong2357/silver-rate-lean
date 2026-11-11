-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SilverSchedule

namespace SilverAudit.SilverUpper
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
set_option maxHeartbeats 4000000

theorem energy_at_min (h : List ℝ) (f : E → ℝ) (g : E → E) (o x : E)
    (hh : ∀ r ∈ h,0 ≤ r) (hQ : ∀ a b,0 ≤ cocoercivity f g a b) (ho : g o=0) :
    energy h f g o x ≤ 2*h.sum*f o := by
  induction h generalizing x with
  | nil => simp [energy]
  | cons r h ih =>
    have hpoint := hQ o x
    simp only [cocoercivity,ho,sub_zero] at hpoint
    have hp : 2*f x-2*inner ℝ (g x) (x-o)+‖g x‖^2 ≤ 2*f o := by
      linarith only [hpoint]
    have hm := mul_le_mul_of_nonneg_left hp (hh r (by simp))
    have ht := ih (x-r • g x) (fun s hs => hh s (by simp [hs]))
    simp only [energy,List.sum_cons]
    nlinarith only [hm,ht]

/-- Self-contained silver final-iterate estimate. The slightly weaker constant
here avoids square roots in the rate while retaining the exact silver exponent.
The underlying gluing is from Altschuler--Parrilo, DOI 10.1007/s10107-024-02164-2;
the rate and every algebraic and analytic input are proved locally. -/
theorem silver_final_iterate (k : ℕ) (f : E → ℝ) (g : E → E) (o x : E)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ z,HasGradientAt f (g z) z)
    (hL : ∀ a b,‖g a-g b‖ ≤ ‖a-b‖) (ho : ∀ z,f o ≤ f z) :
    2*Silver.rho^k*(f (run (schedule k) g x)-f o) ≤ ‖x-o‖^2 := by
  have hQ := cocoercivity_nonnegative f g hc hg hL
  have hg0 := Problem.gradient_zero_at_min f g o (hg o) ho
  have hpot := silver_potential_nonnegative k f g o hQ x
  have henergy := energy_at_min (schedule k) f g o x (schedule_nonnegative k) hQ hg0
  rw [schedule_sum] at henergy
  let q := Silver.rho^k
  let b := run (schedule k) g x
  have hq1 : 1 ≤ q := one_le_pow₀ (by linarith [Silver.rho_bounds.1])
  have hq0 : 0 ≤ q := le_trans zero_le_one hq1
  have hbase : 0 ≤ ‖x-o‖^2-‖b-o‖^2-(q^2-q)*‖g b‖^2-2*(q-1)*(f b-f o) := by
    dsimp only [potential] at hpot
    change 0 ≤ ‖x-o‖^2-‖b-o‖^2-(q^2-q)*‖g b‖^2-2*(q-1)*f b+energy (schedule k) f g o x at hpot
    nlinarith only [hpot,henergy]
  have hstar := hQ o b
  have hbstar := hQ b o
  simp only [cocoercivity,hg0,sub_zero,zero_sub,norm_neg,inner_zero_left,mul_zero,add_zero] at hstar hbstar
  have h1 := mul_nonneg hq0 hstar
  have h2 := mul_nonneg (sub_nonneg.mpr hq1) hbstar
  have h3 := mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg ‖g b‖)
  have h4 : 0 ≤ ‖b-o-q • g b‖^2 := sq_nonneg _
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h4
  rw [real_inner_comm] at h4
  change 2*q*(f b-f o) ≤ ‖x-o‖^2
  nlinarith only [hbase,h1,h2,h3,h4]

theorem run_zero_padding (d : ℕ) (h : List ℝ) (g : E → E) (x : E) :
    run (List.replicate d 0++h) g x=run h g x := by
  rw [run_append]
  have hh : run (List.replicate d 0) g x=x := by
    induction d with
    | zero => rfl
    | succ d ih => simpa only [List.replicate_succ,run,List.foldl_cons,zero_smul,sub_zero] using ih
  rw [hh]

theorem silver_worstCase_bound (k d : ℕ) :
    Problem.worstCase (List.replicate d 0++schedule k) ≤ ENNReal.ofReal (1/Silver.rho^k) := by
  apply iSup_le
  intro r
  obtain ⟨m,f,g,x,o,hf,ho,hxo,he⟩ := r.property
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hnorm : 0<‖x-o‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxo))
  have hq : 0<Silver.rho^k := pow_pos Silver.rho_positive k
  have hu := silver_final_iterate k f g o x hf.1 hf.2.1 hf.2.2 ho
  change 2*(f (run (List.replicate d 0++schedule k) g x)-f o)/‖x-o‖^2 ≤ _
  rw [run_zero_padding]
  apply (div_le_iff₀ hnorm).mpr
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ hq).mpr
  nlinarith only [hu]

end
end SilverAudit.SilverUpper
