-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcDenominatorBudget

namespace SilverAudit.Arc
open Set Filter SignedIntervals
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

/-- Quantified tapered-arc estimates, with fixed comparison constants in place
of the paper's asymptotic comparison notation. The actual local arc witnesses
are supplied for both the general and zero-horizontal-endpoint denominators. -/
theorem taper_lemma (d dmin a L B : ℝ) (hd : 2 ≤ d) (hdmin : 0 < dmin)
    (ha : 0 < a) (hL : 0 < L) (hB : 0 < B) :
    ∃ K > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ u : ℝ in atTop,
    let k := K/u
    let ε := u^(-d)
    ∀ A : ℝ, 0 < A → dmin*u ≤ Real.log A →
    ∀ (n : ℕ) (steps : Fin n → ℝ) (b : ℝ), 1 < b →
      a*A ≤ 1+prefixMax (List.ofFn steps) → L*A ≤ b → b ≤ B*A →
    taperRadius k ε 0 ≤ 1+C/u ∧
    taperThreshold k ε+taperHeight k ε/ε^2 ≤ A*Real.exp (-c*u) ∧
    ∃ X₀ W₀ : ℝ, 0 ≤ X₀ ∧ 0 ≤ W₀ ∧ W₀ ≤ taperHeight k ε ∧
      (∃ D > 0, D ≤ (1+C/u)*(1+prefixMax (List.ofFn steps)) ∧
        Nonempty (LocalWitness ε n steps b D X₀ W₀ (taperHeight k ε) (taperRadius k ε 0))) ∧
      0 < X₀+(b-1)*ε ∧ X₀+(b-1)*ε ≤ (1+C/u)*(1+prefixMax (List.ofFn steps)) ∧
      taperHeight k ε ≤ (b-1)*ε^2 ∧ (b-1)*ε/(X₀+(b-1)*ε) ∈ Icc (0 : ℝ) 1 ∧
      Nonempty (LocalWitness ε n steps b (X₀+(b-1)*ε) X₀ W₀ (taperHeight k ε) (taperRadius k ε 0)) := by
  obtain ⟨K,hK,C₀,hC₀,c,hc,hcore⟩ := taper_scale_asymptotic d dmin hd hdmin
  have he0 : Tendsto (fun u : ℝ => Real.exp (-c*u)) atTop (nhds 0) := by
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  have he1 : Tendsto (fun u : ℝ => u*Real.exp (-c*u)) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  have hsmall0 : ∀ᶠ u : ℝ in atTop, Real.exp (-c*u) ≤ L/2 :=
    (he0.eventually (gt_mem_nhds (by positivity : 0 < L/2))).mono (fun _ h => h.le)
  have hsmall1 : ∀ᶠ u : ℝ in atTop, u*Real.exp (-c*u) ≤ a :=
    (he1.eventually (gt_mem_nhds ha)).mono (fun _ h => h.le)
  refine ⟨K,hK,C₀+2,by linarith,c,hc,?_⟩
  filter_upwards [hcore,hsmall0,hsmall1,eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (B/a),
    eventually_ge_atTop (Real.log (2/L)/dmin)] with u hcurv hsmall0 hsmall1 hu1 huB huA
  let k := K/u
  let ε := u^(-d)
  have hu : 0 < u := zero_lt_one.trans_le hu1
  dsimp only
  intro A hA hlog n steps b hb hscale hbL hbB
  let m := prefixMax (List.ofFn steps)
  have hm : 0 ≤ m := prefixMax_nonneg _
  have hε : 0 < ε := hcurv.2.2.1
  have hε1 : ε ≤ 1 := hcurv.2.2.2.1.trans (hcurv.2.1.trans (by norm_num))
  have hradius := hcurv.2.2.2.2.1.2
  have hcap := hcurv.2.2.2.2.2 A hA hlog
  change taperRadius k ε 0 ≤ 1+C₀/u at hradius
  change taperThreshold k ε+taperHeight k ε/ε^2 ≤ A*Real.exp (-c*u) at hcap
  have hW := taperHeight_positive k ε hcurv.1 hε
  have hX := (canonical_taper_domain k ε hcurv.1 hcurv.2.1 hε hcurv.2.2.2.1).1
  obtain ⟨X₀,W₀,hx,hw,hWW,hbound,hbase,hfam⟩ :=
    canonical_taper_local k ε hcurv.1 hcurv.2.1 hε hcurv.2.2.2.1 n steps b
  change X₀ ≤ taperThreshold k ε+taperRadius k ε 0*m at hbound
  have hcost := small_domain_budget A (Real.exp (-c*u)) a u m hA.le hu hsmall1 hscale
  have hBlarge : B ≤ a*u := by
    have hh := (div_le_iff₀ ha).mp huB
    nlinarith
  have hεpow : ε ≤ 1/u^2 := by
    change u^(-d) ≤ 1/u^2
    have hh := Real.rpow_le_rpow_of_exponent_le hu1 (show -d ≤ (-2 : ℝ) by linarith)
    simpa only [Real.rpow_neg hu.le,Real.rpow_two,one_div] using hh
  have hbCost := checkpoint_budget A B a u m b ε hA.le hB.le hu (by linarith) hbB hεpow hBlarge hscale
  have hbudget := budget_from_radius m u (taperRadius k ε 0) C₀ 2 hm hu hC₀.le hradius
  rw [show 2*(1+m)/u=2*((1+m)/u) by ring] at hbudget
  have hdenom : X₀+W₀/ε ≤ (1+(C₀+2)/u)*(1+m) := by
    have hh := div_le_div_of_nonneg_right hWW hε.le
    have hwmono := reciprocal_height_mono ε (taperHeight k ε) hε hε1 hW.le
    have hnonneg : 0 ≤ (1+m)/u := by positivity
    nlinarith
  have hspec : X₀+(b-1)*ε ≤ (1+(C₀+2)/u)*(1+m) := by
    have hxcap : taperThreshold k ε ≤ taperThreshold k ε+taperHeight k ε/ε^2 :=
      le_add_of_nonneg_right (div_nonneg hW.le (sq_nonneg ε))
    nlinarith
  have hLargeA : 2 ≤ L*A := by
    have huLog := (div_le_iff₀ hdmin).mp huA
    have hexp := Real.exp_le_exp.mpr (show Real.log (2/L) ≤ Real.log A by nlinarith)
    rw [Real.exp_log (by positivity : 0 < 2/L),Real.exp_log hA] at hexp
    have hh := (div_le_iff₀ hL).mp hexp
    nlinarith
  have hallow := special_checkpoint_allowed (taperThreshold k ε) (taperHeight k ε)
    (Real.exp (-c*u)) A L b ε hX.le hA.le hε hcap hsmall0 hLargeA hbL
  have hadmit := special_denominator_admissible X₀ W₀ (taperHeight k ε) b ε hε hWW hallow
  have hratio := special_ratio X₀ b ε hx hb hε
  have hrad : taperRadius k ε 0 ≤ 1+(C₀+2)/u := by
    have hh := div_le_div_of_nonneg_right (show C₀ ≤ C₀+2 by linarith) hu.le
    exact hradius.trans (add_le_add le_rfl hh)
  refine ⟨hrad,hcap,X₀,W₀,hx,hw,hWW,?_,hratio.1,hspec,hallow,hratio.2,hfam _ hadmit⟩
  exact ⟨X₀+W₀/ε,hbase,hdenom,hfam _ le_rfl⟩

end
end SilverAudit.Arc
