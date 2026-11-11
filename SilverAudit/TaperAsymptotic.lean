-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TaperScale

namespace SilverAudit.Arc
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

def taperHeight (k ε : ℝ) : ℝ := domainIntegral (taperK k ε) (taperRadius k ε) (terminalAngle ε) 0
def taperThreshold (k ε : ℝ) : ℝ := taperRadius k ε 0+taperHeight k ε/k

theorem taperHeight_size (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k) :
    taperHeight k ε ≤ taperRadius k ε 0*terminalAngle ε*Real.exp (turnClock k ε) := by
  let P := taperProfile k ε hk hkmax hε hεk
  have hc := continuous_taperK k ε hk hε
  have hr : Continuous (taperRadius k ε) := continuous_iff_continuousAt.mpr
    (fun t => (taperRadius_derivative k ε hk hε t).continuousAt)
  have hpos := taperK_positive_all k ε hk hε
  apply domainIntegral_size (taperK k ε) (taperRadius k ε) hc hr hpos _ _ (terminalAngle_bounds ε hε).1.le
  intro t ht
  exact ⟨(P.radius_positive t ht).le,P.radius_antitone ⟨le_rfl,P.theta_nonnegative⟩ ht ht.1⟩

theorem taperHeight_positive (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) : 0 < taperHeight k ε := by
  apply domainIntegral_positive (taperK k ε) (taperRadius k ε) (continuous_taperK k ε hk hε)
    (continuous_iff_continuousAt.mpr (fun t => (taperRadius_derivative k ε hk hε t).continuousAt))
    (taperK_positive_all k ε hk hε) _ _ (terminalAngle_bounds ε hε).1
  exact fun t ht => taperRadius_positive k ε t

theorem canonical_taper_domain (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k) :
    let P := taperProfile k ε hk hkmax hε hεk
    0 < taperThreshold k ε ∧ 0 < taperHeight k ε ∧
    (∀ R ∈ P.domain, R 1 ≤ taperHeight k ε) ∧
    (∀ R ∈ P.domain, taperThreshold k ε ≤ R 0 → arcProject ε hε P R=P.point 0) := by
  let P := taperProfile k ε hk hkmax hε hεk
  have hW := taperHeight_positive k ε hk hε
  refine ⟨add_pos (taperRadius_positive k ε 0) (div_pos hW hk),hW,P.domain_height,?_⟩
  intro R hR hx
  apply arcProject_right ε hε P R _ hR.2.1 (P.domain_height R hR)
  have he : P.k 0=k := taperK_zero k ε hk hε
  rw [he]
  exact hx

/-- The scale choice has a radius overhead O(1/u) and an exponentially small
invariant-domain cost relative to every positive A with log A >= d_min*u. -/
theorem taper_scale_asymptotic (d dmin : ℝ) (hd : 2 ≤ d) (hdmin : 0 < dmin) :
    ∃ K > 0, ∃ C > 0, ∃ c > 0, ∀ᶠ u : ℝ in atTop,
    let k := K/u
    let ε := u^(-d)
    0 < k ∧ k ≤ 1/16 ∧ 0 < ε ∧ ε ≤ k ∧
    (1 ≤ taperRadius k ε 0 ∧ taperRadius k ε 0 ≤ 1+C/u) ∧
    ∀ A : ℝ, 0 < A → dmin*u ≤ Real.log A →
      taperThreshold k ε+taperHeight k ε/ε^2 ≤ A*Real.exp (-c*u) := by
  let K := 1+2*Real.pi/dmin
  have hK : 0 < K := by dsimp [K]; positivity
  have hcoeff : Real.pi/(2*K) < dmin/2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*K)).mpr
    have he : dmin*K=dmin+2*Real.pi := by dsimp [K]; field_simp
    nlinarith [Real.pi_pos]
  refine ⟨K,hK,3*K,by positivity,dmin/2,by positivity,?_⟩
  have hdom := ExponentialDominance.power_exp_vs_scale (scaleCoefficient K) (4*d) (Real.pi/(2*K)) dmin hdmin hcoeff
  filter_upwards [hdom,eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (1/K),
    eventually_ge_atTop (16*K)] with u hu hu1 huK hKu
  have hcurv := scale_curvatures d K u hd hK hu1 huK hKu
  let k := K/u
  let ε := u^(-d)
  refine ⟨hcurv.1,hcurv.2.1,hcurv.2.2.1,hcurv.2.2.2,⟨?_,?_⟩,?_⟩
  · exact geometry_radius_ge_one ε hcurv.2.2.1 _
      (taper_geometry k ε hcurv.1 hcurv.2.1 hcurv.2.2.1 hcurv.2.2.2)
  · have hh := taper_radius_upper k ε hcurv.1 hcurv.2.1 hcurv.2.2.1 hcurv.2.2.2
    have he : 1+3*k=1+(3*K)/u := by dsimp [k]; ring
    rw [he] at hh
    exact hh
  · intro A hA hlog
    have hsize := taperHeight_size k ε hcurv.1 hcurv.2.1 hcurv.2.2.1 hcurv.2.2.2
    have hpoly := scaled_domain_size d K u (taperThreshold k ε) (taperHeight k ε)
      hd hK hu1 huK hKu hsize rfl
    exact hpoly.trans (hu A hA hlog)

end
end SilverAudit.Arc
