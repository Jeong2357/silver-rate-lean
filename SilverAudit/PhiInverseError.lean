-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PhiInverse

namespace SilverAudit.ArcCost
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def inverseError (s : ℝ) : ℝ := s-inversePhi s

theorem inversePhi_tendsto : Tendsto inversePhi atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (phi (max 0 b))] with s hs
  have h0 : 0 ≤ max 0 b := le_max_left _ _
  have hφ : phi 0 ≤ phi (max 0 b) := phi_strictMono.monotoneOn (by change (0 : ℝ) ≤ 0; rfl) h0 h0
  have h := inversePhi_mono (phi (max 0 b)) s hφ hs
  rw [inversePhi_phi _ h0] at h
  exact (le_max_right _ _).trans h

theorem inverseError_lower (s : ℝ) (hs : phi 0 ≤ s) : 2 ≤ inverseError s := by
  have h := phi_lower (inversePhi s) (inversePhi_nonnegative s)
  rw [phi_inversePhi s hs] at h
  unfold inverseError
  linarith

theorem inverseError_mono : MonotoneOn inverseError (Ici (phi 0)) := by
  intro s hs t ht hst
  have hψ := inversePhi_mono s t hs hst
  have h := phi_increment (inversePhi s) (inversePhi t-inversePhi s) (inversePhi_nonnegative s)
    (sub_nonneg.mpr hψ)
  rw [add_sub_cancel,phi_inversePhi s hs,phi_inversePhi t ht] at h
  unfold inverseError
  linarith

theorem inverseError_concave : ConcaveOn ℝ (Ici (phi 0)) inverseError := by
  refine ⟨convex_Ici _,fun x hx y hy a b ha hb hab => ?_⟩
  have h := inversePhi_convex.2 hx hy ha hb hab
  change inversePhi (a*x+b*y) ≤ a*inversePhi x+b*inversePhi y at h
  change a*(x-inversePhi x)+b*(y-inversePhi y) ≤ a*x+b*y-inversePhi (a*x+b*y)
  linarith

/-- The inverse's additive overhead is sublinear, proved from the actual
phi asymptotics and actual inverse identities. -/
theorem inverseError_ratio_tendsto : Tendsto (fun s : ℝ => inverseError s/s) atTop (𝓝 0) := by
  have hratio := phi_ratio_tendsto.comp inversePhi_tendsto
  have hident : (fun s : ℝ => phi (inversePhi s)/inversePhi s)=ᶠ[atTop] (fun s => s/inversePhi s) := by
    filter_upwards [eventually_ge_atTop (phi 0)] with s hs
    rw [phi_inversePhi s hs]
  have hratio' := hratio.congr' hident
  have hinv := hratio'.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simp only [inv_div,inv_one] at hinv
  have hlim : Tendsto (fun s : ℝ => 1-inversePhi s/s) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  unfold inverseError
  field_simp

/-- A concrete slope envelope replaces the right-derivative argument in the
paper. It tends to zero and bounds every future secant increment. -/
def errorSlope (x : ℝ) : ℝ := 2*inverseError x/x

theorem errorSlope_tendsto : Tendsto errorSlope atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul inverseError_ratio_tendsto
  change Tendsto (fun x : ℝ => 2*inverseError x/x) atTop (𝓝 0)
  simpa only [mul_zero,mul_div_assoc] using h

theorem errorSlope_nonnegative (x : ℝ) (hx : 2*phi 0 ≤ x) : 0 ≤ errorSlope x := by
  have hφ := phi_positive 0 (by norm_num)
  have hx0 : 0 < x := by linarith
  have he := inverseError_lower x (by linarith)
  unfold errorSlope
  positivity

theorem errorSlope_secant (x J : ℝ) (hx : 2*phi 0 ≤ x) (hJ : x < J) :
    inverseError J-inverseError x ≤ errorSlope x*(J-x) := by
  have hφ := phi_positive 0 (by norm_num)
  have hx0 : 0 < x := by linarith
  have hhalf : phi 0 ≤ x/2 := by linarith
  have hJφ : phi 0 ≤ J := by linarith
  have hsec := inverseError_concave.slope_anti_adjacent hhalf hJφ (by linarith : x/2 < x) hJ
  have hehalf := inverseError_lower (x/2) hhalf
  have hupper : (inverseError x-inverseError (x/2))/(x-x/2) ≤ errorSlope x := by
    unfold errorSlope
    apply (div_le_iff₀ (show 0 < x-x/2 by linarith)).mpr
    have hid : (2*inverseError x/x)*(x-x/2)=inverseError x := by field_simp <;> ring
    rw [hid]
    linarith
  exact (div_le_iff₀ (sub_pos.mpr hJ)).mp (hsec.trans hupper)

end
end SilverAudit.ArcCost
