-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcTaperProfile

namespace SilverAudit.Arc
open Set
noncomputable section

def Geometry (ε : ℝ) (P : Profile (terminalAngle ε)) : Prop :=
  (∀ θ ∈ Icc 0 (terminalAngle ε), ∀ s ∈ Icc 0 (terminalAngle ε),
    inner ℝ (P.normal θ) (P.point s-P.point θ) ≤ 0) ∧
  (∀ θ ∈ Icc 0 (terminalAngle ε), 0 < P.normal θ 0 ∧ P.normal θ 0 ≤ 1 ∧ 0 ≤ P.normal θ 1) ∧
  P.point 0=vec (P.r 0) 0 ∧ P.point (terminalAngle ε)=vec ε 1 ∧
  (∀ v, v ∈ frontier P.hull ↔ ∃ a ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc 0 (terminalAngle ε),
    v=a • P.point t ∧ (a=0 ∨ a=1 ∨ t=0 ∨ t=terminalAngle ε)) ∧
  (∀ v ∈ P.hull, 0 ≤ v 1 ∧ v 1 ≤ v 0/ε ∧ ‖v‖ ≤ P.r 0) ∧
  IsCompact P.hull ∧ IsClosed P.hull ∧ Convex ℝ P.hull ∧ (0 : Plane) ∈ P.hull

theorem Profile.initial_point {Θ : ℝ} (P : Profile Θ) : P.point 0=vec (P.r 0) 0 := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [Profile.point,radial,vec]

theorem geometry_of_profile (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hn : ∀ θ ∈ Icc 0 (terminalAngle ε), 0 < P.normal θ 0 ∧ P.normal θ 0 ≤ 1 ∧ 0 ≤ P.normal θ 1)
    (ht : P.point (terminalAngle ε)=vec ε 1) : Geometry ε P := by
  refine ⟨fun θ hθ s hs => P.support θ s hθ hs,hn,P.initial_point,ht,
    frontier_radial ε hε P,?_,hull_compact ε hε P,hull_closed ε hε P,
    convex_convexHull ℝ _,P.zero_mem_hull⟩
  intro v hv
  have hc := hull_subset_cone ε hε P hv
  refine ⟨hc.1,(le_div_iff₀ hε).mpr ?_,hull_norm_bound ε hε P v hv⟩
  nlinarith [hc.2]

/-- Lemma arc-geometry for the constant-curvature choice, with the actual
exponential radius and all boundary components. -/
theorem constant_geometry (k : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) :
    Geometry (2*k) (constantProfile k (2*k) hk (by positivity)) := by
  apply geometry_of_profile (2*k) (by positivity)
  · intro θ hθ
    exact constant_normal_coordinates k (2*k) hk (by linarith) θ hθ
  · change constantRadius k (2*k) (terminalAngle (2*k)) • radial (terminalAngle (2*k))=vec (2*k) 1
    simp only [constantRadius,sub_self,mul_zero,Real.exp_zero,mul_one]
    exact terminal_radial (2*k) (by positivity)

/-- Lemma arc-geometry for the tapered curvature min(k, cot(theta)/2), including
the joining point and both endpoints. -/
theorem taper_geometry (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k) :
    Geometry ε (taperProfile k ε hk hkmax hε hεk) := by
  apply geometry_of_profile ε hε
  · intro θ hθ
    exact taper_normal_coordinates k ε θ hk hε hθ
  · exact taper_terminal_point k ε hk hkmax hε hεk

end
end SilverAudit.Arc
