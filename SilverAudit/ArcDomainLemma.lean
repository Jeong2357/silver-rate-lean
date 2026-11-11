-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcProjectionCoordinates

namespace SilverAudit.Arc
open Set
noncomputable section

def DomainConclusions (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) : Prop :=
  IsClosed P.domain ∧ Convex ℝ P.domain ∧
  (∀ R ∈ P.domain, 0 ≤ R 0 ∧ 0 ≤ R 1) ∧ P.point (terminalAngle ε) ∈ P.domain ∧
  (∀ R ∈ P.domain, ∀ α : ℝ, ∃ R' ∈ P.domain, R'=R+α • arcProject ε hε P R') ∧
  (∀ R ∈ P.domain, 0 ≤ (R-arcProject ε hε P R) 0 ∧ 0 ≤ (R-arcProject ε hε P R) 1) ∧
  ∃ X W : ℝ, 0 < X ∧ 0 < W ∧
    (∀ R ∈ P.domain, R 1 ≤ W) ∧
    (∀ R ∈ P.domain, X ≤ R 0 → arcProject ε hε P R=P.point 0) ∧
    W ≤ P.r 0*terminalAngle ε*Real.exp (∫ s in 0..terminalAngle ε, 1/P.k s) ∧
    X=P.r 0+W/P.k 0

theorem domain_conclusions (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hg : Geometry ε P) (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t) :
    DomainConclusions ε hε P := by
  have hzero : (0 : ℝ) ∈ Icc 0 (terminalAngle ε) := ⟨le_rfl,P.theta_nonnegative⟩
  have hW : 0 < P.barrier 0 := domainIntegral_positive P.k P.r hk hr hkp _ _
    (terminalAngle_bounds ε hε).1 P.radius_positive
  have hX : 0 < P.r 0+P.barrier 0/P.k 0 :=
    add_pos (P.radius_positive 0 hzero) (div_pos hW (hkp 0))
  refine ⟨P.domain_closed,P.domain_convex,fun R hR => ⟨hR.1,hR.2.1⟩,
    P.domain_terminal hk hr hkp ?_,domain_signed_inverse ε hε P hk hr hkp,?_,
    P.r 0+P.barrier 0/P.k 0,P.barrier 0,hX,hW,P.domain_height,?_,?_,rfl⟩
  · rw [hg.2.2.2.1]
    exact ⟨hε.le,zero_le_one⟩
  · intro R hR
    exact projection_coordinate_order ε hε P (fun t ht => ⟨(hg.2.1 t ht).1.le,(hg.2.1 t ht).2.2⟩)
      R (domain_subset_cone ε hε P hR)
  · intro R hR hXR
    exact arcProject_right ε hε P R hXR hR.2.1 (P.domain_height R hR)
  · exact domainIntegral_size P.k P.r hk hr hkp _ _ P.theta_nonnegative
      (fun t ht => ⟨(P.radius_positive t ht).le,P.radius_antitone hzero ht ht.1⟩)

/-- All conclusions of the invariant-domain lemma for the constant profile,
with the actual compact-convex projection and arbitrary signed inverse steps. -/
theorem constant_domain (k : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) :
    DomainConclusions (2*k) (by positivity) (constantProfile k (2*k) hk (by positivity)) := by
  apply domain_conclusions _ _ _ (constant_geometry k hk hkmax)
  · exact continuous_const
  · exact continuous_iff_continuousAt.mpr (fun t => (constantRadius_derivative k (2*k) t).continuousAt)
  · intro t
    exact hk

theorem taperK_positive_all (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) (t : ℝ) : 0 < taperK k ε t := by
  have ht := clampAngle_bounds ε t hε
  have hh := (taperK_bounds k ε (clampAngle ε t) hk hε ht).1
  rw [taperK_on_interval k ε (clampAngle ε t) ht] at hh
  exact hh

/-- All conclusions of the invariant-domain lemma for the paper's tapered
profile, including coordinate order and the integral size bound. -/
theorem taper_domain (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k) :
    DomainConclusions ε hε (taperProfile k ε hk hkmax hε hεk) := by
  apply domain_conclusions _ _ _ (taper_geometry k ε hk hkmax hε hεk)
  · exact continuous_taperK k ε hk hε
  · exact continuous_iff_continuousAt.mpr (fun t => (taperRadius_derivative k ε hk hε t).continuousAt)
  · exact taperK_positive_all k ε hk hε

end
end SilverAudit.Arc
