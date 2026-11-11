-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowPlaneExtension

namespace SilverAudit.Shallow
open SignedIntervals SignedPhase
noncomputable section
set_option maxHeartbeats 3800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

theorem first_query_identity (X Y : E) (a H s : ℝ) :
    X-s • firstGradient X Y a H=firstPoint X Y a (1-(s+1)/H)+firstGradient X Y a H := by
  simp only [firstGradient,firstPoint,div_eq_mul_inv]
  module

theorem second_query_identity (Y : E) (a u s : ℝ) :
    -a • Y-s • secondGradient Y a u=-(a*(1-(s+1)/u)) • Y+secondGradient Y a u := by
  simp only [secondGradient,div_eq_mul_inv]
  module

/-- Literal signed GD through the two new constant-gradient phases and
every retained suffix query. This uses the original signed gap sums and
running maxima, with no replacement or positivity restriction on steps. -/
theorem two_phase_run {n : ℕ} (D : Trajectory.Data E n) (S : Moreau.Epigraph E) (X Y : E)
    (a H t k u ell ε b c : ℝ) (U V : List ℝ)
    (ht : 0<t) (hk : 0<k) (hu : 0<u) (hell : ell ≠ 0) (ha : a=u/ell) (ha0 : 0 ≤ a)
    (hH : H=t+k) (hU : 1+prefixMax U=t) (hV : 1+prefixMax V=u)
    (hneg : negativeMass U ≤ ε) (hsumU : U.sum+b=H) (hsumV : V.sum+c=u+ell) (hstart : D.x 0=Y)
    (hfirst : ∀ v : ℝ,k/H ≤ v → v ≤ 1+ε/H →
      ∃ d : ℝ,Moreau.Supports S (firstPoint X Y a v) d (firstGradient X Y a H))
    (hsecond : ∀ s : ℝ,0 ≤ s → ∃ d : ℝ,Moreau.Supports S (-s • Y) d (secondGradient Y a u))
    (hdata : ∀ i,Moreau.Supports S (D.z i) (D.d i) (D.g i)) :
    (∀ p : List ℝ,p.IsPrefix U → Moreau.gradient S (X-p.sum • firstGradient X Y a H)=firstGradient X Y a H) ∧
    (∀ p : List ℝ,p.IsPrefix V → Moreau.gradient S (-a • Y-p.sum • secondGradient Y a u)=secondGradient Y a u) ∧
    run (U++[b]) (Moreau.gradient S) X=-a • Y ∧
    run ((U++[b])++(V++[c])) (Moreau.gradient S) X=Y ∧
    ∀ i : Fin (n+1),
      run (((U++[b])++(V++[c]))++(List.ofFn D.steps).take i.val) (Moreau.gradient S) X=D.x i ∧
      Moreau.gradient S (D.x i)=D.g i ∧ Moreau.envelope S (D.x i)=D.d i+‖D.g i‖^2/2 := by
  have hHpos : 0<H := by linarith
  have hfirstgrad : ∀ p : List ℝ,p.IsPrefix U →
      Moreau.gradient S (X-p.sum • firstGradient X Y a H)=firstGradient X Y a H := by
    intro p hp
    have hlo := prefix_sum_lower p U hp
    have hhi := prefix_sum_le_prefixMax p U hp
    have hvlow : k/H ≤ 1-(p.sum+1)/H := by
      apply (div_le_iff₀ hHpos).mpr
      have heq : (1-(p.sum+1)/H)*H=H-(p.sum+1) := by field_simp <;> ring
      rw [heq]
      linarith only [hhi,hU,hH]
    have hvhi : 1-(p.sum+1)/H ≤ 1+ε/H := by
      have hh := div_le_div_of_nonneg_right (show -(p.sum+1) ≤ ε by linarith only [hlo,hneg]) hHpos.le
      rw [neg_div] at hh
      linarith only [hh]
    obtain ⟨d,hd⟩ := hfirst _ hvlow hvhi
    rw [first_query_identity X Y a H p.sum]
    exact (Moreau.envelope_interpolates S _ _ d hd).1
  have hsecondgrad : ∀ p : List ℝ,p.IsPrefix V →
      Moreau.gradient S (-a • Y-p.sum • secondGradient Y a u)=secondGradient Y a u := by
    intro p hp
    have hhi := prefix_sum_le_prefixMax p V hp
    have hcoeff : 0 ≤ a*(1-(p.sum+1)/u) :=
      mul_nonneg ha0 (by have hh := (div_le_one hu).mpr (show p.sum+1 ≤ u by linarith only [hhi,hV]); linarith only [hh])
    obtain ⟨d,hd⟩ := hsecond _ hcoeff
    rw [second_query_identity Y a u p.sum]
    exact (Moreau.envelope_interpolates S _ _ d hd).1
  have hboundary := two_gradient_boundary X Y a H u ell hHpos.ne' hu.ne' ha hell
  have hrunU : run (U++[b]) (Moreau.gradient S) X=-a • Y := by
    rw [run_gap_checkpoint U b _ X (firstGradient X Y a H) hfirstgrad,hsumU]
    exact hboundary.1
  have hrunUV : run ((U++[b])++(V++[c])) (Moreau.gradient S) X=Y := by
    rw [run_append,hrunU,run_gap_checkpoint V c _ (-a • Y) (secondGradient Y a u) hsecondgrad,hsumV]
    rw [← hboundary.1]
    exact hboundary.2
  refine ⟨hfirstgrad,hsecondgrad,hrunU,hrunUV,fun i => ?_⟩
  have hvalues : ∀ j,Moreau.gradient S (D.x j)=D.g j ∧ Moreau.envelope S (D.x j)=D.d j+‖D.g j‖^2/2 := by
    intro j
    rw [D.split j]
    exact Moreau.envelope_interpolates S _ _ _ (hdata j)
  refine ⟨?_,hvalues i⟩
  rw [run_append,hrunUV,← hstart]
  exact D.follow n (LinearMap.id : E →ₗ[ℝ] E) (Moreau.gradient S) (fun j => (hvalues j).1) i

end
end SilverAudit.Shallow
