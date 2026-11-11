-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcTrace
import SilverAudit.TaperAsymptotic

namespace SilverAudit.Arc
open Set SignedIntervals
noncomputable section
set_option maxHeartbeats 800000

theorem arc_trace_with_caps (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hg : Geometry ε P) (hd : DomainConclusions ε hε P) (X W : ℝ)
    (hX : P.r 0 ≤ X) (hheight : ∀ R ∈ P.domain, R 1 ≤ W)
    (hright : ∀ R ∈ P.domain, X ≤ R 0 → arcProject ε hε P R=P.point 0)
    (n : ℕ) (steps : Fin n → ℝ) :
    ∃ R : Fin (n+1) → Plane, (∀ i, R i ∈ P.domain) ∧ R (Fin.last n)=P.point (terminalAngle ε) ∧
    (∀ i : Fin n, R i.succ=R i.castSucc-steps i • arcProject ε hε P (R i.castSucc)) ∧
    R 0 ≠ 0 ∧ (R 0) 0 ≤ X+P.r 0*prefixMax (List.ofFn steps) ∧
    (∀ i, 0 ≤ (R i) 0 ∧ 0 ≤ (R i) 1 ∧ (R i) 1 ≤ W) ∧
    (∀ i, 0 ≤ (R i-arcProject ε hε P (R i)) 0 ∧ 0 ≤ (R i-arcProject ε hε P (R i)) 1) := by
  obtain ⟨_,_,hquad,hterminal,hinv,horder,_⟩ := hd
  obtain ⟨R,hR,hend,hstep⟩ := InverseTrace.exists_trace P.domain (arcProject ε hε P)
    hinv n steps (P.point (terminalAngle ε)) hterminal
  have hcap : (P.point (terminalAngle ε)) 0 ≤ X := by
    have hk := P.curvature_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
    have hc := P.hull_support 0 ⟨le_rfl,P.theta_nonnegative⟩ (P.point (terminalAngle ε))
      (P.point_mem_hull _ ⟨P.theta_nonnegative,le_rfl⟩)
    change inner ℝ (Arc.normal (P.k 0) 0) (P.point (terminalAngle ε)) ≤ P.r 0 at hc
    simp only [Arc.normal,Real.cos_zero,Real.sin_zero,mul_zero,sub_zero,mul_one,zero_add,inner_vec_left] at hc
    have hn := (hquad _ hterminal).2
    nlinarith [mul_nonneg hk.le hn]
  have hp : (R 0) 0 ≤ X+P.r 0*prefixMax (List.ofFn steps) := by
    apply InverseTrace.prefix_barrier_bound n steps (fun i => (R i) 0)
      (fun i => (arcProject ε hε P (R i.castSucc)) 0) X (P.r 0)
      (P.radius_positive 0 ⟨le_rfl,P.theta_nonnegative⟩).le
    · intro i
      exact congrArg (fun v : Plane => v 0) (hstep i)
    · intro i hi
      rw [hright (R i.castSucc) (hR i.castSucc) hi.le,P.initial_point]
      rfl
    · rw [hend]
      exact hcap
  have hnonzero : R 0 ≠ 0 := by
    apply InverseTrace.trace_initial_nonzero n steps (arcProject ε hε P)
      (arcProject_of_mem ε hε P 0 P.zero_mem_hull) R hstep
    rw [hend,hg.2.2.2.1]
    intro hz
    have h := congrArg (fun v : Plane => v 1) hz
    change (1 : ℝ)=0 at h
    norm_num at h
  exact ⟨R,hR,hend,hstep,hnonzero,hp,fun i => ⟨(hquad _ (hR i)).1,(hquad _ (hR i)).2,hheight _ (hR i)⟩,
    fun i => horder _ (hR i)⟩

theorem canonical_taper_local (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k)
    (n : ℕ) (steps : Fin n → ℝ) (b : ℝ) :
    ∃ X₀ W₀ : ℝ, 0 ≤ X₀ ∧ 0 ≤ W₀ ∧ W₀ ≤ taperHeight k ε ∧
      X₀ ≤ taperThreshold k ε+taperRadius k ε 0*prefixMax (List.ofFn steps) ∧
      0 < X₀+W₀/ε ∧
      ∀ D : ℝ, X₀+W₀/ε ≤ D →
        Nonempty (LocalWitness ε n steps b D X₀ W₀ (taperHeight k ε) (taperRadius k ε 0)) := by
  let P := taperProfile k ε hk hkmax hε hεk
  have hc := canonical_taper_domain k ε hk hkmax hε hεk
  have hX : P.r 0 ≤ taperThreshold k ε := by
    have hh := div_nonneg hc.2.1.le hk.le
    change taperRadius k ε 0 ≤ taperRadius k ε 0+taperHeight k ε/k
    linarith
  obtain ⟨R,hR,hend,hstep,hne,hprefix,hquad,horder⟩ := arc_trace_with_caps ε hε P
    (taper_geometry k ε hk hkmax hε hεk) (taper_domain k ε hk hkmax hε hεk)
    (taperThreshold k ε) (taperHeight k ε) hX hc.2.2.1 hc.2.2.2 n steps
  refine ⟨(R 0) 0,(R 0) 1,(hquad 0).1,(hquad 0).2.1,(hquad 0).2.2,hprefix,
    initial_cost_positive ε hε (R 0) (hquad 0).1 (hquad 0).2.1 hne,?_⟩
  intro D hD
  exact build_local_witness ε hε P (taper_geometry k ε hk hkmax hε hεk) n steps b R hR hend hstep hne horder
    (taperHeight k ε) hc.2.1 (fun i => (hquad i).2.2) D hD

end
end SilverAudit.Arc
