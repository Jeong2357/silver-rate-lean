-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcDomainLemma
import SilverAudit.InverseTrace

namespace SilverAudit.Arc
open Set SignedIntervals
noncomputable section
set_option maxHeartbeats 800000

theorem arc_trace (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hg : Geometry ε P) (hd : DomainConclusions ε hε P) (n : ℕ) (steps : Fin n → ℝ) :
    ∃ X W : ℝ, 0 < X ∧ 0 < W ∧ ∃ R : Fin (n+1) → Plane,
    (∀ i, R i ∈ P.domain) ∧ R (Fin.last n)=P.point (terminalAngle ε) ∧
    (∀ i : Fin n, R i.succ=R i.castSucc-steps i • arcProject ε hε P (R i.castSucc)) ∧
    R 0 ≠ 0 ∧ (R 0) 0 ≤ X+P.r 0*prefixMax (List.ofFn steps) ∧
    (∀ i, 0 ≤ (R i) 0 ∧ 0 ≤ (R i) 1 ∧ (R i) 1 ≤ W) ∧
    (∀ i, 0 ≤ (R i-arcProject ε hε P (R i)) 0 ∧ 0 ≤ (R i-arcProject ε hε P (R i)) 1) ∧
    W ≤ P.r 0*terminalAngle ε*Real.exp (∫ s in 0..terminalAngle ε, 1/P.k s) ∧ X=P.r 0+W/P.k 0 := by
  obtain ⟨hclosed,hconv,hquad,hterminal,hinv,horder,X,W,hX,hW,hheight,hright,hsize,hXeq⟩ := hd
  obtain ⟨R,hR,hend,hstep⟩ := InverseTrace.exists_trace P.domain (arcProject ε hε P)
    hinv n steps (P.point (terminalAngle ε)) hterminal
  have hcap : (P.point (terminalAngle ε)) 0 ≤ X := by
    have hk := P.curvature_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
    have hc := P.hull_support 0 ⟨le_rfl,P.theta_nonnegative⟩ (P.point (terminalAngle ε))
      (P.point_mem_hull _ ⟨P.theta_nonnegative,le_rfl⟩)
    change inner ℝ (Arc.normal (P.k 0) 0) (P.point (terminalAngle ε)) ≤ P.r 0 at hc
    simp only [Arc.normal,Real.cos_zero,Real.sin_zero,mul_zero,sub_zero,mul_one,zero_add,inner_vec_left] at hc
    have hn := (hquad _ hterminal).2
    have hpos : 0 ≤ W/P.k 0 := div_nonneg hW.le hk.le
    rw [hXeq]
    nlinarith [mul_nonneg hk.le hn]
  have hp : (R 0) 0 ≤ X+P.r 0*prefixMax (List.ofFn steps) := by
    apply InverseTrace.prefix_barrier_bound n steps (fun i => (R i) 0)
      (fun i => (arcProject ε hε P (R i.castSucc)) 0) X (P.r 0)
      (P.radius_positive 0 ⟨le_rfl,P.theta_nonnegative⟩).le
    · intro i
      have hh := congrArg (fun v : Plane => v 0) (hstep i)
      exact hh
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
  refine ⟨X,W,hX,hW,R,hR,hend,hstep,hnonzero,hp,fun i => ?_,fun i => horder _ (hR i),hsize,hXeq⟩
  exact ⟨(hquad _ (hR i)).1,(hquad _ (hR i)).2,hheight _ (hR i)⟩

end
end SilverAudit.Arc
