-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcLocalWitness

namespace SilverAudit.Arc
open Set SignedIntervals
noncomputable section

theorem LocalWitness.potential_properties (ε : ℝ) (n : ℕ) (steps : Fin n → ℝ)
    (b D X₀ W₀ W c : ℝ) (A : LocalWitness ε n steps b D X₀ W₀ W c) :
    let ψ := Moreau.planeMaximum A.rows
    let P := Moreau.planeEpigraph A.rows A.offsets
    Continuous ψ ∧ ConvexOn ℝ univ ψ ∧ ψ 0=0 ∧ (∀ x, 0 ≤ ψ x) ∧
    ConvexOn ℝ univ (Moreau.envelope P) ∧
    (∀ x, HasGradientAt (Moreau.envelope P) (Moreau.gradient P x) x) ∧
    (∀ x y, ‖Moreau.gradient P x-Moreau.gradient P y‖ ≤ ‖x-y‖) :=
  ⟨Moreau.planeMaximum_continuous _,Moreau.planeMaximum_convex _,Moreau.planeMaximum_zero _ A.offsets,
    Moreau.planeMaximum_nonnegative _,Moreau.envelope_convex _,Moreau.envelope_hasGradientAt _,Moreau.gradient_lipschitz _⟩

theorem LocalWitness.run (ε : ℝ) (n : ℕ) (steps : Fin n → ℝ)
    (b D X₀ W₀ W c : ℝ) (A : LocalWitness ε n steps b D X₀ W₀ W c) :
    SignedPhase.run (List.ofFn steps++[b])
      (Moreau.gradient (Moreau.planeEpigraph A.rows A.offsets)) (vec 1 0)=A.data.x (Fin.last (n+1)) := by
  have hs (i : Fin (n+1)) : A.data.x i.succ=A.data.x i.castSucc-A.data.steps i •
      Moreau.gradient (Moreau.planeEpigraph A.rows A.offsets) (A.data.x i.castSucc) := by
    rw [(A.smoothValues i.castSucc).1]
    exact A.data.update i
  have h := SignedPhase.run_trace (n+1) A.data.steps _ A.data.x hs
  rw [A.initial,A.schedule,List.ofFn_succ_last] at h
  simpa only [Fin.snoc_castSucc,Fin.snoc_last] using h

/-- The full local-arc lemma, with all denominator choices made after the
schedule-dependent initial inverse point has been fixed. -/
theorem local_arc (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hg : Geometry ε P) (hd : DomainConclusions ε hε P) (n : ℕ) (steps : Fin n → ℝ)
    (b : ℝ) (hb : 1 < b) :
    ∃ X W : ℝ, 0 < X ∧ 0 < W ∧
    W ≤ P.r 0*terminalAngle ε*Real.exp (∫ s in 0..terminalAngle ε, 1/P.k s) ∧ X=P.r 0+W/P.k 0 ∧
    ∃ X₀ W₀ : ℝ, 0 ≤ X₀ ∧ 0 ≤ W₀ ∧ W₀ ≤ W ∧
      X₀ ≤ X+P.r 0*prefixMax (List.ofFn steps) ∧
      ∀ D : ℝ, X₀+W₀/ε ≤ D → Nonempty (LocalWitness ε n steps b D X₀ W₀ W (P.r 0)) := by
  obtain ⟨X,W,hX,hW,R,hR,hend,hupdate,hne,hprefix,hquad,horder,hsize,hXeq⟩ := arc_trace ε hε P hg hd n steps
  refine ⟨X,W,hX,hW,hsize,hXeq,(R 0) 0,(R 0) 1,(hquad 0).1,(hquad 0).2.1,
    (hquad 0).2.2,hprefix,fun D hD => ?_⟩
  exact build_local_witness ε hε P hg n steps b R hR hend hupdate hne horder W hW (fun i => (hquad i).2.2) D hD

theorem constant_local_arc (k : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (n : ℕ) (steps : Fin n → ℝ) (b : ℝ) (hb : 1 < b) :
    ∃ X W : ℝ, 0 < X ∧ 0 < W ∧
    ∃ X₀ W₀ : ℝ, 0 ≤ X₀ ∧ 0 ≤ W₀ ∧ W₀ ≤ W ∧
      X₀ ≤ X+constantRadius k (2*k) 0*prefixMax (List.ofFn steps) ∧
      ∀ D : ℝ, X₀+W₀/(2*k) ≤ D →
        Nonempty (LocalWitness (2*k) n steps b D X₀ W₀ W (constantRadius k (2*k) 0)) := by
  obtain ⟨X,W,hX,hW,_,_,X₀,W₀,hx,hw,hWW,hbound,hfam⟩ :=
    local_arc (2*k) (by positivity) _ (constant_geometry k hk hkmax) (constant_domain k hk hkmax) n steps b hb
  exact ⟨X,W,hX,hW,X₀,W₀,hx,hw,hWW,hbound,hfam⟩

theorem taper_local_arc (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k)
    (n : ℕ) (steps : Fin n → ℝ) (b : ℝ) (hb : 1 < b) :
    ∃ X W : ℝ, 0 < X ∧ 0 < W ∧
    ∃ X₀ W₀ : ℝ, 0 ≤ X₀ ∧ 0 ≤ W₀ ∧ W₀ ≤ W ∧
      X₀ ≤ X+taperRadius k ε 0*prefixMax (List.ofFn steps) ∧
      ∀ D : ℝ, X₀+W₀/ε ≤ D →
        Nonempty (LocalWitness ε n steps b D X₀ W₀ W (taperRadius k ε 0)) := by
  obtain ⟨X,W,hX,hW,_,_,X₀,W₀,hx,hw,hWW,hbound,hfam⟩ :=
    local_arc ε hε _ (taper_geometry k ε hk hkmax hε hεk) (taper_domain k ε hk hkmax hε hεk) n steps b hb
  exact ⟨X,W,hX,hW,X₀,W₀,hx,hw,hWW,hbound,hfam⟩

end
end SilverAudit.Arc
