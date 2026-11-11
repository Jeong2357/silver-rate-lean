-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MoreauSmooth
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace SilverAudit.Moreau
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def restrict (P : Epigraph E) (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K) :
    Epigraph E where
  carrier := P.carrier ∩ (K ×ˢ univ)
  closed := P.closed.inter (hc.prod isClosed_univ)
  convex := P.convex.inter (hv.prod convex_univ)
  nonnegative p hp := P.nonnegative p hp.1
  zero_mem := ⟨P.zero_mem,hz,mem_univ _⟩
  upward p hp t ht := ⟨P.upward p hp.1 t ht,hp.2.1,mem_univ _⟩

theorem supports_restrict (P : Epigraph E) (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K)
    (hz : (0 : E) ∈ K) (z g : E) (d : ℝ) (hs : Supports P z d g) (hK : z ∈ K) :
    Supports (restrict P K hc hv hz) z d g :=
  ⟨⟨hs.1,hK,mem_univ _⟩,fun q hq => hs.2 q hq.1⟩

theorem restricted_proximal_mem [ProperSpace E] (P : Epigraph E) (K : Set E)
    (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K) (x : E) :
    proximal (restrict P K hc hv hz) x ∈ K :=
  (minimizingPair_mem (restrict P K hc hv hz) x).2.1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev SplitSpace (F : Type*) := WithLp 2 (ℝ × F)
def eraseFirst (v : SplitSpace F) : SplitSpace F := WithLp.toLp 2 (0,v.ofLp.2)

theorem split_norm_sq (x y : SplitSpace F) :
    ‖x-y‖^2=(x.ofLp.1-y.ofLp.1)^2+‖x.ofLp.2-y.ofLp.2‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (x.ofLp.1-y.ofLp.1) (x.ofLp.1-y.ofLp.1)+
    inner ℝ (x.ofLp.2-y.ofLp.2) (x.ofLp.2-y.ofLp.2)=_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp only [Real.norm_eq_abs,sq_abs]

theorem eraseFirst_objective (x : SplitSpace F) (hx : x.ofLp.1=0) (p : SplitSpace F × ℝ) :
    objective x p=objective x (eraseFirst p.1,p.2)+(p.1.ofLp.1)^2/2 := by
  simp only [objective,split_norm_sq,hx,eraseFirst,WithLp.ofLp_toLp,sub_zero,zero_sub,neg_sq]
  ring

/-- If setting the first coordinate to zero never increases the potential,
every actual proximal minimizer at a point with first coordinate zero has the
same zero coordinate. This also freezes that gradient coordinate. -/
theorem frozen_first_coordinate [ProperSpace (SplitSpace F)] (P : Epigraph (SplitSpace F))
    (hfreeze : ∀ p ∈ P.carrier, (eraseFirst p.1,p.2) ∈ P.carrier)
    (x : SplitSpace F) (hx : x.ofLp.1=0) :
    (proximal P x).ofLp.1=0 ∧ (gradient P x).ofLp.1=0 := by
  have hm := minimizingPair_min P x (eraseFirst (proximal P x),(minimizingPair P x).2)
    (hfreeze _ (minimizingPair_mem P x))
  have he := eraseFirst_objective x hx (minimizingPair P x)
  have he' : envelope P x=objective x (eraseFirst (proximal P x),(minimizingPair P x).2)+
      ((proximal P x).ofLp.1)^2/2 := he
  have hz : (proximal P x).ofLp.1=0 := by nlinarith [sq_nonneg ((proximal P x).ofLp.1)]
  refine ⟨hz,?_⟩
  change x.ofLp.1-(proximal P x).ofLp.1=0
  rw [hx,hz,sub_self]

end
end SilverAudit.Moreau
