-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MoreauRestriction

namespace SilverAudit.Moreau
open Set
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev BlockSpace (E F : Type*) := WithLp 2 (E × F)

def block (x : E) (y : F) : BlockSpace E F := WithLp.toLp 2 (x,y)

theorem block_norm_sq (x y : BlockSpace E F) :
    ‖x-y‖^2=‖x.ofLp.1-y.ofLp.1‖^2+‖x.ofLp.2-y.ofLp.2‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (x.ofLp.1-y.ofLp.1) (x.ofLp.1-y.ofLp.1)+
    inner ℝ (x.ofLp.2-y.ofLp.2) (x.ofLp.2-y.ofLp.2)=_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

/-- A comparison of the actual epigraphs, used when inactive summands are
nonnegative and the completed prefix is bounded below by its flat marginal. -/
def AboveSum (S : Epigraph (BlockSpace E F)) (P : Epigraph E) (Q : Epigraph F) : Prop :=
  ∀ q ∈ S.carrier, ∃ a b : ℝ,
    (q.1.ofLp.1,a) ∈ P.carrier ∧ (q.1.ofLp.2,b) ∈ Q.carrier ∧ a+b ≤ q.2

theorem supports_glued (S : Epigraph (BlockSpace E F)) (P : Epigraph E) (Q : Epigraph F)
    (habove : AboveSum S P Q) (z g : E) (w h : F) (a b : ℝ)
    (hp : Supports P z a g) (hq : Supports Q w b h)
    (hmem : (block z w,a+b) ∈ S.carrier) : Supports S (block z w) (a+b) (block g h) := by
  refine ⟨hmem,fun q hqmem => ?_⟩
  obtain ⟨c,d,hc,hd,hle⟩ := habove q hqmem
  have h1 := hp.2 _ hc
  have h2 := hq.2 _ hd
  change a+b+(inner ℝ g (q.1.ofLp.1-z)+inner ℝ h (q.1.ofLp.2-w)) ≤ q.2
  change a+inner ℝ g (q.1.ofLp.1-z) ≤ c at h1
  change b+inner ℝ h (q.1.ofLp.2-w) ≤ d at h2
  linarith

variable [ProperSpace E] [ProperSpace F] [ProperSpace (BlockSpace E F)]

theorem envelope_glued_lower (S : Epigraph (BlockSpace E F)) (P : Epigraph E) (Q : Epigraph F)
    (habove : AboveSum S P Q) (x : BlockSpace E F) :
    envelope P x.ofLp.1+envelope Q x.ofLp.2 ≤ envelope S x := by
  let q := minimizingPair S x
  obtain ⟨a,b,ha,hb,hle⟩ := habove q (minimizingPair_mem S x)
  have h1 := minimizingPair_min P x.ofLp.1 (q.1.ofLp.1,a) ha
  have h2 := minimizingPair_min Q x.ofLp.2 (q.1.ofLp.2,b) hb
  have he : envelope S x=q.2+(‖x.ofLp.1-q.1.ofLp.1‖^2+‖x.ofLp.2-q.1.ofLp.2‖^2)/2 := by
    change objective x q=_
    rw [objective,block_norm_sq]
  change envelope P x.ofLp.1 ≤ a+‖x.ofLp.1-q.1.ofLp.1‖^2/2 at h1
  change envelope Q x.ofLp.2 ≤ b+‖x.ofLp.2-q.1.ofLp.2‖^2/2 at h2
  linarith

theorem envelope_active_lower (S : Epigraph (BlockSpace E F)) (P : Epigraph E) (Q : Epigraph F)
    (habove : AboveSum S P Q) (x : BlockSpace E F) : envelope Q x.ofLp.2 ≤ envelope S x :=
  (le_add_of_nonneg_left (envelope_nonnegative P x.ofLp.1)).trans (envelope_glued_lower S P Q habove x)

theorem active_block_gradient (S : Epigraph (BlockSpace E F)) (P : Epigraph E) (Q : Epigraph F)
    (habove : AboveSum S P Q) (x : E) (z g : F) (d : ℝ) (hq : Supports Q z d g)
    (hmem : (block (proximal P x) z,(minimizingPair P x).2+d) ∈ S.carrier) :
    gradient S (block x (z+g))=block (gradient P x) g := by
  have hs := supports_glued S P Q habove (proximal P x) (gradient P x) z g _ d
    (minimizingPair_supports P x) hq hmem
  have h := (envelope_interpolates S _ _ _ hs).1
  have he : block (proximal P x) z+block (gradient P x) g=block x (z+g) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change proximal P x+gradient P x=x
      dsimp [gradient]
      abel
    · rfl
  rw [he] at h
  exact h

end
end SilverAudit.Moreau
