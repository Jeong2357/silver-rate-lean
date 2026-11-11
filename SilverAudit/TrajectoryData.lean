-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MoreauScaling
import SilverAudit.AlignedGram

namespace SilverAudit.Trajectory
open SignedPhase
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Actual finite subgradient data, including every prescribed signed update. -/
structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) where
  x : Fin (n+1) → E
  z : Fin (n+1) → E
  g : Fin (n+1) → E
  d : Fin (n+1) → ℝ
  steps : Fin n → ℝ
  split : ∀ i, x i=z i+g i
  update : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • g i.castSucc
  nonnegative : ∀ i, 0 ≤ d i
  origin : ∀ i, d i ≤ inner ℝ (g i) (z i)
  supports : ∀ i j, d i+inner ℝ (g i) (z j-z i) ≤ d j

theorem run_prefix (n : ℕ) (steps : Fin n → ℝ) (grad : E → E) (x : Fin (n+1) → E)
    (hs : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • grad (x i.castSucc))
    (i : Fin (n+1)) : run ((List.ofFn steps).take i.val) grad (x 0)=x i := by
  induction i using Fin.induction with
  | zero => simp [run]
  | succ i ih =>
    change run ((List.ofFn steps).take i.val) grad (x 0)=x i.castSucc at ih
    have hi : i.val < (List.ofFn steps).length := by simpa using i.isLt
    rw [Fin.val_succ,List.take_succ_eq_append_getElem hi,run_append,ih]
    simpa [run] using (hs i).symm

theorem Data.follow (n : ℕ) (D : Data E n) (L : E →ₗ[ℝ] F) (grad : F → F)
    (hg : ∀ i, grad (L (D.x i))=L (D.g i)) (i : Fin (n+1)) :
    run ((List.ofFn D.steps).take i.val) grad (L (D.x 0))=L (D.x i) := by
  apply run_prefix n D.steps grad (fun j => L (D.x j)) _ i
  intro j
  rw [D.update,map_sub,map_smul,hg]

def Data.scale (n : ℕ) (D : Data E n) (a : ℝ) : Data E n where
  x i := a • D.x i
  z i := a • D.z i
  g i := a • D.g i
  d i := a^2*D.d i
  steps := D.steps
  split i := by rw [D.split,smul_add]
  update i := by rw [D.update,smul_sub,smul_comm]
  nonnegative i := mul_nonneg (sq_nonneg a) (D.nonnegative i)
  origin i := by rw [Moreau.inner_scale]; exact mul_le_mul_of_nonneg_left (D.origin i) (sq_nonneg a)
  supports i j := by
    rw [← smul_sub,Moreau.inner_scale,← mul_add]
    exact mul_le_mul_of_nonneg_left (D.supports i j) (sq_nonneg a)

def Data.ofSupports (n : ℕ) (P : Moreau.Epigraph E)
    (x z g : Fin (n+1) → E) (d : Fin (n+1) → ℝ) (steps : Fin n → ℝ)
    (hxs : ∀ i, x i=z i+g i)
    (hupdate : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • g i.castSucc)
    (hs : ∀ i, Moreau.Supports P (z i) (d i) (g i)) : Data E n where
  x := x
  z := z
  g := g
  d := d
  steps := steps
  split := hxs
  update := hupdate
  nonnegative i := P.nonnegative _ (hs i).1
  origin i := by
    have h := (hs i).2 (0,0) P.zero_mem
    simp only [zero_sub,inner_neg_right] at h
    linarith
  supports i j := (hs i).2 _ (hs j).1

def oldEmbedding : E →ₗ[ℝ] WithLp 2 (E × F) where
  toFun := GramRealization.embedOld
  map_add' x y := by apply WithLp.ofLp_injective 2; simp [GramRealization.embedOld]
  map_smul' a x := by apply WithLp.ofLp_injective 2; simp [GramRealization.embedOld]

theorem oldEmbedding_apply (v : E) : oldEmbedding (F := F) v=GramRealization.embedOld v := rfl

theorem oldEmbedding_norm (v : E) : ‖oldEmbedding (F := F) v‖=‖v‖ := by
  have h := GramRealization.embedOld_inner (H := F) v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  change ‖oldEmbedding (F := F) v‖^2=‖v‖^2 at h
  nlinarith [norm_nonneg (oldEmbedding (F := F) v),norm_nonneg v]

end
end SilverAudit.Trajectory
