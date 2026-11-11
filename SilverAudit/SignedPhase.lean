-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MoreauSegment
import SilverAudit.SignedIntervals

namespace SilverAudit.SignedPhase
open SignedIntervals
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def run (h : List ℝ) (grad : E → E) (x : E) : E :=
  h.foldl (fun y a => y-a • grad y) x

theorem run_append (h k : List ℝ) (grad : E → E) (x : E) :
    run (h++k) grad x=run k grad (run h grad x) := by simp only [run,List.foldl_append]

theorem run_chain (n : ℕ) (blocks : Fin n → List ℝ) (grad : E → E) (x : Fin (n+1) → E)
    (hs : ∀ i : Fin n, run (blocks i) grad (x i.castSucc)=x i.succ) :
    run (List.ofFn blocks).flatten grad (x 0)=x (Fin.last n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,run_append]
    have h0 : run (blocks 0) grad (x 0)=x 1 := hs 0
    rw [h0]
    exact ih (fun i => blocks i.succ) (fun i => x i.succ) (fun i => hs i.succ)

theorem run_chain_prefix (n : ℕ) (blocks : Fin n → List ℝ) (grad : E → E) (x : Fin (n+1) → E)
    (hs : ∀ i : Fin n, run (blocks i) grad (x i.castSucc)=x i.succ) (i : Fin (n+1)) :
    run ((List.ofFn blocks).take i.val).flatten grad (x 0)=x i := by
  induction i using Fin.induction with
  | zero => simp [run]
  | succ i ih =>
    change run ((List.ofFn blocks).take i.val).flatten grad (x 0)=x i.castSucc at ih
    have hi : i.val < (List.ofFn blocks).length := by simpa using i.isLt
    rw [Fin.val_succ,List.take_succ_eq_append_getElem hi,List.flatten_append,run_append,ih]
    simpa using hs i

theorem run_trace (n : ℕ) (steps : Fin n → ℝ) (grad : E → E) (x : Fin (n+1) → E)
    (hs : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • grad (x i.castSucc)) :
    run (List.ofFn steps) grad (x 0)=x (Fin.last n) := by
  have h := run_chain n (fun i => [steps i]) grad x (fun i => (hs i).symm)
  have he : (List.ofFn (fun i => [steps i])).flatten=List.ofFn steps := by
    clear h hs x
    induction n with
    | zero => simp
    | succ n ih => simp only [List.ofFn_succ,List.flatten_cons,List.singleton_append]; rw [ih]
  simpa only [he] using h

theorem negativeMass_nonnegative (h : List ℝ) : 0 ≤ negativeMass h := by
  unfold negativeMass
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact le_max_right _ _)

theorem negativeMass_append (h k : List ℝ) :
    negativeMass (h++k)=negativeMass h+negativeMass k := by
  simp [negativeMass,List.map_append,List.sum_append]

theorem prefix_sum_lower (p h : List ℝ) (hp : p.IsPrefix h) : -negativeMass h ≤ p.sum := by
  have hi := negativeMass_identity p
  have hpos := positiveMass_nonneg p
  obtain ⟨k,rfl⟩ := List.prefix_iff_exists_eq_append.mp hp
  rw [negativeMass_append]
  dsimp [drawdown] at hi
  linarith [negativeMass_nonnegative k]

theorem run_constant_prefix (h : List ℝ) (grad : E → E) (x G : E)
    (hg : ∀ p : List ℝ, p.IsPrefix h → grad (x-p.sum • G)=G) :
    run h grad x=x-h.sum • G := by
  induction h generalizing x with
  | nil => simp [run]
  | cons a h ih =>
    have h0 : grad x=G := by simpa using hg [] List.nil_prefix
    have ht : ∀ p : List ℝ, p.IsPrefix h → grad ((x-a • G)-p.sum • G)=G := by
      intro p hp
      have hh := hg (a::p) (List.cons_prefix_cons.mpr ⟨rfl,hp⟩)
      have he : x-a • G-p.sum • G=x-(a::p).sum • G := by simp only [List.sum_cons]; module
      simpa only [he] using hh
    change run h grad (x-a • grad x)=_
    rw [h0,ih _ ht]
    simp only [List.sum_cons]
    module

theorem run_gap_checkpoint (h : List ℝ) (step : ℝ) (grad : E → E) (x G : E)
    (hg : ∀ p : List ℝ, p.IsPrefix h → grad (x-p.sum • G)=G) :
    run (h++[step]) grad x=x-(h.sum+step) • G := by
  have hr := run_constant_prefix h grad x G hg
  have he := hg h (List.prefix_refl h)
  change (h++[step]).foldl (fun y a => y-a • grad y) x=_
  rw [List.foldl_append]
  change run h grad x-step • grad (run h grad x)=_
  rw [hr,he]
  module

theorem phase_gradients [ProperSpace E] (P : Moreau.Epigraph E) (h : List ℝ) (x G : E) (d : ℝ)
    (hl : Moreau.Supports P (x-G-(-negativeMass h) • G)
      (d-(-negativeMass h)*inner ℝ G G) G)
    (hr : Moreau.Supports P (x-G-prefixMax h • G)
      (d-prefixMax h*inner ℝ G G) G) :
    ∀ p : List ℝ, p.IsPrefix h → Moreau.gradient P (x-p.sum • G)=G := by
  intro p hp
  exact (Moreau.gradient_on_line P x G G d (-negativeMass h) (prefixMax h) p.sum
    (prefix_sum_lower p h hp) (prefix_sum_le_prefixMax p h hp) hl hr).1

/-- Every intermediate query in an arbitrary signed gap remains on the same
Moreau branch, and its checkpoint produces the prescribed total displacement. -/
theorem signed_phase [ProperSpace E] (P : Moreau.Epigraph E) (h : List ℝ)
    (step : ℝ) (x G : E) (d : ℝ)
    (hl : Moreau.Supports P (x-G-(-negativeMass h) • G)
      (d-(-negativeMass h)*inner ℝ G G) G)
    (hr : Moreau.Supports P (x-G-prefixMax h • G)
      (d-prefixMax h*inner ℝ G G) G) :
    (∀ p : List ℝ, p.IsPrefix h → Moreau.gradient P (x-p.sum • G)=G) ∧
    run (h++[step]) (Moreau.gradient P) x=x-(h.sum+step) • G := by
  have hg := phase_gradients P h x G d hl hr
  exact ⟨hg,run_gap_checkpoint h step (Moreau.gradient P) x G hg⟩

end
end SilverAudit.SignedPhase
