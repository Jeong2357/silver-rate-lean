-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GapExceptionWeight

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 7000000

/-- At a fixed depth, a descendant has only one ancestor. Assigning a
bad root to an exception and its depth therefore costs at most n+1
copies, independently of the number of binary descendant addresses. -/
theorem ancestor_assignment_budget (V E : Finset (List Bool)) (w : List Bool → ℝ) (n : ℕ)
    (hw : ∀ v,0 ≤ w v)
    (hassign : ∀ v ∈ V,∃ a : List Bool,a.length ≤ n ∧ v++a ∈ E ∧ w v ≤ (4:ℝ)^a.length*w (v++a)) :
    (∑ v ∈ V,w v) ≤ ((n:ℝ)+1)*(4:ℝ)^n*(∑ b ∈ E,w b) := by
  classical
  have hex : ∀ v : V,∃ a : List Bool,a.length ≤ n ∧ v.val++a ∈ E ∧ w v.val ≤ (4:ℝ)^a.length*w (v.val++a) :=
    fun v => hassign v.val v.property
  choose path hpath using hex
  let key : V → List Bool × ℕ := fun v => (v.val++path v,(path v).length)
  have hinj : Function.Injective key := by
    intro v z heq
    have he := congrArg Prod.fst heq
    have hj := congrArg Prod.snd heq
    change v.val++path v=z.val++path z at he
    change (path v).length=(path z).length at hj
    have hlen : v.val.length=z.val.length := by
      have hh := congrArg List.length he
      simp only [List.length_append] at hh
      omega
    have hh := congrArg (fun xs : List Bool => xs.take v.val.length) he
    rw [List.take_left,hlen,List.take_left] at hh
    exact Subtype.ext hh
  let targetWeight : List Bool × ℕ → ℝ := fun q => (4:ℝ)^q.2*w q.1
  have hs := partial_injective_sum_le (Finset.univ : Finset V) (fun _ => True) key
    (E.product (Finset.range (n+1))) targetWeight (fun v hv z hz heq => hinj heq)
    (fun v hv ht => Finset.mem_product.mpr ⟨(hpath v).2.1,Finset.mem_range.mpr (Nat.lt_succ_of_le (hpath v).1)⟩)
    (fun q hq => mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _) (hw q.1))
  simp only [ite_true] at hs
  have hsum : (∑ v : V,w v.val) ≤ ∑ q ∈ E.product (Finset.range (n+1)),targetWeight q := by
    calc
      _ ≤ ∑ v : V,targetWeight (key v) := Finset.sum_le_sum (fun v hv => (hpath v).2.2)
      _ ≤ _ := hs
  have htarget : (∑ q ∈ E.product (Finset.range (n+1)),targetWeight q) ≤
      ((n:ℝ)+1)*(4:ℝ)^n*(∑ b ∈ E,w b) := by
    calc
      _ = ∑ b ∈ E,∑ j ∈ Finset.range (n+1),targetWeight (b,j) :=
        Finset.sum_product E (Finset.range (n+1)) targetWeight
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro b hb
        have hj := Finset.sum_le_sum (s := Finset.range (n+1)) (fun j hj => mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show j ≤ n by have hh := Finset.mem_range.mp hj; omega)) (hw b))
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hj
        dsimp only [targetWeight]
        push_cast at hj
        convert hj using 1 <;> ring
  simpa only [Finset.sum_coe_sort] using hsum.trans htarget

theorem nat_linear_le_two_pow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Nat.cast_succ,pow_succ]
    nlinarith only [ih,Nat.cast_nonneg n (α := ℝ)]

theorem ancestor_depth_loss_bound (n : ℕ) : ((n:ℝ)+1)*(4:ℝ)^n ≤ (8:ℝ)^n := by
  have hh := mul_le_mul_of_nonneg_right (nat_linear_le_two_pow n) (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n)
  rw [← mul_pow] at hh
  norm_num at hh ⊢
  exact hh

end
end SilverAudit.Tiles
