-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveGainLemma

namespace SilverAudit.SignedIntervals
noncomputable section
set_option maxHeartbeats 2800000

theorem prefixMax_mono_prefix {xs ys : List ℝ} (h : xs <+: ys) : prefixMax xs ≤ prefixMax ys := by
  obtain ⟨zs,rfl⟩ := h
  rw [prefixMax_append]
  exact le_max_left _ _

def recordIncrement (xs : List ℝ) (i : ℕ) : ℝ := prefixMax (xs.take (i+1))-prefixMax (xs.take i)

def recordIncrements (xs : List ℝ) : List ℝ := List.ofFn (fun i : Fin xs.length => recordIncrement xs i.val)

theorem recordIncrement_nonneg (xs : List ℝ) (i : ℕ) : 0 ≤ recordIncrement xs i := by
  apply sub_nonneg.mpr
  exact prefixMax_mono_prefix (List.take_prefix_take_left (by omega))

theorem recordIncrements_nonneg (xs : List ℝ) : ∀ b ∈ recordIncrements xs,0 ≤ b := by
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  exact recordIncrement_nonneg xs i.val

theorem recordIncrements_length (xs : List ℝ) : (recordIncrements xs).length=xs.length := by
  exact List.length_ofFn

theorem recordIncrement_identity (xs : List ℝ) (i : Fin xs.length) :
    xs[i.val]=recordIncrement xs i.val+drawdown (xs.take i.val)-drawdown (xs.take (i.val+1)) := by
  unfold recordIncrement drawdown
  rw [List.take_succ_eq_append_getElem i.isLt,List.sum_append,List.sum_singleton]
  ring

theorem recordIncrements_sum (xs : List ℝ) : (recordIncrements xs).sum=prefixMax xs := by
  unfold recordIncrements
  rw [List.sum_ofFn,Fin.sum_univ_eq_sum_range (recordIncrement xs) xs.length]
  have hid : (∑ i ∈ Finset.range xs.length,recordIncrement xs i)=
      -(∑ i ∈ Finset.range xs.length,(prefixMax (xs.take i)-prefixMax (xs.take (i+1)))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold recordIncrement
    ring
  rw [hid,SilverAudit.Bands.sum_state_differences (fun i => prefixMax (xs.take i)) xs.length]
  simp only [List.take_zero,prefixMax,List.take_length,zero_sub,neg_neg]

theorem record_corrected_block_sum (xs : List ℝ) (h : ℝ) :
    (recordIncrements xs++[h-drawdown xs]).sum=(xs++[h]).sum := by
  rw [List.sum_append,List.sum_append,List.sum_singleton,List.sum_singleton,recordIncrements_sum]
  unfold drawdown
  ring

end
end SilverAudit.SignedIntervals
