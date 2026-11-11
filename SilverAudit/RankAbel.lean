-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleRanks
import SilverAudit.SplitAccounting

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

theorem sum_state_differences (P : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (P j-P (j+1)))=P 0-P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem weighted_log_differences (w L : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), w j*(L j-L (j+1)))=
      w 0*L 0-w n*L (n+1)-(∑ j ∈ Finset.range n, (w j-w (j+1))*L (j+1)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

theorem rank_weight_drift (w : ℕ → ℝ) (n : ℕ) (offset : ℝ) :
    w n*((n : ℝ)+1+offset)+(∑ j ∈ Finset.range n, (w j-w (j+1))*((j : ℝ)+1+offset))=
      (1+offset)*w 0+(∑ j ∈ Finset.range n,w (j+1)) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast
    have h := ih
    nlinarith

/-- Exact finite Abel accounting for split excesses. -/
theorem rank_energy_abel_identity (P L w E : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hstep : ∀ j < n+1, P j-P (j+1)=C*w j*(L j-L (j+1))-E j) :
    P 0-C*w 0*L 0+(∑ j ∈ Finset.range (n+1),E j)=
      P (n+1)-C*(w n*L (n+1)+(∑ j ∈ Finset.range n,(w j-w (j+1))*L (j+1))) := by
  have hsum := Finset.sum_congr (s₁ := Finset.range (n+1)) rfl (fun j hj => hstep j (Finset.mem_range.mp hj))
  rw [sum_state_differences,Finset.sum_sub_distrib] at hsum
  have hweighted := weighted_log_differences w L n
  have hfact : (∑ j ∈ Finset.range (n+1),C*w j*(L j-L (j+1)))=
      C*(∑ j ∈ Finset.range (n+1),w j*(L j-L (j+1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfact,hweighted] at hsum
  nlinarith

end
end SilverAudit.Bands
