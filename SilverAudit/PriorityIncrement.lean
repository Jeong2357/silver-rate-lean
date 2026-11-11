-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TreeCutTelescoping

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2400000

theorem sum_priority_increment {α : Type*} (S : Finset α) (rank : α → ℕ) (f : α → ℝ)
    (p : α) (hp : p ∈ S) (hinj : Set.InjOn rank (S : Set α)) :
    (∑ q ∈ S,if rank q<rank p+1 then f q else 0)-
      (∑ q ∈ S,if rank q<rank p then f q else 0)=f p := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hh : (∑ q ∈ S,((if rank q<rank p+1 then f q else 0)-
      (if rank q<rank p then f q else 0)))=
      (if rank p<rank p+1 then f p else 0)-(if rank p<rank p then f p else 0) := by
    apply Finset.sum_eq_single p
    · intro q hq hqp
      have hne : rank q ≠ rank p := fun heq => hqp (hinj hq hp heq)
      by_cases hlt : rank q<rank p
      · simp only [if_pos hlt,if_pos (by omega : rank q<rank p+1),sub_self]
      · have hlt' : ¬ rank q<rank p+1 := by omega
        simp only [if_neg hlt,if_neg hlt',sub_self]
    · intro hn
      exact False.elim (hn hp)
  simpa using hh

end
end SilverAudit.Bands
