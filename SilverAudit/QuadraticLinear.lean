-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.Quadratic

namespace SilverAudit.Q2
open scoped BigOperators

def sum (n : ℕ) (f : Fin n → Q2) : Q2 :=
  (List.finRange n).foldr (fun i a => f i + a) 0

theorem real_fold {α : Type*} (l : List α) (f : α → Q2) :
    (l.foldr (fun i a => f i + a) 0).real = (l.map (fun i => (f i).real)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem real_sum {n : ℕ} (f : Fin n → Q2) :
    (sum n f).real = ∑ i, (f i).real := by
  rw [sum, real_fold]
  rw [← List.ofFn_id, List.map_ofFn]
  exact List.sum_ofFn

end SilverAudit.Q2
