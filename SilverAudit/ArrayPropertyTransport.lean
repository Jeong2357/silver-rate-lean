-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianPositivePart
import Mathlib.Data.List.OfFn

namespace SilverAudit.Bands
noncomputable section

/-- Equality of the actual schedules transports an arbitrary dependent finite
array proposition, including its index type and all occurrences of its length. -/
theorem array_property_of_schedule_eq (P : (n : ℕ) → (Fin n → ℝ) → Prop)
    {m n : ℕ} {h : Fin m → ℝ} {g : Fin n → ℝ}
    (heq : List.ofFn h=List.ofFn g) (hp : P m h) : P n g := by
  have hpair := List.ofFn_inj'.mp heq
  exact Eq.mp (congrArg (fun pair : Σ k,Fin k → ℝ => P pair.1 pair.2) hpair) hp

theorem positive_list_array_transport (xs : List ℝ) (P : (n : ℕ) → (Fin n → ℝ) → Prop)
    (hp : P xs.length (fun i => max xs[i.val] 0)) :
    P (xs.map (fun q => max q 0)).length (fun i => (xs.map (fun q => max q 0))[i.val]) := by
  have hleft : List.ofFn (fun i : Fin xs.length => max xs[i.val] 0)=xs.map (fun q => max q 0) :=
    List.ofFn_getElem_eq_map xs (fun q => max q 0)
  have hright : List.ofFn (fun i : Fin (xs.map (fun q => max q 0)).length =>
      (xs.map (fun q => max q 0))[i.val])=xs.map (fun q => max q 0) := List.ofFn_getElem
  exact array_property_of_schedule_eq P (hleft.trans hright.symm) hp

end
end SilverAudit.Bands
