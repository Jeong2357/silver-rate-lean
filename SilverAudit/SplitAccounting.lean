-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PaddedSplit

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1000000

def massPotential (masses : List ℝ) : ℝ := (masses.map (fun x => x^Silver.nu)).sum
def logCost (masses pivots : List ℝ) : ℝ := Real.log (masses.prod/pivots.prod)

theorem list_product_positive (xs : List ℝ) (hx : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.prod_cons]
    exact mul_pos (hx a (by simp)) (ih (fun x hm => hx x (by simp [hm])))

/-- Replacing one chronological gap by its two child gaps and adjoining the
pivot changes the exact logarithmic product cost by the stated gain. -/
theorem split_log_accounting (L R pivots : List ℝ) (a b t z : ℝ)
    (hL : ∀ x ∈ L, 0 < x) (hR : ∀ x ∈ R, 0 < x) (hp : ∀ x ∈ pivots, 0 < x)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hz : 0 < z) :
    logCost (L++z::R) pivots-logCost (L++a::b::R) (pivots++[t])=Silver.gain a b t z := by
  have hLp := list_product_positive L hL
  have hRp := list_product_positive R hR
  have hpp := list_product_positive pivots hp
  have hOld : 0 < (L++z::R).prod/pivots.prod := by
    simp only [List.prod_append,List.prod_cons]
    positivity
  have hNew : 0 < (L++a::b::R).prod/(pivots++[t]).prod := by
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    positivity
  have hquot : ((L++z::R).prod/pivots.prod)/((L++a::b::R).prod/(pivots++[t]).prod)=t*z/(a*b) := by
    simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    field_simp <;> ring
  unfold logCost Silver.gain
  rw [← Real.log_div hOld.ne' hNew.ne',hquot]

theorem split_mass_accounting (L R : List ℝ) (a b z : ℝ) :
    massPotential (L++z::R)-massPotential (L++a::b::R)=z^Silver.nu-a^Silver.nu-b^Silver.nu := by
  simp only [massPotential,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  ring

/-- The full split-accounting identity for the actual gap products and sums. -/
theorem split_accounting (L R pivots : List ℝ) (a b t z : ℝ)
    (hL : ∀ x ∈ L, 0 < x) (hR : ∀ x ∈ R, 0 < x) (hp : ∀ x ∈ pivots, 0 < x)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hz : 0 < z) :
    logCost (L++z::R) pivots-logCost (L++a::b::R) (pivots++[t])=Silver.gain a b t z ∧
    massPotential (L++z::R)-massPotential (L++a::b::R)=
      Silver.coefficient*t^Silver.nu*Silver.gain a b t z-Silver.excess a b t z := by
  refine ⟨split_log_accounting L R pivots a b t z hL hR hp ha hb ht hz,?_⟩
  rw [split_mass_accounting]
  unfold Silver.excess
  ring

end
end SilverAudit.Bands
