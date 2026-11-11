-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleInitialEnergy

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 1800000

/-- Jensen's inequality for the actual silver concave power. -/
theorem silver_power_sum (k : ℕ) (hk : 0 < k) (m : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i) :
    (∑ i : Fin k,(m i)^Silver.nu) ≤ (k : ℝ)^(1-Silver.nu)*(∑ i : Fin k,m i)^Silver.nu := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hweights : (∑ i : Fin k,(k : ℝ)⁻¹)=1 := by simp [hkR.ne']
  have hJ := (Real.concaveOn_rpow Silver.nu_positive.le Silver.nu_lt_one.le).le_map_sum
    (t := Finset.univ) (w := fun _ : Fin k => (k : ℝ)⁻¹) (p := m)
    (fun i _ => inv_nonneg.mpr hkR.le) hweights (fun i _ => hm i)
  simp only [smul_eq_mul,← Finset.mul_sum] at hJ
  rw [Real.mul_rpow (inv_nonneg.mpr hkR.le) (Finset.sum_nonneg (fun i _ => hm i)),Real.inv_rpow hkR.le] at hJ
  have hh := mul_le_mul_of_nonneg_left hJ hkR.le
  have hcoef : (k : ℝ)*((k : ℝ)^Silver.nu)⁻¹=(k : ℝ)^(1-Silver.nu) := by
    rw [Real.rpow_sub hkR,Real.rpow_one]
    rfl
  have hleft : (k : ℝ)*((k : ℝ)⁻¹*(∑ i : Fin k,(m i)^Silver.nu))=∑ i : Fin k,(m i)^Silver.nu := by
    field_simp
  rw [hleft,← mul_assoc,hcoef] at hh
  exact hh

theorem silver_massPotential_bound (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) :
    massPotential xs ≤ (xs.length : ℝ)^(1-Silver.nu)*xs.sum^Silver.nu := by
  by_cases he : xs=[]
  · subst xs
    simp [massPotential,Real.zero_rpow Silver.nu_positive.ne']
  · have hk : 0 < xs.length := List.length_pos_iff.mpr he
    let m : Fin xs.length → ℝ := fun i => xs[i.val]
    have hm : ∀ i, 0 ≤ m i := fun i => hx _ (List.getElem_mem i.isLt)
    have hh := silver_power_sum xs.length hk m hm
    have hxs : List.ofFn m=xs := List.ofFn_getElem
    have hsum : (∑ i : Fin xs.length,m i)=xs.sum := by rw [← List.sum_ofFn,hxs]
    have hmass : (∑ i : Fin xs.length,(m i)^Silver.nu)=massPotential xs := by
      have hh := congrArg (fun l : List ℝ => (l.map (fun x => x^Silver.nu)).sum) hxs
      simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def,massPotential] using hh
    rw [hsum,hmass] at hh
    exact hh

end
end SilverAudit.Bands
