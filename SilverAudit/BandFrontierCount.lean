-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BadGapIntegralFinite

namespace SilverAudit.Tiles
open Bands Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 7200000

/-- The actual number of chronological cut gaps, with the exponential
density used by all interval-exposure estimates. -/
theorem band_frontier_count (D : CounterexampleRanks) (ξ c1 θ : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) :
    ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let B := Real.exp (c1*u)
      2 ≤ B ∧ 0<rankW D k ∧
      ∀ y ∈ Icc (Real.log (Real.exp (u/4)-B)) (Real.log (Real.exp ((1+2*ξ)*u)-B)),
        Real.exp (Silver.nu*y)*((cartesianTree (D.sequence.schedules k)).frontierPaths (B+Real.exp y)).card ≤ 2*rankW D k := by
  obtain ⟨P,hP,up,hup,hp⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨F,hF,uf,huf,hf⟩ := uniform_band_conditions D (1/8) (1+3*ξ) c1 θ hc1
    (by linarith) (by linarith) hθ hθ1
  let u0 := max up uf
  refine ⟨u0,hup.trans (le_max_left _ _),?_⟩
  filter_upwards [hp,hf] with k hpk hfk
  intro u hu hmargin
  have hup' : up ≤ u := (le_max_left _ _).trans hu
  have huf' : uf ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0<u := lt_of_lt_of_le (by norm_num) (hup.trans hup')
  have hbudget := hpk u hup' hmargin
  obtain ⟨hB,hphi,hscale⟩ := hfk.2.2.2 u huf' hmargin
  let xs := D.sequence.schedules k
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have hhalf8 : 2*B ≤ Real.exp (u/8) := (hscale (u/8) ⟨by linarith,by nlinarith⟩).1
  have hBL : B<Real.exp (u/8) := by linarith [Real.exp_pos (u/8)]
  have hquarter : Real.exp (u/8) ≤ Real.exp (u/4) := Real.exp_le_exp.mpr (by linarith)
  have hupper : Real.exp (u/8) ≤ Real.exp ((1+2*ξ)*u) := Real.exp_le_exp.mpr (by nlinarith)
  have hlowLog : Real.log (Real.exp (u/8)-B) ≤ Real.log (Real.exp (u/4)-B) :=
    Real.log_le_log (sub_pos.mpr hBL) (sub_le_sub_right hquarter B)
  have hhighLog : Real.log (Real.exp ((1+2*ξ)*u)-B) ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) :=
    Real.log_le_log (by linarith) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
  have hpeak : ∃ i : Fin xs.length,Real.exp ((1+3*ξ)*u)<rankedValue xs.length (fun j => xs[j.val]) i :=
    ⟨D.rank k,(hscale ((1+3*ξ)*u) ⟨by nlinarith,le_rfl⟩).2.2.1⟩
  refine ⟨hB,hfk.1,?_⟩
  intro y hy
  have hcount := band_cut_count_density xs B Λ W u ξ P y hu0 hξ hB0 hBL hbudget hpeak
    ⟨hlowLog.trans hy.1,hy.2.trans hhighLog⟩
  rw [(cartesianTree xs).frontier_card,
    cartesianTree_threshold_gap_count xs (B+Real.exp y) (add_nonneg hB0 (Real.exp_pos _).le)]
  push_cast
  exact hcount

end
end SilverAudit.Tiles
