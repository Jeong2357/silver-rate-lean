-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PositiveTrajectoryWitness

namespace SilverAudit.Tiles
open Trajectory Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 5600000

theorem norm_gain_of_log (a b phi h score : ℝ) (ha : 0<a) (hb : 0<b)
    (hphi : 0<phi) (hh : 2<h)
    (hlog : score ≤ Real.log ((a/b)*(phi/(h-2))^2)) :
    ((h-2)/phi)^2*Real.exp score ≤ a/b := by
  have hc : 0<(a/b)*(phi/(h-2))^2 :=
    mul_pos (div_pos ha hb) (sq_pos_of_pos (div_pos hphi (by linarith)))
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hc] at he
  have hm := mul_le_mul_of_nonneg_right he (sq_nonneg ((h-2)/phi))
  have hid : ((a/b)*(phi/(h-2))^2)*((h-2)/phi)^2=a/b := by
    field_simp [(sub_pos.mpr hh).ne',hphi.ne'] <;> ring
  rw [hid] at hm
  simpa only [mul_comm] using hm

/-- A complete tile prepends its literal signed steps to any suffix with
the required source height, and multiplies its normalized final energy
by the exact source gain. Positivity is retained for another extension. -/
theorem complete_source_extension {T : ScheduleTree} {v r p : List Bool} {u Λ cstar : ℝ}
    (hc : CompleteResult T v r p u Λ cstar) (hh : 2<T.vertexValue p)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (D : Data E n) (hD : D.x 0 ≠ 0) (hb : SourceBounds D (tileSourceHeight T r)) :
    PositiveWitness (((T.descend v).schedule++[T.vertexValue p])++List.ofFn D.steps)
      ((2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2)*
        ((T.vertexValue p-2)/ArcCost.phi (prefixMax (T.descend v).schedule))^2*
        Real.exp (completeScore T v (tileDepth u) Λ cstar-8*drawdown (T.descend v).schedule/T.vertexValue p)) := by
  obtain ⟨R,hsteps,hR,hH,hbounds,hlog,henergy,hpreserve⟩ := hc E n D hD hb
  have hdn : 0<‖D.x 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hD)
  have hrn : 0<‖R.x 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hphi : 0<ArcCost.phi (prefixMax (T.descend v).schedule) := by
    have hh := ArcCost.phi_lower _ (prefixMax_nonneg (T.descend v).schedule)
    linarith only [hh,prefixMax_nonneg (T.descend v).schedule]
  have hgain := norm_gain_of_log _ _ _ _ _ hdn hrn hphi hh hlog
  have he : 0 ≤ 2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2 := by
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (D.nonnegative _) (div_nonneg (sq_nonneg _) (by norm_num)))) hdn.le
  have hprod := mul_le_mul_of_nonneg_left hgain he
  have hid : (2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2)*
      (‖D.x 0‖^2/‖R.x 0‖^2)=2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖R.x 0‖^2 := by
    field_simp <;> ring
  rw [hid] at hprod
  have hcost : (2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2)*
      ((T.vertexValue p-2)/ArcCost.phi (prefixMax (T.descend v).schedule))^2*
      Real.exp (completeScore T v (tileDepth u) Λ cstar-8*drawdown (T.descend v).schedule/T.vertexValue p) ≤
      2*(R.d (Fin.last _)+‖R.g (Fin.last _)‖^2/2)/‖R.x 0‖^2 := by
    rw [henergy]
    simpa only [mul_assoc] using hprod
  have hw := positiveWitness_of_data R _ hR (fun i => (hbounds i).1) (fun i => (hbounds i).2.1) hcost
  simpa only [hsteps] using hw

end
end SilverAudit.Tiles
