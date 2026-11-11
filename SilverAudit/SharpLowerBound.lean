-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DyadicLogTail

namespace SilverAudit.Bands
open Transport Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem no_counterexample_ranks (D : CounterexampleRanks) : False := by
  obtain ⟨z,A0,C,c0,c,hz,hz1,hA0,hC,hc0,hc,hY,hBands⟩ :=
    band_final_lemma D (1/64) (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hTail := hY.eventually (dyadic_band_error_tail (1/10) c0 c (by norm_num) hc0 hc)
  have hZero := dyadicLogTail_zero.comp hY
  have hSmall := hZero.eventually_lt_const (div_pos hA0 hC)
  have hAll := hBands.and (hTail.and (hSmall.and
    ((hY.eventually_ge_atTop 2).and (rankHeight_eventually_positive D))))
  obtain ⟨k,hband,htail,hsmall,hYlarge,hheight⟩ := hAll.exists
  dsimp only at hband
  obtain ⟨m,hm,x,hloc,hdec,hPower,hUpper⟩ := hband
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  have hYm : Y ≤ dyadicScale U m := (hloc ⟨m,by omega⟩).1
  have hU : 0<U := by
    have hscale : 0<dyadicScale U m := lt_of_lt_of_le (by linarith only [hYlarge] : 0<Y) hYm
    by_contra hn
    have hh : dyadicScale U m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (by positivity)
    linarith only [hscale,hh]
  have hW : 0<rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hheight _)
  have hsum := Finset.sum_le_sum (fun (i : Fin m) (_ : i ∈ Finset.univ) => hUpper i)
  rw [← Finset.mul_sum] at hsum
  have hbudget := mul_le_mul_of_nonneg_left (htail U m hU hYm) (mul_pos hC hW).le
  have htotal := hPower.trans (hsum.trans hbudget)
  have hcancel : A0 ≤ C*dyadicLogTail Y := by
    apply (mul_le_mul_iff_right₀ hW).mp
    nlinarith only [htotal]
  have hstrict : C*dyadicLogTail Y<A0 := by
    have hh := (lt_div_iff₀ hC).mp hsmall
    simpa only [Function.comp_def,Y,mul_comm] using hh
  exact (not_lt_of_ge hcancel) hstrict

end
end SilverAudit.Bands

namespace SilverAudit.Problem

/-- The literal source sharp endpoint, for every finite predetermined real
stepsize list and every horizon, with no extra analytic hypotheses. -/
theorem sharp_lower_bound : SharpLowerBound := by
  classical
  by_contra hn
  obtain ⟨S⟩ := Bands.counterexample_of_not_sharp hn
  obtain ⟨D⟩ := Bands.exists_counterexample_ranks S
  exact Bands.no_counterexample_ranks D

end SilverAudit.Problem
