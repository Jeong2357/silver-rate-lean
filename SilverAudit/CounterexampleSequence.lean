-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AlmostSharp
import SilverAudit.WorstCaseBasics

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem silverExponent_positive : 0 < Problem.silverExponent := by
  change 0 < Real.log Silver.rho/Real.log 2
  exact div_pos Silver.log_rho_positive Silver.log_two_positive

/-- The fixed-horizon lower bounds are uniform over all lengths at most N. -/
theorem bounded_horizon_lower_bound (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ h : List ℝ,
    h.length ≤ N → ENNReal.ofReal c ≤ Problem.worstCase h := by
  classical
  choose c hc hb using Problem.finite_horizon_lower_bound
  let F := Finset.range (N+1)
  have hF : F.Nonempty := by exact ⟨0,by simp [F]⟩
  let d := F.inf' hF c
  have hd : 0 < d := (Finset.lt_inf'_iff hF).mpr (fun n _ => hc n)
  refine ⟨d,hd,fun h hlen => ?_⟩
  have hm : h.length ∈ F := Finset.mem_range.mpr (by omega)
  exact (ENNReal.ofReal_le_ofReal (Finset.inf'_le c hm)).trans (hb h.length h rfl)

structure CounterexampleSequence where
  schedules : ℕ → List ℝ
  finite_error : ∀ k, Problem.worstCase (schedules k) ≠ ⊤
  lengths_escape : Tendsto (fun k => (schedules k).length) atTop atTop
  normalized_error_zero : Tendsto (fun k => (((schedules k).length : ℝ)+1)^Problem.silverExponent*
    (Problem.worstCase (schedules k)).toReal) atTop (𝓝 0)

/-- Failure of the literal uniform endpoint statement produces actual signed
schedules with escaping lengths and vanishing normalized worst-case error. -/
theorem counterexample_of_not_sharp (hn : ¬Problem.SharpLowerBound) : Nonempty CounterexampleSequence := by
  classical
  have hex : ∀ c : ℝ, 0 < c → ∃ h : List ℝ,
      Problem.worstCase h < ENNReal.ofReal (c*((h.length : ℝ)+1)^(-Problem.silverExponent)) := by
    intro c hc
    by_contra hbad
    apply hn
    refine ⟨c,hc,fun h => ?_⟩
    exact le_of_not_gt (fun hlt => hbad ⟨h,hlt⟩)
  choose schedules hs using fun k : ℕ => hex (1/((k : ℝ)+1)) (by positivity)
  have hfinite (k : ℕ) : Problem.worstCase (schedules k) ≠ ⊤ := ne_top_of_lt (hs k)
  have hscaled (k : ℕ) : (((schedules k).length : ℝ)+1)^Problem.silverExponent*
      (Problem.worstCase (schedules k)).toReal ≤ 1/((k : ℝ)+1) := by
    have hbase : 0 < ((schedules k).length : ℝ)+1 := by positivity
    have hp := Real.rpow_pos_of_pos hbase Problem.silverExponent
    have hr := ENNReal.toReal_lt_of_lt_ofReal (hs k)
    have hm := mul_lt_mul_of_pos_left hr hp
    have heq : (((schedules k).length : ℝ)+1)^Problem.silverExponent*
        (1/((k : ℝ)+1)*(((schedules k).length : ℝ)+1)^(-Problem.silverExponent))=1/((k : ℝ)+1) := by
      rw [Real.rpow_neg hbase.le]
      field_simp
    rw [heq] at hm
    exact hm.le
  have hzero : Tendsto (fun k => (((schedules k).length : ℝ)+1)^Problem.silverExponent*
      (Problem.worstCase (schedules k)).toReal) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun k => mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg))
      (Eventually.of_forall hscaled) tendsto_one_div_add_atTop_nhds_zero_nat
  have herror : Tendsto (fun k => (Problem.worstCase (schedules k)).toReal) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) _ hzero
    apply Eventually.of_forall
    intro k
    have hpow : 1 ≤ (((schedules k).length : ℝ)+1)^Problem.silverExponent :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (schedules k).length]) silverExponent_positive.le
    nlinarith [ENNReal.toReal_nonneg (a := Problem.worstCase (schedules k))]
  have hescape : Tendsto (fun k => (schedules k).length) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    obtain ⟨d,hd,hdb⟩ := bounded_horizon_lower_bound N
    filter_upwards [herror.eventually_lt_const hd] with k hk
    by_contra hlen
    have hbound := hdb (schedules k) (by omega)
    have hr := ENNReal.toReal_mono (hfinite k) hbound
    rw [ENNReal.toReal_ofReal hd.le] at hr
    linarith
  exact ⟨⟨schedules,hfinite,hescape,hzero⟩⟩

end
end SilverAudit.Bands
