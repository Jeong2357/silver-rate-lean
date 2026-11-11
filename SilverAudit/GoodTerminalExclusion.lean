-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodGainSmall

namespace SilverAudit.Bands
open Silver SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3200000

theorem ScheduleTree.good_nonterminal_of_small_step (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hg : T.IsGood p B Λ η) (hsmall : 3*rho*T.vertexValue p<Λ) :
    p.all id=false ∧ terminalPathPadding p Λ=0 := by
  have hnot : p.all id ≠ true := by
    intro hterm
    let P := T.goodPivot p B Λ η hB hΛ hg
    have hpad : terminalPathPadding p Λ=Λ := by unfold terminalPathPadding; rw [if_pos hterm]
    have hΛb : Λ ≤ P.b := by
      change Λ ≤ T.paddedMass (p++[true]) B Λ
      unfold ScheduleTree.paddedMass
      rw [terminalPathPadding_right,hpad]
      linarith [prefixMax_nonneg (T.descend (p++[true])).schedule]
    have hlogB := (log_distance_components P.a P.b P.t η hη P.log_bound).2
    have htbound : P.t ≤ T.vertexValue p := by change T.vertexValue p-B ≤ T.vertexValue p; linarith
    have hh := good_terminal_bound P.b P.t (T.vertexValue p) Λ η P.b_positive P.scale_positive htbound hΛb hη hη1 hlogB
    linarith only [hh,hsmall]
  exact ⟨Bool.eq_false_of_not_eq_true hnot,by unfold terminalPathPadding; rw [if_neg hnot]⟩

/-- The actual proportional step-to-padding estimate excludes every good
terminal vertex below the paper's uniform upper band margin. -/
theorem counterexample_good_nonterminal (D : CounterexampleRanks) (θ : ℝ) (hθ : 0<θ) (hθ1 : θ<1) :
    ∀ᶠ k in atTop,∀ (T : ScheduleTree) (p : List Bool) (B η : ℝ),2 ≤ B → 0 ≤ η → η ≤ 1 →
      T.IsGood p B (counterPadding D.sequence k) η →
      T.vertexValue p ≤ Real.exp ((1-θ)*rankX D k) →
      p.all id=false ∧ terminalPathPadding p (counterPadding D.sequence k)=0 := by
  have hρ3 : 0<3*rho := mul_pos (by norm_num) rho_positive
  filter_upwards [(proportional_rank_margin_zero D θ hθ hθ1).eventually_lt_const
    (div_pos (by norm_num) hρ3 : 0<1/(3*rho))] with k hk
  intro T p B η hB hη hη1 hg hstep
  have hΛ : 0<counterPadding D.sequence k := by linarith [D.padding_large k]
  have hratio := (div_lt_div_iff₀ hΛ hρ3).mp hk
  apply T.good_nonterminal_of_small_step p B _ η hB hΛ.le hη hη1 hg
  have hmul := mul_le_mul_of_nonneg_left hstep hρ3.le
  nlinarith only [hratio,hmul]

end
end SilverAudit.Bands
