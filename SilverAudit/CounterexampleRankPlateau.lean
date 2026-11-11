-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPlateauConstants

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

/-- The full long rank plateau, including its terminal length restriction,
for actual schedules obtained from failure of the sharp GD endpoint. -/
theorem counterexample_rank_plateau (D : CounterexampleRanks) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ k in atTop,
      (((D.rank k).val : ℝ)+1)*Real.exp (c0*rankX D k) < ((D.sequence.schedules k).length : ℝ)+1 ∧
      ∀ i : Fin (D.sequence.schedules k).length, (D.rank k).val ≤ i.val →
        (i.val : ℝ)+1 ≤ (((D.rank k).val : ℝ)+1)*Real.exp (c0*rankX D k) →
        κ*rankW D k ≤ ((i.val : ℝ)+1)*(rankedValue (D.sequence.schedules k).length
          (fun j => (D.sequence.schedules k)[j.val]) i)^Silver.nu := by
  obtain ⟨C,hC,X0,hX0,hphi⟩ := ArcCost.phi_padded_upper
  let c := Silver.minimum/4
  have hc : 0 < c := div_pos Silver.minimum_positive (by norm_num)
  obtain ⟨κ,hκ,hκ1,c0,hc0,hc0ν,hκmargin,hc0margin⟩ := rank_plateau_constants C c hC hc
  have hInv : Tendsto (fun k => (2*Silver.coefficient*C)/rankX D k) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp (rankX_tendsto D)).const_mul (2*Silver.coefficient*C)
    simpa only [Function.comp_def,mul_zero,div_eq_mul_inv] using hh
  have hc8 : 0 < c/8 := div_pos hc (by norm_num)
  refine ⟨κ,hκ,c0,hc0,?_⟩
  filter_upwards [rankHeight_eventually_positive D,
    (rankX_tendsto D).eventually_ge_atTop (max X0 (max 1 (2*Real.log 2))),
    (exponential_pad_error_zero D c0 hc0ν).eventually_lt_const (lt_min hκ hc8),
    (terminal_power_div_W_zero D).eventually_lt_const hc8,hInv.eventually_lt_const hc8,
    counterexample_initial_energy D,
    (counterPadding_error_zero D.sequence).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with k hheightPos hXevent hpadEvent hterminalEvent hInvEvent henergy herrorEvent
  let n := (D.sequence.schedules k).length
  let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
  let a := (D.rank k).val
  let X := rankX D k
  let W := rankW D k
  let Λ := counterPadding D.sequence k
  have ha : a<n := (D.rank k).isLt
  have hXbound : X0 ≤ X := (le_max_left _ _).trans hXevent
  have hX1 : 1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hXevent)
  have hX : 0 < X := by linarith
  have hB : 2 ≤ Real.exp (X/2) := by
    have hh := (le_max_right (1 : ℝ) (2*Real.log 2)).trans ((le_max_right _ _).trans hXevent)
    have he := Real.exp_le_exp.mpr (show Real.log 2 ≤ X/2 by linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    exact he
  have hheight : rankedValue n h ⟨a,ha⟩=Real.exp X := (Real.exp_log hheightPos).symm
  have hW : 0 < W := mul_pos (by positivity) (Real.rpow_pos_of_pos hheightPos _)
  have hWeq : W=((a : ℝ)+1)*(Real.exp X)^Silver.nu := by rw [← hheight]; rfl
  have hΛ : 2 ≤ Λ := (by norm_num : (2 : ℝ) ≤ 4).trans (D.padding_large k)
  have hΛ0 : 0 < Λ := by linarith
  have hRerror : (Problem.worstCase (D.sequence.schedules k)).toReal ≤ 1/(2*Λ) :=
    (le_div_iff₀ (by linarith : 0 < 2*Λ)).mpr (by change Λ*(Problem.worstCase (D.sequence.schedules k)).toReal < 1/2 at herrorEvent; nlinarith)
  have her : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)) := by
    have hs : List.ofFn h=D.sequence.schedules k := List.ofFn_getElem
    rw [hs,← ENNReal.ofReal_toReal (D.sequence.finite_error k)]
    exact ENNReal.ofReal_le_ofReal hRerror
  have henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W := by
    intro i hi
    exact D.maximal k i ((D.after_prefix k).trans hi)
  obtain ⟨K,haK,hKn,hbad,hlower⟩ := first_bad_rank n a (rankedValue n h) W κ ha hW hκ hκ1 (by rfl)
  have hsmall : (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*κ^(1-Silver.nu)+
      Real.exp ((c0-Silver.nu/2)*X)+Λ^Silver.nu/W+Silver.coefficient*C*(2/X+c0) < c := by
    have he : Real.exp ((c0-Silver.nu/2)*X) < c/8 := hpadEvent.trans_le (min_le_right _ _)
    have hterm : Λ^Silver.nu/W < c/8 := hterminalEvent
    have hinv : (2*Silver.coefficient*C)/X < c/8 := hInvEvent
    have hid : Silver.coefficient*C*(2/X+c0)=(2*Silver.coefficient*C)/X+Silver.coefficient*C*c0 := by ring
    rw [hid]
    nlinarith
  have hnot : ¬(K : ℝ)+1 ≤ ((a : ℝ)+1)*Real.exp (c0*X) := by
    intro hwindow
    apply rank_plateau_barrier n a K h X Λ W κ c0 C c ha haK hKn hX hΛ hW hκ.le hC hB hheight hWeq hwindow
    · exact hpadEvent.trans_le (min_le_left _ _)
    · intro i hai hiK
      have hh := hlower i.val hai hiK
      simpa only [rankAt,dif_pos i.isLt] using hh
    · exact henv
    · exact hbad.le
    · exact hphi X hXbound
    · exact her
    · exact henergy
    · exact hsmall
  have hbarrier : ((a : ℝ)+1)*Real.exp (c0*X) < (K : ℝ)+1 := lt_of_not_ge hnot
  refine ⟨hbarrier.trans_le (by exact_mod_cast Nat.add_le_add_right hKn 1),?_⟩
  intro i hai hiwindow
  have hik : i.val<K := by exact_mod_cast (show (i.val : ℝ)<K by linarith)
  have hh := hlower i.val hai hik
  have hin : i.val<n := i.isLt
  rw [rankAt,dif_pos hin] at hh
  exact hh

end
end SilverAudit.Bands
