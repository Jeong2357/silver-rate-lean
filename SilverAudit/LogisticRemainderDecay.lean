-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportMaskSupport

namespace SilverAudit.Transport
open Tiles Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 9000000

theorem logistic_slope_small (ε ell : ℝ) (d : ℕ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/2) (hell : 0<ell) :
    let s := ε/(ell*((d:ℝ)+4))
    0 ≤ s ∧ Real.exp (s*ell)-1 ≤ (1/4:ℝ) := by
  have hd : 0<(d:ℝ)+4 := by positivity
  have hs : 0 ≤ ε/(ell*((d:ℝ)+4)) := by positivity
  have hid : (ε/(ell*((d:ℝ)+4)))*ell=ε/((d:ℝ)+4) := by field_simp <;> ring
  refine ⟨hs,?_⟩
  rw [hid]
  have hratio : ε/((d:ℝ)+4) ≤ 1/8 := by
    apply (div_le_iff₀ hd).mpr
    have hn : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
    linarith only [hε1,hn]
  have hratiop : 0 ≤ ε/((d:ℝ)+4) := div_nonneg hε hd.le
  have hh := Real.abs_exp_sub_one_le (show |ε/((d:ℝ)+4)| ≤ 1 by rw [abs_of_nonneg hratiop]; linarith only [hratio])
  rw [abs_of_nonneg hratiop] at hh
  exact (le_abs_self _).trans (hh.trans (by linarith only [hratio]))

/-- The literal logistic endpoint remainder has the source stretched
exponential bound at d=ceil(3 log_2 log u), uniformly in the band location. -/
theorem logistic_remainder_decay (κ0 κ1 ell ε : ℝ) (hκ : κ0<κ1) (hell : 0<ell) (hε : 0<ε) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ u : ℝ in atTop,
      let J := collarCount κ0 κ1 ell u
      let d := tileDepth u
      let s := ε/(ell*((d:ℝ)+4))
      1 ≤ J ∧ Real.exp (-s*((J:ℝ)*ell/2-ell)) ≤
        Real.exp (-c*Real.log u/Real.log (Real.log u)) := by
  let gap := κ1-κ0
  have hgap : 0<gap := sub_pos.mpr hκ
  let K := 3/Real.log 2+5
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0<K := by dsimp only [K]; positivity
  let c := ε*gap/(4*ell*K)
  have hc : 0<c := by dsimp only [c]; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (6*ell/gap),eventually_ge_atTop (1:ℝ)] with u hloge hlogLarge hu1
  have hu0 : 0<u := by linarith
  have hlog : 0<Real.log u := (Real.exp_pos (1:ℝ)).trans_le hloge
  have hlog1 : 1 ≤ Real.log u := (Real.add_one_le_exp 1).trans' (by norm_num : (1:ℝ) ≤ 1+1) |>.trans hloge
  have hll1 : 1 ≤ Real.log (Real.log u) := by
    have hh := Real.log_le_log (Real.exp_pos (1:ℝ)) hloge
    simpa only [Real.log_exp] using hh
  have hll : 0<Real.log (Real.log u) := by linarith only [hll1]
  let J := collarCount κ0 κ1 ell u
  let d := tileDepth u
  have hfloor : gap*Real.log u/ell<(J:ℝ)+1 := Nat.lt_floor_add_one _
  have hlarge : 6 ≤ gap*Real.log u/ell := by
    have hh := (div_le_iff₀ hgap).mp hlogLarge
    apply (le_div_iff₀ hell).mpr
    nlinarith only [hh]
  have hJ : 1 ≤ J := by
    have hh : (1:ℝ) ≤ (J:ℝ) := by linarith only [hfloor,hlarge]
    exact_mod_cast hh
  have hnum : gap*Real.log u/(4*ell) ≤ (J:ℝ)/2-1 := by
    have hh : gap*Real.log u/(4*ell)=(gap*Real.log u/ell)/4 := by ring
    rw [hh]
    linarith only [hfloor,hlarge]
  have hdepth := (tileDepth_bounds u hlog1).2.le
  rw [show 3*Real.log (Real.log u)/Real.log 2=(3/Real.log 2)*Real.log (Real.log u) by ring] at hdepth
  have hden : (d:ℝ)+4 ≤ K*Real.log (Real.log u) := by
    dsimp only [d,K]
    nlinarith only [hdepth,hll1]
  have hdpos : 0<(d:ℝ)+4 := by positivity
  have hnumε := mul_le_mul_of_nonneg_left hnum hε.le
  have hleft := mul_le_mul_of_nonneg_left hden (mul_nonneg hc.le hlog.le)
  have hright := mul_le_mul_of_nonneg_right hnumε hll.le
  have hid : (c*Real.log u)*(K*Real.log (Real.log u))=
      (ε*(gap*Real.log u/(4*ell)))*Real.log (Real.log u) := by
    dsimp only [c]
    field_simp
    <;> ring
  rw [hid] at hleft
  have hratio : c*Real.log u/Real.log (Real.log u) ≤ ε*((J:ℝ)/2-1)/((d:ℝ)+4) := by
    apply (div_le_div_iff₀ hll hdpos).mpr
    nlinarith only [hleft,hright]
  have hexp : (ε/(ell*((d:ℝ)+4)))*((J:ℝ)*ell/2-ell)=ε*((J:ℝ)/2-1)/((d:ℝ)+4) := by
    field_simp <;> ring
  refine ⟨hJ,Real.exp_le_exp.mpr ?_⟩
  rw [show -(ε/(ell*((d:ℝ)+4)))*((J:ℝ)*ell/2-ell)=
      -((ε/(ell*((d:ℝ)+4)))*((J:ℝ)*ell/2-ell)) by ring,hexp]
  rw [show -c*Real.log u/Real.log (Real.log u)=-(c*Real.log u/Real.log (Real.log u)) by ring]
  exact neg_le_neg hratio

end
end SilverAudit.Transport
