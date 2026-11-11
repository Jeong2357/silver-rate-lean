-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveGainSetBudget

namespace SilverAudit.Bands
open Silver Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- All source effective-gain conclusions for the actual joint good set,
with the exponential padding error made explicit as exp(-u/8). -/
theorem effective_gains_lemma (D : CounterexampleRanks) (ξ c1 θ : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let W := rankW D k
      ∀ η : ℝ,0 ≤ η → η ≤ δ → ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
        (∀ p ∈ S,p.all id=false ∧
          T.splitDrop p B Λ ≤ coefficient*T.effectiveWeight B p*T.effectiveGain p Λ+
            C*η*T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))+
            C*T.effectiveWeight B p*Real.exp (-u/8)) ∧
        (∑ p ∈ S,T.effectiveWeight B p*|T.effectiveGain p Λ|) ≤ C*W ∧
        (∑ p ∈ S,T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) ≤ C*W := by
  classical
  obtain ⟨C0,δ,c,hC0,hδ,hδq,hc,hfinite⟩ := effective_gain_set_budget
  obtain ⟨P,hP,uP,huP,hbudgets⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  let C := 2*C0+257*P+3*(P/c)+1
  have hPc : 0<P/c := div_pos hP hc
  have hC : 0<C := by dsimp [C]; positivity
  have hC0C : C0 ≤ C := by dsimp [C]; nlinarith
  have h2C0C : 2*C0 ≤ C := by dsimp [C]; nlinarith
  have hdebtC : P/c ≤ C := by dsimp [C]; nlinarith
  have habsC : 257*P+2*(P/c) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C,δ,hC,hδ,max uP (8*Real.log 8),huP.trans (le_max_left _ _),?_⟩
  filter_upwards [hbudgets,counterexample_good_nonterminal D θ hθ hθ1,rankHeight_eventually_positive D]
    with k hb hn hh
  intro u hu hmargin
  have hup : uP ≤ u := (le_max_left _ _).trans hu
  have hularge : 8*Real.log 8 ≤ u := (le_max_right _ _).trans hu
  have huone : 1 ≤ u := huP.trans hup
  have hu0 : 0<u := by linarith
  have hbud := hb u hup hmargin
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  have hB : 2 ≤ B := hbud.pad_large
  have hB0 : 0<B := Real.exp_pos _
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hPW : 0 ≤ P*W := mul_nonneg hP.le hW
  have hBU8 : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBU4 : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBUH : B<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  dsimp only
  intro η hη hηδ l r hl hlr hr
  let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
  have hη1 : η ≤ 1 := by linarith [hηδ.trans hδq]
  have houterL : Real.log (Real.exp (u/8)-B) ≤ l :=
    (Real.log_le_log (sub_pos.mpr hBU8) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith : u/8 ≤ u/4)) B)).trans hl
  have houterH : r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) := by
    have hh' : Real.log (Real.exp ((1+2*ξ)*u)-B) ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) :=
      Real.log_le_log (sub_pos.mpr hBUH) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
    exact hr.trans hh'
  have hLH : u/8 ≤ (1+3*ξ)*u := by nlinarith
  have hEs := effective_excess_budgets xs (u/8) ((1+3*ξ)*u) B Λ W u P l r hB hΛ hLH hBU8 houterL houterH hbud.full
  have hWs := effective_band_weight_budget xs (u/8) ((1+3*ξ)*u) B Λ W u P l r hB0 hLH hBU8 houterL houterH hbud.full
  have hAs := (hbud.absolute l r hl hlr hr).1
  have hsub : S ⊆ T.effectiveVertexBand B l r := Finset.filter_subset _ _
  have hgood : ∀ p ∈ S,T.IsGood p B Λ η ∧ B ≤ (T.vertexValue p-B)/4 ∧
      B/(T.vertexValue p-B) ≤ 2*Real.exp (-u/8) := by
    intro p hp
    obtain ⟨hpband,hjoint⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpv,hpB,hlog⟩ := Finset.mem_filter.mp hpband
    have hlow : Real.exp (u/4)-B ≤ T.vertexValue p-B :=
      (Real.log_le_log_iff (sub_pos.mpr hBU4) (sub_pos.mpr hpB)).mp (hl.trans hlog.1)
    have hpad := band_pad_ratio u c1 (T.vertexValue p-B) huone hularge (by linarith) hlow
    exact ⟨hjoint.1,hpad.2.1,hpad.2.2⟩
  have hA : (∑ p ∈ S,T.effectiveWeight B p*|T.splitGain p B Λ|) ≤ P*W :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp hnot => mul_nonneg (T.effectiveWeight_nonneg B p) (abs_nonneg _))).trans hAs
  have hE : (∑ p ∈ S,T.splitExcess p B Λ) ≤ P*W :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp hnot => T.splitExcess_nonneg p B Λ hB hΛ (Finset.mem_filter.mp hp).2.1)).trans hEs.1
  have hweights : (∑ p ∈ S,T.effectiveWeight B p) ≤ P*W*u :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => T.effectiveWeight_nonneg B p)).trans hWs
  have hresult := hfinite T S B Λ η (2*Real.exp (-u/8)) (P*W) (P*W) (P*W*u)
    hB hΛ hη hηδ (by positivity) hgood hA hE hweights
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hpgood := (hgood p hp).1
    have hpband := hsub hp
    obtain ⟨hpv,hpB,hlog⟩ := Finset.mem_filter.mp hpband
    have hhigh := (Real.log_le_log_iff (sub_pos.mpr hpB) (sub_pos.mpr hBUH)).mp (hlog.2.trans hr)
    have hstep : T.vertexValue p ≤ Real.exp ((1-θ)*rankX D k) := by
      have hm : (1+2*ξ)*u ≤ (1-θ)*rankX D k := by nlinarith
      have hexp := Real.exp_le_exp.mpr hm
      linarith only [hhigh,hexp]
    have hnonterm := hn T p B η hB hη hη1 hpgood hstep
    have hratio0 : 0 ≤ T.leftDebt p/(T.vertexValue p-B) := div_nonneg (T.leftDebt_nonneg p) (sub_pos.mpr hpB).le
    have hw := T.effectiveWeight_nonneg B p
    have hdc := mul_le_mul_of_nonneg_right hC0C (mul_nonneg (mul_nonneg hη hw) hratio0)
    have hpc := mul_le_mul_of_nonneg_right h2C0C (mul_nonneg hw (Real.exp_nonneg (-u/8)))
    exact ⟨hnonterm.1,by nlinarith only [hresult.1 p hp,hdc,hpc]⟩
  · have hpad : 16*(2*Real.exp (-u/8))*(P*W*u) ≤ 256*P*W := by
      have hm := mul_le_mul_of_nonneg_left (exp_pad_times_scale u) hPW
      nlinarith only [hm]
    have hconst := mul_le_mul_of_nonneg_right habsC hW
    have hdiv : P*W/c=(P/c)*W := by ring
    rw [hdiv] at hresult
    nlinarith only [hresult.2.2,hpad,hconst]
  · have hconst := mul_le_mul_of_nonneg_right hdebtC hW
    have hdiv : P*W/c=(P/c)*W := by ring
    rw [hdiv] at hresult
    exact hresult.2.1.trans hconst

end
end SilverAudit.Bands
