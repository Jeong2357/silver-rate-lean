-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileFallbackRatios

namespace SilverAudit.Tiles
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6000000

/-- The actual following gap's shallow source satisfies the final high
beta boundary conditions. Its right-subtree location, logarithmic
visibility and the exterior-target step ratio are the literal geometric
inputs; mass/debt and source-height comparisons are derived. -/
theorem fallback_boundary_bounds (ε L C : ℝ) (hε : 0<ε) (hC : 0<C) :
    ∃ t δ : ℝ,0<t ∧ t ≤ 1/4 ∧ 0<δ ∧ δ ≤ 1/8 ∧
    ∀ (T : ScheduleTree) (v r p : List Bool) (j : ℕ) (a : List Bool) (B Λ η u γ : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0<u →
      v=((p++[false])++List.replicate j true) → r=((p++[true])++a) →
      T.IsGood v B Λ η → T.IsJointGood p B Λ η →
      T.IsGood r B Λ η → T.IsGood (r++[false]) B Λ η → T.IsGood (r++[true]) B Λ η →
      terminalPathPadding p Λ=0 → terminalPathPadding r Λ=0 →
      B/(T.vertexValue v-B) ≤ η → B/(T.vertexValue p-B) ≤ η →
      B/(T.vertexValue r-B) ≤ η → B/(T.vertexValue (r++[false])-B) ≤ η →
      B/(T.vertexValue (r++[true])-B) ≤ η →
      Real.log (T.vertexValue v-B)-L ≤ Real.log (T.vertexValue r-B) →
      T.vertexValue p ≤ C*u^γ*T.vertexValue v →
      let hp := T.vertexValue p
      let debt := drawdown (T.descend v).schedule
      let Ke := hp-1-debt
      let H := tileSourceHeight T r
      0<H ∧ 4 ≤ hp ∧ debt ≤ hp/4 ∧ 0<Ke ∧
        phaseReference*(1+t)*(H/Ke) ≤ HighParameters.rq+ε ∧
        (nearbySourceConstant L/C)*u^(-γ) ≤ H/Ke := by
  obtain ⟨t,ht,htquarter,hprofile⟩ := boundary_margin ε hε
  obtain ⟨δh,hδh,hδhhalf,hheight⟩ := actual_fallback_source_bounds t ht
  let δ := min δh (min (1/8) (min t (t/(2*rho+1))))
  have hcoef : 0<2*rho+1 := by linarith [rho_positive]
  have hδ : 0<δ := lt_min hδh (lt_min (by norm_num) (lt_min ht (div_pos ht hcoef)))
  refine ⟨t,δ,ht,htquarter,hδ,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro T v r p j a B Λ η u γ hB hΛ hη hηδ hu hvpath hrpath hv hp hr hL hR htermP htermR hpadV hpadP hpadR hpadL hpadRR hlog htarget
  dsimp only
  have hηh := hηδ.trans (min_le_left _ _)
  have hηeighth : η ≤ 1/8 := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηt : η ≤ t := hηδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηcoef : (2*rho+1)*η ≤ t := by
    have hh := (le_div_iff₀ hcoef).mp (hηδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    nlinarith only [hh]
  have hηhalf : η ≤ 1/2 := by linarith
  have hη1 : η<1 := by linarith
  have hhp : 0<T.vertexValue p := by linarith [hp.1.1]
  have hhv : 0<T.vertexValue v := by linarith [hv.1]
  have htP : 0<T.vertexValue p-B := sub_pos.mpr hp.1.1
  have hBscale := (div_le_iff₀ htP).mp hpadP
  have hBhalf := hBscale.trans (mul_le_mul_of_nonneg_right hηhalf htP.le)
  have hhp4 : 4 ≤ T.vertexValue p := by linarith only [hB,hBhalf]
  have hdebt : drawdown (T.descend v).schedule ≤ T.leftDebt p := by
    rw [hvpath]
    exact (exterior_interval_debt T p j).1
  have hdebtFrac := exterior_debt_fraction T p B Λ η _ hB hΛ hη hηhalf hp.1 hpadP hdebt
  have hdebtQuarter : drawdown (T.descend v).schedule ≤ T.vertexValue p/4 := by
    have hh := (div_le_iff₀ hhp).mp (hdebtFrac.trans (show 2*η ≤ 1/4 by linarith))
    linarith only [hh]
  have hKe : 0<T.vertexValue p-1-drawdown (T.descend v).schedule := by linarith only [hhp4,hdebtQuarter]
  have hHs := hheight T r B Λ η hB hΛ hη hηh hr hL hR htermR hpadR hpadL hpadRR
  have hH : 0<tileSourceHeight T r := by
    have hh := (le_div_iff₀ (Shallow.intervalMass_positive T r)).mp hHs.1
    exact (mul_pos (div_pos shape_reference_positive.2.1 (by norm_num)) (Shallow.intervalMass_positive T r)).trans_le hh
  have hMr : T.intervalMass r ≤ 1+positiveMass (T.descend (p++[true])).schedule := by
    rw [hrpath]
    exact right_descendant_mass T p a
  have hMparent := joint_good_right_mass_bound T p B Λ η hB hΛ hη hηhalf hp htermP hpadP
  have hMratio : T.intervalMass r/T.vertexValue p ≤ rho+t := by
    have hh := (div_le_iff₀ hhp).mpr (hMr.trans hMparent)
    exact hh.trans (by linarith only [hηcoef])
  have hbound := exterior_boundary_upper t (tileSourceHeight T r) (T.intervalMass r) (T.vertexValue p)
    (drawdown (T.descend v).schedule) ht htquarter hH (Shallow.intervalMass_positive T r) hhp hKe
    hHs.2 hMratio (hdebtFrac.trans (by linarith only [hηt]))
  have hsource := nearby_fallback_height_lower T v r B Λ η (tileSourceHeight T r) L
    hB hΛ hηhalf hv hr hpadV hlog hHs.1
  have hlower := exterior_boundary_lower u γ (tileSourceHeight T r) (T.vertexValue v) (T.vertexValue p)
    (drawdown (T.descend v).schedule) (nearbySourceConstant L) C hu (nearbySourceConstant_positive L) hC
    hhv (drawdown_nonneg _) hKe hsource htarget
  exact ⟨hH,hhp4,hdebtQuarter,hKe,hbound.trans hprofile,hlower⟩

end
end SilverAudit.Tiles
