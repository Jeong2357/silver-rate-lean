-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowUniformConstruction

namespace SilverAudit.Bands
open Silver Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4800000

/-- Every actual inner-band joint-good pivot is nonterminal, its relative
padding is below u^(-a), and its logarithmic scale is at least u/8.
These discharge the scale inputs of the actual interpolation constructions. -/
theorem band_good_scale_data (D : CounterexampleRanks) (ξ c1 θ a δ : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (hδ : 0<δ) :
    ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      2 ≤ B ∧ η ≤ δ ∧ ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        ∀ v ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η,
          v.all id=false ∧ terminalPathPadding v Λ=0 ∧ B/(T.vertexValue v-B) ≤ η ∧
            u/8 ≤ Real.log (T.vertexValue v-B) := by
  classical
  have hd : 0<min δ 1 := lt_min hδ (by norm_num)
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hd)
  have hpoly : Tendsto (fun u : ℝ => 2*(u^a*Real.exp (-(1/8)*u))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (1/8) (by norm_num)).const_mul 2
  obtain ⟨uE,huE⟩ := eventually_atTop.mp (hpoly.eventually_le_const (by norm_num : (0:ℝ)<1))
  let u0 := max 1 (max uη (max uE (max (Real.log 2/c1) (max (8*Real.log 8) (8*Real.log 2)))))
  refine ⟨u0,le_max_left _ _,?_⟩
  filter_upwards [counterexample_good_nonterminal D θ hθ hθ1] with k hn
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨huone,hueta,huE',hulog2,hularge,hu8log2⟩ := hlimits
  have hu0 : 0<u := by linarith
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hηδ1 : η ≤ min δ 1 := huη u hueta
  have hηδ : η ≤ δ := hηδ1.trans (min_le_left _ _)
  have hη1 : η ≤ 1 := hηδ1.trans (min_le_right _ _)
  have hB : 2 ≤ B := by
    have hh := (div_le_iff₀ hc1).mp hulog2
    have he := Real.exp_le_exp.mpr (show Real.log 2 ≤ c1*u by nlinarith only [hh])
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have hsmall : 2*Real.exp (-u/8) ≤ η := by
    have hh := huE u huE'
    have hexp : -(1/8:ℝ)*u=-u/8 := by ring
    rw [hexp] at hh
    change 2*Real.exp (-u/8) ≤ u^(-a)
    rw [Real.rpow_neg hu0.le,← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hu0 a)).mpr
    nlinarith only [hh]
  refine ⟨hB,hηδ,fun l r hl hlr hr v hv => ?_⟩
  obtain ⟨hvband,hvgood⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvpath,hvB,hvlog⟩ := Finset.mem_filter.mp hvband
  have hBL : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBH : B<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  have hlow := (Real.log_le_log_iff (sub_pos.mpr hBL) (sub_pos.mpr hvB)).mp (hl.trans hvlog.1)
  have hpad := band_pad_ratio u c1 (T.vertexValue v-B) huone hularge (by linarith) hlow
  have hpadη : B/(T.vertexValue v-B) ≤ η := hpad.2.2.trans hsmall
  have hstep : T.vertexValue v ≤ Real.exp ((1-θ)*rankX D k) := by
    have hhi := (Real.log_le_log_iff (sub_pos.mpr hvB) (sub_pos.mpr hBH)).mp (hvlog.2.trans hr)
    have he := Real.exp_le_exp.mpr (show (1+2*ξ)*u ≤ (1-θ)*rankX D k by nlinarith)
    linarith only [hhi,he]
  have hnt := hn T v B η hB hη hη1 hvgood.1 hstep
  refine ⟨hnt.1,hnt.2,hpadη,?_⟩
  have hB8 : B ≤ Real.exp (u/8) := Real.exp_le_exp.mpr (by nlinarith)
  have hE : 2*Real.exp (u/8) ≤ Real.exp (u/4) := by
    calc
      _ = Real.exp (Real.log 2+u/8) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hu8log2])
  exact (Real.le_log_iff_exp_le (sub_pos.mpr hvB)).mpr (by linarith only [hlow,hB8,hE])

end
end SilverAudit.Bands
