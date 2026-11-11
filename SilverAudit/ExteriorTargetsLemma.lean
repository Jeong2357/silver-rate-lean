-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorTargetsFinite

namespace SilverAudit.Bands
open Silver SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5800000

/-- Every exterior-target conclusion, uniformly on actual counterexample
bands. The exceptional set is constructed, and all five budget inputs
come from previously proved properties of the original signed schedule. -/
theorem exterior_targets_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β C : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
        ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
          (∀ v ∈ S\M,let p := followingExterior v
            ∃ j : ℕ,v=exteriorLine p (j+1) ∧ p ∈ T.effectiveVertexBand B l r ∧
              (∀ i : ℕ,i ≤ j+1 → T.IsJointGood (exteriorLine p i) B Λ η) ∧
              T.vertexValue p/T.vertexValue v ≤ C*u^γ ∧
              negativeMass (T.descend v).schedule ≤ C*u^(-a+γ)*T.intervalMass v) ∧
          (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ C*rankW D k := by
  classical
  obtain ⟨P,hP,uP,huP,hbudgets⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨Q,hQ,uQ,huQ,hbad⟩ := joint_bad_weight_lemma D (1/8) (1+3*ξ) c1 θ a hc1 (by linarith)
    (by linarith) hθ hθ1 ha
  obtain ⟨R,hR,uR,huR,hcancel⟩ := cancellation_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨F,δF,hF,hδF,uF,huF,hgain⟩ := effective_gains_lemma D ξ c1 θ hξ hc1 hc1small hθ hθ1
  let A := P+Q+R+F+3
  have hA : 0<A := by dsimp [A]; positivity
  have hPA : P ≤ A := by dsimp [A]; linarith
  have hQA : Q ≤ A := by dsimp [A]; linarith
  have hRA : R ≤ A := by dsimp [A]; linarith
  have hFA : F ≤ A := by dsimp [A]; linarith
  have h2A : 2 ≤ A := by dsimp [A]; linarith
  obtain ⟨γ,β,δ,C,hγ,hγa,hβ,hδ,hC,hfinite⟩ := exterior_targets_finite a A ha ha2 hA
  let δ0 := min δ (min δF (1/4))
  have hδ0 : 0<δ0 := lt_min hδ (lt_min hδF (by norm_num))
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hδ0)
  let u0 := max uP (max uQ (max uR (max uF (max uη (max (8*Real.log 8) (8*Real.log 2))))))
  refine ⟨γ,β,C,hγ,hγa,hβ,hC,u0,huP.trans (le_max_left _ _),?_⟩
  filter_upwards [hbudgets,hbad,hcancel,hgain,counterexample_good_nonterminal D θ hθ hθ1,
    rankHeight_eventually_positive D,(rankX_tendsto D).eventually_gt_atTop 0]
    with k hb hq hc hf hn hh hX
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hup,huq,hur,huf,hueta,hularge,hulog2⟩ := hlimits
  have huone : 1 ≤ u := huP.trans hup
  have hu0 : 0<u := by linarith
  have hbud := hb u hup hmargin
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  let η := u^(-a)
  have hT : T.Cartesian := cartesianTree_valid xs
  have hB : 2 ≤ B := hbud.pad_large
  have hB0 : 0<B := Real.exp_pos _
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hη0 : η ≤ δ0 := huη u hueta
  have hηδ : η ≤ δ := hη0.trans (min_le_left _ _)
  have hηF : η ≤ δF := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηq : η ≤ 1/4 := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBU8 : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBU4 : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBUH : B<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  dsimp only
  intro l r hl hlr hr
  let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
  have houterL : Real.log (Real.exp (u/8)-B) ≤ l :=
    (Real.log_le_log (sub_pos.mpr hBU8) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith : u/8 ≤ u/4)) B)).trans hl
  have houterH : r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) := by
    have he : Real.log (Real.exp ((1+2*ξ)*u)-B) ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) :=
      Real.log_le_log (sub_pos.mpr hBUH) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
    exact hr.trans he
  have hstep : ∀ v ∈ T.effectiveVertexBand B l r,T.vertexValue v ≤ Real.exp ((1-θ)*rankX D k) := by
    intro v hv
    have hlog := (Finset.mem_filter.mp hv).2
    have hhi := (Real.log_le_log_iff (sub_pos.mpr hlog.1) (sub_pos.mpr hBUH)).mp (hlog.2.2.trans hr)
    have he := Real.exp_le_exp.mpr (show (1+2*ξ)*u ≤ (1-θ)*rankX D k by nlinarith)
    linarith only [hhi,he]
  have hvertices : ∀ v ∈ S,v.all id=false ∧ terminalPathPadding v Λ=0 ∧ B ≤ (T.vertexValue v-B)/4 := by
    intro v hv
    obtain ⟨hvband,hvgood⟩ := Finset.mem_filter.mp hv
    have hlog := (Finset.mem_filter.mp hvband).2
    have hlow := (Real.log_le_log_iff (sub_pos.mpr hBU4) (sub_pos.mpr hlog.1)).mp (hl.trans hlog.2.1)
    have hpad := band_pad_ratio u c1 (T.vertexValue v-B) huone hularge (by linarith) hlow
    have hnt := hn T v B η hB hη (by linarith) hvgood.1 (hstep v hvband)
    exact ⟨hnt.1,hnt.2,hpad.2.1⟩
  have hbadU := (hq u huq hmargin) l r (by
    have heq : (1/8:ℝ)*u=u/8 := by ring
    simpa only [heq] using houterL) hlr houterH
  have hcancelU := hc u hur hmargin l r hl hlr hr
  have hgainU := (hf u huf hmargin) η hη hηF l r hl hlr hr
  have hbandU := effective_band_weight_budget xs (u/8) ((1+3*ξ)*u) B Λ W u P l r hB0
    (by nlinarith) hBU8 houterL houterH hbud.full
  have hheight : B+Real.exp r<rankHeight D k := by
    have hexpr := (Real.le_log_iff_exp_le (sub_pos.mpr hBUH)).mp hr
    calc
      _ ≤ Real.exp ((1+2*ξ)*u) := by linarith
      _ ≤ Real.exp ((1-θ)*rankX D k) := Real.exp_le_exp.mpr (by nlinarith)
      _ < Real.exp (rankX D k) := Real.exp_lt_exp.mpr (by nlinarith only [hθ,hX])
      _ = _ := Real.exp_log hh
  have hrank := (strictRankCount_lt_iff xs.length (fun j => xs[j.val]) (B+Real.exp r) (D.rank k)).mpr hheight
  have hK : 1 ≤ strictRankCount xs.length (fun j => xs[j.val]) (B+Real.exp r) := by omega
  have hrootsU := (band_layer_budgets xs u ξ c1 Λ W P l r huone hulog2 hξ.le hc1small hbud hl hlr hr hK).1
  exact hfinite T B Λ u W l r hT hB hΛ huone hW hηδ hvertices
    (hbadU.trans (by nlinarith only [mul_le_mul_of_nonneg_right hQA (mul_nonneg hW (Real.rpow_nonneg hu0.le (2*a)))]))
    (hcancelU.trans (by nlinarith only [mul_le_mul_of_nonneg_right hRA (mul_nonneg hW (Real.rpow_nonneg hu0.le (2*a)))]))
    (hrootsU.trans (mul_le_mul_of_nonneg_right h2A hW))
    (hbandU.trans (by nlinarith only [mul_le_mul_of_nonneg_right hPA (mul_nonneg hW hu0.le)]))
    (hgainU.2.2.trans (mul_le_mul_of_nonneg_right hFA hW))

end
end SilverAudit.Bands
