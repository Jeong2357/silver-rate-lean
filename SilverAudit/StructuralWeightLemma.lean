-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandLayerBudgets

namespace SilverAudit.Bands
open Silver Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- All conclusions of the structural-weight lemma for the actual joint
signed/positive good set. The fixed-width layer constant is explicit. -/
theorem structural_weight_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ ell C : ℝ,0<ell ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let W := rankW D k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        (∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p) ≤ C*W*u^(2*a) ∧
        (∀ L : ℝ,0<L →
          (∑ p ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B p)+
            (∑ p ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B p)+
              (∑ p ∈ T.bottomLayer B l r L,T.effectiveWeight B p) ≤ (C+(2*Real.exp L)^nu)*W) ∧
        (∑ p ∈ T.closeBadChildParents B Λ η l r ell,T.effectiveWeight B p) ≤ C*W*u^(2*a) ∧
        (∑ p ∈ T.badParentGoodChildren B Λ η l r,T.effectiveWeight B p) ≤ C*W*u^(2*a) := by
  let β := 1+3*ξ
  have hcα : c1<(1/8:ℝ) := by linarith
  have hαβ : (1/8:ℝ) ≤ β := by dsimp [β]; linarith
  obtain ⟨ell,δ,D0,hell,hδ,hD0,uD,huD,hdelayed⟩ := delayed_band_lemma D (1/8) β c1 θ hc1 hcα hαβ hθ hθ1
  obtain ⟨Q,hQ,uQ,huQ,hbad⟩ := joint_bad_weight_lemma D (1/8) β c1 θ a hc1 hcα hαβ hθ hθ1 ha
  obtain ⟨P,hP,uP,huP,hbudgets⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hδ)
  let Aell := (2*Real.exp ell)^nu
  have hAell : 0<Aell := Real.rpow_pos_of_pos (by positivity) _
  let C := 2*Q+D0+2+Aell+Real.exp (nu*ell)*Q+1
  have hexQ : 0<Real.exp (nu*ell)*Q := mul_pos (Real.exp_pos _) hQ
  have hC : 0<C := by dsimp [C]; linarith
  have hQC : Q ≤ C := by dsimp [C]; linarith
  have h2QC : 2*Q ≤ C := by dsimp [C]; linarith
  have hDC : D0+2 ≤ C := by dsimp [C]; linarith
  have hparentC : Aell+Real.exp (nu*ell)*Q ≤ C := by dsimp [C]; linarith
  let u0 := max uD (max uQ (max uP (max uη (8*Real.log 2))))
  refine ⟨ell,C,hell,hC,u0,huD.trans (le_max_left _ _),?_⟩
  filter_upwards [hdelayed,hbad,hbudgets,rankHeight_eventually_positive D,
    (rankX_tendsto D).eventually_gt_atTop 0] with k hd hq hb hh hX
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hud,huq,hup,hueta,hularge⟩ := hlimits
  have huone : 1 ≤ u := huD.trans hud
  have hu0 : 0<u := by linarith
  have hbud := hb u hup hmargin
  have hdel := hd u hud hmargin
  have hbad' := hq u huq hmargin
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  let η := u^(-a)
  have hT : T.Cartesian := cartesianTree_valid xs
  have hB0 : 0 ≤ B := Real.exp_nonneg _
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hη : 0 ≤ η := (Real.rpow_pos_of_pos hu0 _).le
  have hηδ : η ≤ δ := huη u hueta
  have hUpow : 1 ≤ u^(2*a) := Real.one_le_rpow huone (by positivity)
  have hWU : W ≤ W*u^(2*a) := by nlinarith
  have hBU8 : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBU4 : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBUH : B<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  dsimp only
  intro l r hl hlr hr
  have houterL : Real.log (Real.exp ((1/8)*u)-B) ≤ l := by
    have hh' := Real.log_le_log (sub_pos.mpr hBU8)
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith : u/8 ≤ u/4)) B)
    have heq : (1/8:ℝ)*u=u/8 := by ring
    rw [heq]
    exact hh'.trans hl
  have houterH : r ≤ Real.log (Real.exp (β*u)-B) := by
    have hh' : Real.log (Real.exp ((1+2*ξ)*u)-B) ≤ Real.log (Real.exp (β*u)-B) :=
      Real.log_le_log (sub_pos.mpr hBUH)
        (sub_le_sub_right (Real.exp_le_exp.mpr (by change (1+2*ξ)*u ≤ (1+3*ξ)*u; nlinarith)) B)
    exact hr.trans hh'
  have hbadU := hbad' l r houterL hlr houterH
  have hdelayU : (∑ p ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B p) ≤ D0*W :=
    (T.jointDelayed_weight_le B Λ η l r ell).trans (hdel l r houterL hlr houterH η hη hηδ)
  have hloghi := (Real.le_log_iff_exp_le (sub_pos.mpr hBUH)).mp hr
  have hθheight : B+Real.exp r<rankHeight D k := by
    calc
      _ ≤ Real.exp ((1+2*ξ)*u) := by linarith
      _ ≤ Real.exp ((1-θ)*rankX D k) := Real.exp_le_exp.mpr (by nlinarith)
      _ < Real.exp (rankX D k) := Real.exp_lt_exp.mpr (by nlinarith only [hθ,hX])
      _ = _ := Real.exp_log hh
  have hrank := (strictRankCount_lt_iff xs.length (fun j => xs[j.val]) (B+Real.exp r) (D.rank k)).mpr hθheight
  have hK : 1 ≤ strictRankCount xs.length (fun j => xs[j.val]) (B+Real.exp r) := by omega
  have hlayers := band_layer_budgets xs u ξ c1 Λ W P l r huone hularge hξ.le hc1small hbud hl hlr hr hK
  have hparents := T.closeBadChildParents_weight hT B Λ η l r ell hB0
  have hchildren := T.badParentGoodChildren_weight hT B Λ η l r hB0
  have hbadC : (∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p) ≤ C*W*u^(2*a) := by
    exact hbadU.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQC hW) (Real.rpow_nonneg hu0.le _))
  refine ⟨hbadC,?_,?_,?_⟩
  · intro L hL
    have hconst := mul_le_mul_of_nonneg_right hDC hW
    linarith only [hdelayU,hlayers.1,hlayers.2 L,hconst]
  · have hnear : (∑ p ∈ T.bottomLayer B l r ell,T.effectiveWeight B p) ≤ Aell*W := hlayers.2 ell
    have hnearU := mul_le_mul_of_nonneg_left hWU hAell.le
    have hbadScaled := mul_le_mul_of_nonneg_left hbadU (Real.exp_nonneg (nu*ell))
    have hconst := mul_le_mul_of_nonneg_right hparentC (mul_nonneg hW (Real.rpow_nonneg hu0.le (2*a)))
    nlinarith only [hparents,hnear,hnearU,hbadScaled,hconst]
  · have hconst := mul_le_mul_of_nonneg_right h2QC (mul_nonneg hW (Real.rpow_nonneg hu0.le (2*a)))
    nlinarith only [hchildren,hbadU,hconst]

end
end SilverAudit.Bands
