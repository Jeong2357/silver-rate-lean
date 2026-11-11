-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.JointParentCover

namespace SilverAudit.Bands
open Silver Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

def ScheduleTree.cancellationVertices (T : ScheduleTree) (B Λ η l r : ℝ) : Finset (List Bool) := by
  classical
  exact (T.effectiveVertexBand B l r).filter (fun p => T.IsJointGood p B Λ η ∧ T.Cancels p η)

/-- The cancellation targets in the exterior-target proof have total
weight O(W*u^(2a)); their signed/positive mass cost is paid by actual
negative-mass shadows, bad parents, and the actual upper frontier. -/
theorem cancellation_weight_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        (∑ p ∈ T.cancellationVertices B Λ η l r,T.effectiveWeight B p) ≤ C*rankW D k*u^(2*a) := by
  classical
  obtain ⟨δ,hδ,hδq,hshadow⟩ := cancellation_shadow_weight
  obtain ⟨P,hP,uP,huP,hbudgets⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨Q,hQ,uQ,huQ,hbad⟩ := joint_bad_weight_lemma D (1/8) (1+3*ξ) c1 θ a hc1 (by linarith)
    (by linarith) hθ hθ1 ha
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hδ)
  let M := shadowMass nu (Real.log rho/4) (Real.log rho/2)
  have hM : 0<M := shadowMass_positive nu (Real.log rho/4) (Real.log rho/2) nu_positive (by linarith [log_rho_positive])
  let R := 2*P/M
  have hR : 0<R := div_pos (by positivity) hM
  let C := R+2+2*Q+1
  have hC : 0<C := by dsimp [C]; positivity
  have hconst : R+2+2*Q ≤ C := by dsimp [C]; linarith
  let u0 := max uP (max uQ (max uη (max (8*Real.log 8) (8*Real.log 2))))
  refine ⟨C,hC,u0,huP.trans (le_max_left _ _),?_⟩
  filter_upwards [hbudgets,hbad,counterexample_good_nonterminal D θ hθ hθ1,rankHeight_eventually_positive D,
    (rankX_tendsto D).eventually_gt_atTop 0] with k hb hq hn hh hX
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hup,huq,hueta,hularge,hulog2⟩ := hlimits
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
  have hη : 0<η := Real.rpow_pos_of_pos hu0 _
  have hηδ : η ≤ δ := huη u hueta
  have hηq : η ≤ 1/4 := hηδ.trans hδq
  have hBU8 : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBU4 : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBUH : B<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  dsimp only
  intro l r hl hlr hr
  let S := T.cancellationVertices B Λ η l r
  let S0 := T.jointParentSubset S B Λ η
  have hsub : S ⊆ T.effectiveVertexBand B l r := Finset.filter_subset _ _
  have hsub0 : S0 ⊆ S := Finset.filter_subset _ _
  have hgoodS : ∀ v ∈ S,T.IsJointGood v B Λ η := fun v hv => (Finset.mem_filter.mp hv).2.1
  have houterL : Real.log (Real.exp (u/8)-B) ≤ l :=
    (Real.log_le_log (sub_pos.mpr hBU8) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith : u/8 ≤ u/4)) B)).trans hl
  have houterH : r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) := by
    have he : Real.log (Real.exp ((1+2*ξ)*u)-B) ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) :=
      Real.log_le_log (sub_pos.mpr hBUH) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
    exact hr.trans he
  have hshadowBudget : (∫ y in l+Real.log rho/4..r+Real.log rho/2,
      Real.exp (nu*y)*effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y) ≤ P*W := by
    have hτ : 0 ≤ nu⁻¹*Real.log u := mul_nonneg (inv_nonneg.mpr nu_positive.le) (Real.log_nonneg huone)
    have hslide : Real.log (Real.exp ((1+2*ξ)*u)-B)+nu⁻¹*Real.log u+Real.log rho ≤
        Real.log (Real.exp ((1+3*ξ)*u)-B) := hbud.sliding
    exact hbud.negative _ _ (by linarith [log_rho_positive]) (by linarith [log_rho_positive]) (by linarith [log_rho_positive])
  have hstep : ∀ v ∈ T.effectiveVertexBand B l r,T.vertexValue v ≤ Real.exp ((1-θ)*rankX D k) := by
    intro v hv
    have hlog := (Finset.mem_filter.mp hv).2
    have hhi := (Real.log_le_log_iff (sub_pos.mpr hlog.1) (sub_pos.mpr hBUH)).mp (hlog.2.2.trans hr)
    have he := Real.exp_le_exp.mpr (show (1+2*ξ)*u ≤ (1-θ)*rankX D k by nlinarith)
    linarith only [hhi,he]
  have hgood0 : ∀ v ∈ S0,T.IsJointGood v B Λ η ∧ terminalPathPadding v Λ=0 ∧
      B ≤ (T.vertexValue v-B)/4 ∧ T.Cancels v η ∧
      ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η := by
    intro v hv
    obtain ⟨hvS,p,b,heq,hparent⟩ := Finset.mem_filter.mp hv
    have hg := (Finset.mem_filter.mp hvS).2
    have hvband := hsub hvS
    have hlog := (Finset.mem_filter.mp hvband).2
    have hlow := (Real.log_le_log_iff (sub_pos.mpr hBU4) (sub_pos.mpr hlog.1)).mp (hl.trans hlog.2.1)
    have hpad := band_pad_ratio u c1 (T.vertexValue v-B) huone hularge (by linarith) hlow
    have hnonterm := hn T v B η hB hη.le (by linarith) hg.1.1 (hstep v hvband)
    exact ⟨hg.1,hnonterm.2,hpad.2.1,hg.2,p,b,heq,hparent.1⟩
  have hcost := hshadow xs S0 B Λ η l r (P*W) hB hΛ hη hηδ hlr hgood0
    (fun v hv => (Finset.mem_filter.mp (hsub (hsub0 hv))).2.2) hshadowBudget
  change (∑ v ∈ S0,T.effectiveWeight B v) ≤ 2*(P*W)/(u^(-a)*M) at hcost
  rw [tolerance_inverse u a M (2*(P*W)) hu0] at hcost
  have hRidentity : 2*(P*W)/M=R*W := by dsimp only [R]; ring
  rw [hRidentity] at hcost
  have hbadU := (hq u huq hmargin) l r (by
    have heq : (1/8:ℝ)*u=u/8 := by ring
    simpa only [heq] using houterL) hlr houterH
  have hheight : B+Real.exp r<rankHeight D k := by
    have hexpr := (Real.le_log_iff_exp_le (sub_pos.mpr hBUH)).mp hr
    calc
      _ ≤ Real.exp ((1+2*ξ)*u) := by linarith
      _ ≤ Real.exp ((1-θ)*rankX D k) := Real.exp_le_exp.mpr (by nlinarith)
      _ < Real.exp (rankX D k) := Real.exp_lt_exp.mpr (by nlinarith only [hθ,hX])
      _ = _ := Real.exp_log hh
  have hrank := (strictRankCount_lt_iff xs.length (fun j => xs[j.val]) (B+Real.exp r) (D.rank k)).mpr hheight
  have hK : 1 ≤ strictRankCount xs.length (fun j => xs[j.val]) (B+Real.exp r) := by omega
  have hroots := (band_layer_budgets xs u ξ c1 Λ W P l r huone hulog2 hξ.le hc1small hbud hl hlr hr hK).1
  have hcover := joint_parent_remainder_weight T hT S B Λ η l r hB0.le hsub hgoodS
  have hUa : u^a ≤ u^(2*a) := Real.rpow_le_rpow_of_exponent_le huone (by linarith)
  have hRaise := mul_le_mul_of_nonneg_left hUa (mul_nonneg hR.le hW)
  have hWU : W ≤ W*u^(2*a) := by nlinarith [Real.one_le_rpow huone (by positivity : 0 ≤ 2*a)]
  have hCscale := mul_le_mul_of_nonneg_right hconst (mul_nonneg hW (Real.rpow_nonneg hu0.le (2*a)))
  change (∑ v ∈ S,T.effectiveWeight B v) ≤ C*W*u^(2*a)
  nlinarith only [hcover,hcost,hbadU,hroots,hRaise,hWU,hCscale]

end
end SilverAudit.Bands
