-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaskedPowerAccounting

namespace SilverAudit.Transport
open Bands Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 10000000

theorem exponential_padding_small (a : ℝ) :
    ∀ᶠ u : ℝ in atTop,1 ≤ u ∧ u*Real.exp (-u/8) ≤ u^(-a) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+a) (1/8) (by norm_num)
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℝ)] with u hu hu1
  have hu0 : 0<u := by linarith
  have hh := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hu0.le (-a))
  have hid : u^(-a)*(u^(1+a)*Real.exp (-(1/8:ℝ)*u))=u*Real.exp (-u/8) := by
    rw [← mul_assoc,← Real.rpow_add hu0,show -a+(1+a)=(1:ℝ) by ring,Real.rpow_one]
    congr 1
    ring
  rw [hid,mul_one] at hh
  exact ⟨hu1,hh⟩

/-- Source powerkept transfer on actual bands, for every bounded mask
supported on actual good vertices. The marked-gain input is the quantity
already proved for the literal logistic mask. -/
theorem masked_power_budget_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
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
      let V := T.effectiveOpenBand B l r
      ∀ (H : List Bool → ℝ) (M : ℝ),(∀ v ∈ V,0 ≤ H v ∧ H v ≤ 1) →
        (∀ v ∈ V,0<H v → T.IsJointGood v B Λ η) →
        (∑ v ∈ V,(1-H v)*T.effectiveWeight B v*T.splitGain v B Λ) ≤ M*rankW D k →
        (∑ v ∈ V,T.splitDrop v B Λ) ≤
          Silver.coefficient*(∑ v ∈ V,T.effectiveWeight B v*H v*T.effectiveGain v Λ)+
            (Silver.coefficient*M+C*u^(-a))*rankW D k := by
  obtain ⟨G,δ,hG,hδ,ug,hug,hg⟩ := effective_gains_lemma D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨P,hP,up,hup,hp⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hδ)
  obtain ⟨ue,hue⟩ := eventually_atTop.mp (exponential_padding_small a)
  let C := G*G+G*P+1
  have hC : 0<C := by dsimp only [C]; positivity
  let u0 := max ug (max up (max uη ue))
  refine ⟨C,hC,u0,hug.trans (le_max_left _ _),?_⟩
  filter_upwards [hg,hp,rankHeight_eventually_positive D] with k hgk hpk hh
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hug',hup',huη',hue'⟩ := hlimits
  have hu1 : 1 ≤ u := hug.trans hug'
  have hu0 : 0<u := by linarith
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hηδ : η ≤ δ := huη u huη'
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hBud := hpk u hup' hmargin
  dsimp only
  intro l r hl hlr hr H M hH hSupport hMarked
  let V := T.effectiveOpenBand B l r
  let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
  let debt := fun v => T.effectiveWeight B v*(T.leftDebt v/(T.vertexValue v-B))
  let e := fun v => G*η*debt v+G*T.effectiveWeight B v*Real.exp (-u/8)
  have hS : ∀ v ∈ V,0<H v → v ∈ S := by
    intro v hv hpos
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hSupport v hv hpos⟩
  have hGain := hgk u hug' hmargin η hη hηδ l r hl hlr hr
  have hDebt := masked_sum_le_supported V S H debt hH hS (fun v hv =>
    mul_nonneg (T.effectiveWeight_nonneg B v) (div_nonneg (T.leftDebt_nonneg v)
      (sub_pos.mpr (Finset.mem_filter.mp hv).2.1.1).le))
  have hDebt' : (∑ v ∈ V,H v*debt v) ≤ G*W := hDebt.trans hGain.2.2
  have hBL : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hlow : Real.log (Real.exp (u/8)-B) ≤ l :=
    (Real.log_le_log (sub_pos.mpr hBL) (sub_le_sub_right (Real.exp_le_exp.mpr (show u/8 ≤ u/4 by linarith)) B)).trans hl
  have hhigh : r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) := by
    have hs := hBud.sliding
    have hlogu : 0 ≤ Silver.nu⁻¹*Real.log u := mul_nonneg (inv_nonneg.mpr Silver.nu_positive.le) (Real.log_nonneg hu1)
    linarith only [hr,hs,hlogu,Silver.log_rho_positive]
  have hWeight0 := effective_band_weight_budget xs (u/8) ((1+3*ξ)*u) B Λ W u P l r
    (Real.exp_pos _) (by nlinarith) hBL hlow hhigh hBud.full
  have hWeight : (∑ v ∈ V,T.effectiveWeight B v) ≤ P*W*u :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : V ⊆ T.effectiveVertexBand B l r)
      (fun v hv hn => T.effectiveWeight_nonneg B v)).trans hWeight0
  have hMaskedWeight := (masked_sum_le_supported V V H (T.effectiveWeight B) hH
    (fun v hv hp => hv) (fun v hv => T.effectiveWeight_nonneg B v)).trans hWeight
  have hAll : ∀ v ∈ V,T.splitDrop v B Λ ≤ Silver.coefficient*T.effectiveWeight B v*T.splitGain v B Λ :=
    fun v hv => actual_split_drop_le_gain T B Λ hBud.pad_large hΛ v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
  have hGood : ∀ v ∈ V,0<H v → T.splitDrop v B Λ ≤
      Silver.coefficient*T.effectiveWeight B v*T.effectiveGain v Λ+e v := by
    intro v hv hpos
    have hp := (hGain.1 v (hS v hv hpos)).2
    change T.splitDrop v B Λ ≤ Silver.coefficient*T.effectiveWeight B v*T.effectiveGain v Λ+
      (G*η*(T.effectiveWeight B v*(T.leftDebt v/(T.vertexValue v-B)))+G*T.effectiveWeight B v*Real.exp (-u/8))
    nlinarith only [hp]
  have hError : (∑ v ∈ V,H v*e v) ≤ C*W*η := by
    have heq : (∑ v ∈ V,H v*e v)=G*η*(∑ v ∈ V,H v*debt v)+
        (G*Real.exp (-u/8))*(∑ v ∈ V,H v*T.effectiveWeight B v) := by
      simp only [e,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro v hv <;> ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hDebt' (mul_nonneg hG.le hη)
    have h2 := mul_le_mul_of_nonneg_left hMaskedWeight (mul_nonneg hG.le (Real.exp_nonneg (-u/8)))
    have h3 := mul_le_mul_of_nonneg_left (hue u hue').2 (mul_nonneg (mul_nonneg hG.le hP.le) hW)
    have h4 : 0 ≤ W*η := mul_nonneg hW hη
    dsimp only [C]
    nlinarith only [h1,h2,h3,h4]
  have htransfer := finite_masked_power_transfer V (T.effectiveWeight B) (fun v => T.splitDrop v B Λ)
    (fun v => T.splitGain v B Λ) (fun v => T.effectiveGain v Λ) H e Silver.coefficient (M*W) (C*W*η)
    Silver.coefficient_positive.le hH hAll hGood hMarked hError
  change _ ≤ Silver.coefficient*(∑ v ∈ V,T.effectiveWeight B v*H v*T.effectiveGain v Λ)+(Silver.coefficient*M+C*η)*W
  nlinarith only [htransfer]

end
end SilverAudit.Transport
