-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DescendantExceptionCover

namespace SilverAudit.Tiles
open Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 7500000

theorem tile_depth_loss_absorbed (α β : ℝ) (hαβ : α<β) :
    ∀ᶠ u : ℝ in atTop,1 ≤ u ∧ u^α*(8:ℝ)^tileDepth u ≤ u^β := by
  let gap := β-α
  have hgap : 0<gap := sub_pos.mpr hαβ
  filter_upwards [(tileDepth_power_decay 8 gap (by norm_num) hgap).eventually_le_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with u hdec hu
  have hu0 : 0<u := by linarith
  refine ⟨hu,?_⟩
  have hm := mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hu0.le β)
  have hid : u^β*(u^(-gap)*(8:ℝ)^tileDepth u)=u^α*(8:ℝ)^tileDepth u := by
    rw [← mul_assoc,← Real.rpow_add hu0]
    congr 1
    dsimp only [gap]
    ring
  simpa only [hid,mul_one] using hm

/-- Source logarithmic-depth descendant exclusions, with every missing
descendant included. The uniform loss is absorbed into a fixed exponent
strictly between 2a and 1; no descendant regularity is assumed. -/
theorem descendant_exclusion_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ ell β C : ℝ,0<ell ∧ 2*a<β ∧ β<1 ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
      ∀ S : Finset (List Bool),S ⊆ Outer →
        (∑ v ∈ missingDescendantRoots S Outer (tileDepth u+2),T.effectiveWeight B v) ≤ C*rankW D k*u^β := by
  obtain ⟨ell,Ce,hell,hCe,ue,hue,he⟩ := gap_exception_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨δ,hδ,hfinite⟩ := descendant_exception_weight
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hδ)
  let β := (1+2*a)/2
  have hβlo : 2*a<β := by dsimp only [β]; linarith
  have hβhi : β<1 := by dsimp only [β]; linarith
  obtain ⟨ud,hud⟩ := eventually_atTop.mp (tile_depth_loss_absorbed (2*a) β hβlo)
  let C := 64*Ce
  have hC : 0<C := by dsimp only [C]; positivity
  let u0 := max ue (max uη (max ud (Real.log 2/c1)))
  refine ⟨ell,β,C,hell,hβlo,hβhi,hC,u0,hue.trans (le_max_left _ _),?_⟩
  filter_upwards [he,rankHeight_eventually_positive D] with k hek hh
  intro u hu hmargin
  have hue' : ue ≤ u := (le_max_left _ _).trans hu
  have huη' : uη ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hud' : ud ≤ u := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu
  have hulog : Real.log 2/c1 ≤ u := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu
  have hu1 : 1 ≤ u := hue.trans hue'
  have hu0 : 0<u := by linarith
  have hW : 0<rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hη : 0 ≤ u^(-a) := Real.rpow_nonneg hu0.le _
  have hηδ : u^(-a) ≤ δ := huη u huη'
  dsimp only
  intro l r hl hlr hr S hS
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hB : 2 ≤ B := by
    have htwo : Real.log 2 ≤ c1*u := by
      have hh := (div_le_iff₀ hc1).mp hulog
      nlinarith only [hh]
    have he := Real.exp_le_exp.mpr htwo
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have hf := hfinite T S B Λ η l r ell (tileDepth u+2) (cartesianTree_valid _) hB
    (by linarith [D.padding_large k]) hη hηδ hS
  have hE := (hek u hue' hmargin l r hl hlr hr).2
  have hscale := mul_le_mul_of_nonneg_left hE (pow_nonneg (by norm_num : (0:ℝ) ≤ 8) (tileDepth u+2))
  have hpow := (hud u hud').2
  have hpowScale := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by dsimp only [C]; positivity : 0 ≤ C) hW.le)
  have hid : (8:ℝ)^(tileDepth u+2)*(Ce*W*u^(2*a))=C*W*(u^(2*a)*(8:ℝ)^tileDepth u) := by
    rw [pow_add]
    norm_num
    dsimp only [C]
    ring
  rw [hid] at hscale
  nlinarith only [hf,hscale,hpowScale]

end
end SilverAudit.Tiles
