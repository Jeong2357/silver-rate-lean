-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AdmissibleTileSelection

namespace SilverAudit.Tiles
open Bands Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 9000000

/-- Source Proposition tile-budget. The retained set is the literal
good, exterior-retained, good-parent, depth-(d+2) good-descendant,
half-exposed set. Both estimates hold uniformly on actual bands. -/
theorem tile_budget_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ L β C cstar : ℝ,0<L ∧ β<1 ∧ 0<C ∧ 0<cstar ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        lo ≤ l → r+Real.log Silver.rho/2 ≤ hi →
      let V := T.effectiveOpenBand B l r
      let S := T.jointGoodVertices V B Λ η
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
      ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
        let A := admissibleTiles T Outer M u B Λ η L l r
        (∑ v ∈ V\A,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
        (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ C*rankW D k := by
  classical
  obtain ⟨L,Ch,hL,hCh,uh,huh,hh⟩ := band_half_exposure_exclusion D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨γ,βt,Ct,Cs,cstar,hγ,hγa,hβt,hCt,hCs,hcstar,ut,hut,ht⟩ :=
    band_exposed_tile_score D ξ c1 θ a L hξ hc1 hc1small hθ hθ1 ha ha2 hL.le
  obtain ⟨ell,βd,Cd,hell,hβdlo,hβd,hCd,ud,hud,hd⟩ :=
    descendant_exclusion_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨Cp,hCp,up,hup,hp⟩ := tile_parent_exclusion_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  let β := max βt βd
  let C := Ct+Cd+Cp+Ch+Cs+1
  have hβ : β<1 := max_lt hβt hβd
  have hC : 0<C := by dsimp only [C]; positivity
  let u0 := max uh (max ut (max ud up))
  refine ⟨L,β,C,cstar,hL,hβ,hC,hcstar,u0,huh.trans (le_max_left _ _),?_⟩
  filter_upwards [hh,ht,hd,hp,rankHeight_eventually_positive D] with k hhk htk hdk hpk hheight
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨huh',hut',hud',hup'⟩ := hlimits
  have hu1 : 1 ≤ u := huh.trans huh'
  have hu0 : 0<u := by linarith
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hheight _)).le
  have hpowt : u^βt ≤ u^β := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
  have hpowd : u^βd ≤ u^β := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
  have hpow2 : u^(2*a) ≤ u^β := Real.rpow_le_rpow_of_exponent_le hu1 (hβdlo.le.trans (le_max_right _ _))
  have hpow : 0 ≤ u^β := Real.rpow_nonneg hu0.le _
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi hlol hrhi
  let V := T.effectiveOpenBand B l r
  let S := T.jointGoodVertices V B Λ η
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  obtain ⟨M,hM,hMw,hScore⟩ := htk u hut' hmargin l r lo hi hl hlr hr hlo hlohi hhi
  let Q := tileCandidates T Outer M u B Λ η l r
  let A := admissibleTiles T Outer M u B Λ η L l r
  have hbase : A ⊆ S\M := admissibleTiles_base T Outer M u B Λ η L l r
  have hSO : S ⊆ Outer := by
    intro v hv
    obtain ⟨hvopen,hgood⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvband,hvl⟩ := Finset.mem_filter.mp hvopen
    obtain ⟨hvpath,hvB,hvlog⟩ := Finset.mem_filter.mp hvband
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvpath,hvB,hlol.trans hvlog.1,
      by linarith only [hvlog.2,hrhi,Silver.log_rho_positive]⟩,hgood⟩
  have hwindow : ∀ v ∈ S,lo ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4 ∧
      Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ hi := by
    intro v hv
    have hvlog := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2
    constructor <;> linarith only [hvlog.1,hvlog.2,hlol,hrhi,Silver.log_rho_positive]
  have hQbase : Q ⊆ S\M := tileCandidates_base T Outer M u B Λ η l r
  have hhalf := hhk u huh' hmargin l r lo hi hl hlr hr hlo hlohi hhi (S\M) Q hQbase
    (tileCandidates_parent T Outer M u B Λ η l r)
    (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun v hv => hwindow v (Finset.mem_sdiff.mp (hQbase hv)).1)
  have hdesc := hdk u hud' hmargin lo hi hlo hlohi hhi S hSO
  have hparent := hpk u hup' hmargin l r hl hlr hr
  have hremainder := admissible_tiles_remainder T Outer M u B Λ η L l r
  have htScale := mul_le_mul_of_nonneg_left hpowt (mul_nonneg hCt.le hW)
  have hdScale := mul_le_mul_of_nonneg_left hpowd (mul_nonneg hCd.le hW)
  have hpScale := mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hCp.le hW)
  have hhScale := mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hCh.le hW)
  refine ⟨M,hM,?_,?_,?_⟩
  · change _ ≤ C*W*u^β
    have hCW := mul_le_mul_of_nonneg_right (show Ct ≤ C by dsimp only [C]; linarith) (mul_nonneg hW hpow)
    nlinarith only [hMw,htScale,hCW]
  · change (∑ v ∈ V\A,T.effectiveWeight B v) ≤ C*W*u^β
    change (∑ v ∈ V\A,T.effectiveWeight B v) ≤
      (∑ v ∈ V\bandParentRoots T B Λ η l r,T.effectiveWeight B v)+
      (∑ v ∈ M,T.effectiveWeight B v)+
      (∑ v ∈ missingDescendantRoots S Outer (tileDepth u+2),T.effectiveWeight B v)+
      (∑ v ∈ halfExposureFailures T Outer (S\M) Q u B Λ η L,T.effectiveWeight B v) at hremainder
    have hCW := mul_le_mul_of_nonneg_right
      (show Ct+Cd+Cp+Ch ≤ C by dsimp only [C]; linarith) (mul_nonneg hW hpow)
    nlinarith only [hremainder,hparent,hMw,hdesc,hhalf,htScale,hdScale,hpScale,hhScale,hCW]
  · have hS := hScore A hbase (fun v hv =>
      ⟨(hwindow v (Finset.mem_sdiff.mp (hbase hv)).1).1,
        (hwindow v (Finset.mem_sdiff.mp (hbase hv)).1).2,(Finset.mem_filter.mp hv).2⟩)
    have hCW := mul_le_mul_of_nonneg_right (show Cs ≤ C by dsimp only [C]; linarith) hW
    exact hS.trans hCW

end
end SilverAudit.Tiles
