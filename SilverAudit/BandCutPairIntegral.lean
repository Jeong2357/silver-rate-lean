-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.VisiblePairIntegralBound

namespace SilverAudit.Tiles
open Bands SignedIntervals Filter MeasureTheory Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 6800000

/-- The source gain-integral estimate, on the actual counterexample
bands. No cut construction, count envelope or integral budget is assumed:
all are obtained from the earlier fully proved source lemmas. -/
theorem band_cut_pair_integral (D : CounterexampleRanks) (ξ c1 θ a L : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β Ct Cfb cstar CI : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<Ct ∧ 0<Cfb ∧ 0<cstar ∧ 0<CI ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
      let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
      ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ Ct*rankW D k*u^β ∧
        (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ Ct*rankW D k ∧
        (∫ y in lo..hi,Real.exp (Silver.nu*y)*
          adjacentPositiveScore (VisibleTilePair T Outer (S\M) u B Λ η L y)
            (pairScore T u Λ Cfb cstar) (cutBlocks T (B+Real.exp y))) ≤ CI*rankW D k := by
  obtain ⟨γ,β,Ct,Cfb,F,cstar,hγ,hγa,hβ,hCt,hCfb,hF,hcstar,ut,hut,ht⟩ :=
    band_cut_pair_construction D ξ c1 θ a L hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨P,hP,ub,hub,hb⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨F0,hF0,uf,huf,hf⟩ := uniform_band_conditions D (1/8) (1+3*ξ) c1 θ hc1
    (by linarith) (by linarith) hθ hθ1
  let K := 2+3*ξ
  let CI := 4*P+8*F*K
  have hCI : 0<CI := by dsimp only [CI,K]; positivity
  let u0 := max ut (max ub uf)
  refine ⟨γ,β,Ct,Cfb,cstar,CI,hγ,hγa,hβ,hCt,hCfb,hcstar,hCI,u0,hut.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hb,hf] with k htk hbk hfk
  intro u hu hmargin
  have hut' : ut ≤ u := (le_max_left _ _).trans hu
  have hub' : ub ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huf' : uf ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu1 : 1 ≤ u := hut.trans hut'
  have hu0 : 0<u := by linarith
  have hbudget := hbk u hub' hmargin
  obtain ⟨hB,hphi,hscale⟩ := hfk.2.2.2 u huf' hmargin
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi
  obtain ⟨M,hM,hMw,hdebt,hpoint⟩ := htk u hut' hmargin l r lo hi hl hlr hr hlo hlohi hhi
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  have h8 : u/8 ∈ Icc ((1/8)*u) ((1+3*ξ)*u) := ⟨by linarith,by nlinarith⟩
  have hhalf8 : 2*B ≤ Real.exp (u/8) := (hscale (u/8) h8).1
  have hBL : B<Real.exp (u/8) := by linarith [Real.exp_pos (u/8)]
  have hquarter : Real.exp (u/8) ≤ Real.exp (u/4) := Real.exp_le_exp.mpr (by linarith)
  have hupper : Real.exp (u/8) ≤ Real.exp ((1+2*ξ)*u) := Real.exp_le_exp.mpr (by nlinarith)
  have hlowerLog : Real.log (Real.exp (u/8)-B) ≤ Real.log (Real.exp (u/4)-B) :=
    Real.log_le_log (sub_pos.mpr hBL) (sub_le_sub_right hquarter B)
  have hupperLog : Real.log (Real.exp ((1+2*ξ)*u)-B) ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) :=
    Real.log_le_log (by linarith) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
  have hpeak : ∃ i : Fin xs.length,Real.exp ((1+3*ξ)*u)<rankedValue xs.length (fun j => xs[j.val]) i := by
    refine ⟨D.rank k,?_⟩
    exact (hscale ((1+3*ξ)*u) ⟨by nlinarith,le_rfl⟩).2.2.1
  have hcount : ∀ y ∈ Icc lo hi,Real.exp (Silver.nu*y)*
      ((effectiveRankCount xs.length (fun i => xs[i.val]) B y : ℝ)+1) ≤ 2*W := by
    intro y hy
    exact band_cut_count_density xs B Λ W u ξ P y hu0 hξ hB0 hBL hbudget hpeak
      ⟨hlowerLog.trans (hlo.trans hy.1),hy.2.trans (hhi.trans hupperLog)⟩
  have hlog := (hbudget.integrated lo hi (hlowerLog.trans hlo) hlohi (hhi.trans hupperLog)).1
  have hwidth : hi-lo ≤ K*u := by
    have hbottom := (effective_log_threshold_bounds (u/4) B hB0 (hhalf8.trans hquarter)).1
    have htop := (effective_log_threshold_bounds ((1+2*ξ)*u) B hB0 (hhalf8.trans hupper)).2
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [hh]
    dsimp only [K]
    nlinarith only [hbottom,htop,hlog2,hlo,hhi,hu1,mul_pos hξ hu0]
  refine ⟨M,hM,hMw,hdebt,?_⟩
  exact visible_pair_integral_bound xs Outer (S\M) u B Λ η L Cfb cstar F P W K lo hi hu0 hF.le hfk.1.le
    hlohi hwidth (fun y hy => hpoint y) hcount hlog

end
end SilverAudit.Tiles
