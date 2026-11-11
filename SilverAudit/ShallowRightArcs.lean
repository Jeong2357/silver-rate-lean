-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowActualSetup
import SilverAudit.MixedBlocks

namespace SilverAudit.Shallow
open Silver Bands Arc Glue SignedIntervals
noncomputable section
set_option maxHeartbeats 4600000

/-- Both actual right-subtree arcs, uniformly on the logarithmic scale.
The first arc has a frozen-height interface, and the second permits an
arbitrarily large following exterior checkpoint. -/
theorem actual_shallow_right_arcs : ∃ C δ u0 : ℝ,0<C ∧ 0<δ ∧ 1 ≤ u0 ∧
    ∀ u : ℝ,u0 ≤ u → ∀ (T : ScheduleTree) (p : List Bool) (B Λ η h : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.IsGood (p++[true]) B Λ η →
      terminalPathPadding (p++[true]) Λ=0 → B/(T.vertexValue (p++[true])-B) ≤ η →
      u/8 ≤ Real.log (T.vertexValue (p++[true])-B) → 2<h →
      ∃ first second : ArcBlock,
        first.b=T.vertexValue (p++[true]) ∧ second.b=h ∧
        List.ofFn first.data.steps=(T.descend ((p++[true])++[false])).schedule++[T.vertexValue (p++[true])] ∧
        List.ofFn second.data.steps=(T.descend ((p++[true])++[true])).schedule++[h] ∧
        first.D ≤ (1+C/u)*T.intervalMass ((p++[true])++[false]) ∧
        second.D ≤ (1+C/u)*T.intervalMass ((p++[true])++[true]) ∧
        ∃ ell Z : ℝ,FirstBounds first ell first.D 2 Z ∧ Z ≤ 1 ∧
          Z*(first.D/T.intervalMass ((p++[true])++[false])) ≤ C/u := by
  obtain ⟨Ct,ut,hCt,hut,htaper⟩ := shallow_taper_arc
  obtain ⟨Co,uo,hCo,huo,hordinary⟩ := shallow_ordinary_arc
  let C := Ct+Co+1
  let δ := min (1/2) (1/(2*(2*rho+1)))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos (by norm_num) (by nlinarith [rho_positive]))
  refine ⟨C,δ,max ut uo,by dsimp [C]; positivity,hδ,hut.trans (le_max_left _ _),
    fun u hu T p B Λ η h hB hΛ hη hηδ hg hterm hpad hlog hh => ?_⟩
  have hut' : ut ≤ u := (le_max_left _ _).trans hu
  have huo' : uo ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0<u := by linarith [hut.trans hut']
  have hηhalf : η ≤ 1/2 := hηδ.trans (min_le_left _ _)
  have hsmall : (2*rho+1)*η ≤ 1/2 := by
    have hden : 0<2*(2*rho+1) := by nlinarith [rho_positive]
    have h0 := (le_div_iff₀ hden).mp (hηδ.trans (min_le_right _ _))
    nlinarith only [h0]
  let t := T.vertexValue (p++[true])-B
  have ht : 0<t := sub_pos.mpr hg.1
  have hmass := good_virtual_mass_ratios T (p++[true]) B Λ η hB hΛ hη hηhalf hg hterm
  have hb : 1<T.vertexValue (p++[true]) := by linarith [hg.1]
  have hvalues : ∀ b : Bool,t ≤ T.intervalMass ((p++[true])++[b]) ∧
      T.intervalMass ((p++[true])++[b]) ≤ 4*t := by
    intro b
    have he := hmass.1 b
    have he' : |T.intervalMass ((p++[true])++[b])/t-rho| ≤ 1/2 := by
      change |T.intervalMass ((p++[true])++[b])/t-rho| ≤ _ at he
      nlinarith only [he,hpad,hsmall]
    have hlo : 1 ≤ T.intervalMass ((p++[true])++[b])/t := by linarith only [(abs_le.mp he').1,rho_bounds.1]
    have hhi : T.intervalMass ((p++[true])++[b])/t ≤ 4 := by linarith only [(abs_le.mp he').2,rho_bounds.2]
    exact ⟨by simpa only [one_mul] using (le_div_iff₀ ht).mp hlo,(div_le_iff₀ ht).mp hhi⟩
  let L := (T.descend ((p++[true])++[false])).schedule
  let R := (T.descend ((p++[true])++[true])).schedule
  let leftSteps : Fin L.length → ℝ := fun i => L[i.val]
  let rightSteps : Fin R.length → ℝ := fun i => R[i.val]
  have hLS : List.ofFn leftSteps=L := List.ofFn_getElem
  have hRS : List.ofFn rightSteps=R := List.ofFn_getElem
  have hAL := intervalMass_positive T ((p++[true])++[false])
  have hAR := intervalMass_positive T ((p++[true])++[true])
  have hleftlog : u/8 ≤ Real.log (T.intervalMass ((p++[true])++[false])) :=
    hlog.trans (Real.log_le_log ht (hvalues false).1)
  have hrightlog : u/8 ≤ Real.log (T.intervalMass ((p++[true])++[true])) :=
    hlog.trans (Real.log_le_log ht (hvalues true).1)
  have hpadt := (div_le_iff₀ ht).mp hpad
  have hηt := mul_le_mul_of_nonneg_right hηhalf ht.le
  have hbleft : T.intervalMass ((p++[true])++[false])/8 ≤ T.vertexValue (p++[true]) := by
    have hm := (hvalues false).2
    dsimp only [t] at hm
    linarith only [hm,hB,hg.1]
  have hbleftup : T.vertexValue (p++[true]) ≤ 2*T.intervalMass ((p++[true])++[false]) := by
    have hm := (hvalues false).1
    dsimp only [t] at hpadt hηt hm
    linarith only [hpadt,hηt,hm,hB]
  obtain ⟨first,hfb,hfs,hfD,ell,Z,hbounds,hZ,hZF⟩ := htaper u hut' L.length leftSteps
    (T.vertexValue (p++[true])) (T.intervalMass ((p++[true])++[false])) hAL hleftlog
    (by rw [hLS]; rfl) hb hbleft hbleftup
  obtain ⟨second,hsb,hss,hsD⟩ := hordinary u huo' R.length rightSteps h (T.intervalMass ((p++[true])++[true])) hAR hrightlog
    (by rw [hRS]; rfl) (by linarith)
  have hCt : Ct/u ≤ C/u := div_le_div_of_nonneg_right (by dsimp [C]; linarith) hu0.le
  have hCo : Co/u ≤ C/u := div_le_div_of_nonneg_right (by dsimp [C]; linarith) hu0.le
  rw [hLS] at hfs
  rw [hRS] at hss
  refine ⟨first,second,hfb,hsb,hfs,hss,?_,?_,ell,Z,hbounds,hZ,hZF.trans hCt⟩
  · exact hfD.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hCt) hAL.le)
  · exact hsD.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hCo) hAR.le)

theorem amplitudes_prepend_two {k : ℕ} (first second : ArcBlock) (rest : Fin k → ArcBlock) :
    amplitudes (k+2) (Fin.cons first (Fin.cons second rest)) (Fin.last (k+2))=
      ((first.b-1)/first.D)*((second.b-1)/second.D)*(∏ i : Fin k,((rest i).b-1)/(rest i).D) := by
  rw [amplitudes_product,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

end
end SilverAudit.Shallow
