-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowActualCost

namespace SilverAudit.Shallow
open Silver Bands Arc Glue SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

/-- Uniform actual shallow construction with every prescribed arc and
positive-source suffix. The output is actual compatible finite data,
realized by its proved finite-plane Moreau envelope, with the complete
source interface and literal source fallback-cost lower bound. -/
theorem shallow_uniform_construction : ∃ C δ u0 : ℝ,0<C ∧ 0<δ ∧ 1 ≤ u0 ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ u : ℝ,u0 ≤ u → ∀ (T : ScheduleTree) (p : List Bool) (B Λ η h : ℝ),
      T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsJointGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
      terminalPathPadding p Λ=0 → ¬T.Cancels p η →
      B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
      B/(T.vertexValue (p++[true])-B) ≤ η → u/8 ≤ Real.log (T.vertexValue (p++[true])-B) → 2<h →
      ∀ (k n : ℕ) (rest : Fin k → ArcBlock) (D : Trajectory.Data (Moreau.SplitSpace E) n),
        D.x 0=WithLp.toLp 2 (1,0) → (∀ i,0 ≤ (D.z i).ofLp.1) → (∀ i,0 ≤ (D.g i).ofLp.1) →
        ∃ m : ℕ,∃ R : Trajectory.Data (Extended (Glue.Space (k+2) E)) m,
          List.ofFn R.steps=(T.descend p).schedule++[h]++blockPrefix rest (Fin.last k)++List.ofFn D.steps ∧
          R.x 0 ≠ 0 ∧ Trajectory.SourceBounds R
            (T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false])) ∧
          (D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)*(∏ i : Fin k,((rest i).b-1)/(rest i).D)^2*
            ((h-2)/ArcCost.phi (prefixMax (T.descend p).schedule))^2*
            Real.exp (-C/u-C*(|T.effectiveGain p Λ|+|T.effectiveGain (p++[false]) Λ|+|T.effectiveGain (p++[true]) Λ|)) ≤
            (R.d (Fin.last m)+‖R.g (Fin.last m)‖^2/2)/‖R.x 0‖^2 := by
  obtain ⟨Ca,δa,ua,hCa,hδa,hua,harcs⟩ := actual_shallow_right_arcs
  obtain ⟨Cn,δn,e0,hCn,hδn,hδnh,he0,hsetup⟩ := actual_frozen_setup
  let Cerr := 3*(Cn+1)*Ca
  let C := Cerr+2
  let δ := min δa δn
  let u0 := max ua (Ca/e0)
  have hCerr : 0<Cerr := by dsimp [Cerr]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,δ,u0,hC,lt_min hδa hδn,hua.trans (le_max_left _ _),
    fun E _ _ _ u hu T p B Λ η h hT hB hΛ hη hηδ hp hL hR hterm hcancel hpad hpadL hpadR hlog hh k n rest D hstart hz hg => ?_⟩
  have hua' : ua ≤ u := (le_max_left _ _).trans hu
  have huone : 1 ≤ u := hua.trans hua'
  have hu0 : 0<u := by linarith
  have hηa := hηδ.trans (min_le_left _ _)
  have hηn := hηδ.trans (min_le_right _ _)
  have hηhalf : η ≤ 1/2 := hηn.trans hδnh
  have hη1 : η<1 := by linarith
  let e := Ca/u
  have he : 0 ≤ e := (div_pos hCa hu0).le
  have hee : e ≤ e0 := by
    have hh := (div_le_iff₀ he0).mp ((le_max_right _ _).trans hu)
    exact (div_le_iff₀ hu0).mpr (by nlinarith only [hh])
  obtain ⟨first,second,hfb,hsb,hfs,hss,hfD,hsD,ell,Z,hfirst,hZ1,hZF⟩ :=
    harcs u hua' T p B Λ η h hB hΛ hη hηa hR (by rw [terminalPathPadding_right,hterm]) hpadR hlog hh
  let blocks : Fin (k+2) → ArcBlock := Fin.cons first (Fin.cons second rest)
  have hblocks : 1 ≤ k+2 := by omega
  obtain ⟨Q,hQsteps,hQ0,hQnorm,hQbounds,hQenergy⟩ := glued_frozen_data hblocks blocks D hz hg hstart ell first.D 2 Z hfirst
  have hQne : Q.x 0 ≠ 0 := by
    intro hn
    rw [hn,norm_zero,zero_pow (by decide)] at hQnorm
    norm_num at hQnorm
  have hFM : first.D/T.intervalMass ((p++[true])++[false]) ≤ 1+e :=
    (div_le_iff₀ (intervalMass_positive T _)).mpr hfD
  have hQb : ∀ i,0 ≤ inner ℝ (Q.x 0) (Q.z i) ∧ max (inner ℝ (Q.x 0) (Q.z i)-Z*‖Q.x 0‖^2) 0/first.D ≤ Q.d i ∧
      0 ≤ inner ℝ (Q.g i) (Q.x 0) ∧ inner ℝ (Q.g i) (Q.x 0) ≤ 2*‖Q.x 0‖^2/first.D := by
    intro i
    refine ⟨(hQbounds i).1,(hQbounds i).2.1,?_,?_⟩
    · rw [real_inner_comm]
      exact (hQbounds i).2.2.1
    · rw [real_inner_comm,hQnorm,mul_one]
      exact (hQbounds i).2.2.2
  obtain ⟨A⟩ := hsetup (Glue.Space (k+2) E) T p B Λ η hT hB hΛ hη hηn hp hL hR hterm hcancel hpad hpadL hpadR
    _ Q first.D Z e hQne first.denominator_positive hfirst.offset_nonnegative hZ1 he hee hFM hZF hQb
  obtain ⟨R,hRsteps,hR0,hRnorm,hRne,hRbounds,hRfinal⟩ := A.full_source_data B Λ η hB hΛ hη1 hL
  let P := ∏ i : Fin k,((rest i).b-1)/(rest i).D
  let E0 := D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2
  have hE0 : 0 ≤ E0 := add_nonneg (D.nonnegative _) (div_nonneg (sq_nonneg _) (by norm_num))
  have hamp := amplitudes_prepend_two first second rest
  change amplitudes (k+2) blocks (Fin.last (k+2))=_ at hamp
  rw [hamp,hfb,hsb] at hQenergy
  have hcost := A.cost_bound B Λ η second.D h P E0 hB hΛ hη1 hp.1 hL hR hterm hCn he
    first.denominator_positive second.denominator_positive hh hQnorm hE0 hsD hQenergy
  have hsequence : List.ofFn R.steps=(T.descend p).schedule++[h]++blockPrefix rest (Fin.last k)++List.ofFn D.steps := by
    calc
      _ = ((T.descend (p++[false])).schedule++[T.vertexValue p])++
          (blockPrefix blocks (Fin.last (k+2))++List.ofFn D.steps) := by rw [hRsteps,hQsteps]
      _ = (((T.descend (p++[false])).schedule++[T.vertexValue p])++blockPrefix blocks (Fin.last (k+2)))++List.ofFn D.steps := by simp only [List.append_assoc]
      _ = _ := by rw [shallow_chain_schedule T p h first second rest (by linarith [hp.1.1]) (by linarith [hR.1]) hfs hss]
  have hHbounds : Trajectory.SourceBounds R (T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false])) := by
    rw [A.H_eq] at hRbounds
    exact hRbounds
  have hfinalRatio : (R.d (Fin.last _)+‖R.g (Fin.last _)‖^2/2)/‖R.x 0‖^2=
      (Q.d (Fin.last _)+‖Q.g (Fin.last _)‖^2/2)/A.sourceNorm := by rw [hRnorm,hRfinal]
  let S := |T.effectiveGain p Λ|+|T.effectiveGain (p++[false]) Λ|+|T.effectiveGain (p++[true]) Λ|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hCerrC : Cerr ≤ C := by dsimp [C]; linarith
  have h2C : 2 ≤ C := by dsimp [C]; linarith
  have herror : 3*((Cn+1)*e)=Cerr/u := by dsimp only [Cerr,e]; ring
  have hexp : Real.exp (-C/u-C*S) ≤ Real.exp (-3*((Cn+1)*e)-2*S) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    have hd := div_le_div_of_nonneg_right hCerrC hu0.le
    have hm := mul_le_mul_of_nonneg_right h2C hS
    linarith only [hd,hm,herror]
  have hcoeff : 0 ≤ E0*P^2*((h-2)/ArcCost.phi (prefixMax (T.descend p).schedule))^2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hexp hcoeff
  refine ⟨_,R,hsequence,hRne,hHbounds,?_⟩
  rw [hfinalRatio]
  exact hscaled.trans hcost

end
end SilverAudit.Shallow
