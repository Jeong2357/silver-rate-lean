-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileClockNeighborhood
import SilverAudit.TilePhaseSchedule
import SilverAudit.HighSourceData

namespace SilverAudit.Tiles
open Bands HighParameters HighNeighborhood HighInterpolation Trajectory
noncomputable section
set_option maxHeartbeats 5200000

def tileSourceHeight (T : ScheduleTree) (v : List Bool) : ℝ := clockMass T v 3+clockPivot T v 1
def tileBeta (T : ScheduleTree) (v : List Bool) (Ke H : ℝ) : ℝ :=
  (clockMass T v 6/Ke)*H/(clockMass T v 5+clockPivot T v 2)
def tileNormFactor (T : ScheduleTree) (v : List Bool) (Ke : ℝ) : ℝ :=
  let θ := actualParameters T v (clockMass T v 3)
  θ 0^2*(clockMass T v 6/Ke)^2*determinant1 θ*determinant2 θ
def tileScore (T : ScheduleTree) (v : List Bool) (Λ cstar : ℝ) : ℝ :=
  (∑ i : Fin 7,gainWeight i/HighAffine.D.real*T.effectiveGain (v++treeWords (HighVariation.parentNode i)) Λ)+
    cstar*(∑ i : Fin 7,|T.effectiveGain (v++treeWords (HighVariation.parentNode i)) Λ|)

theorem tileBeta_clock (T : ScheduleTree) (v : List Bool) (s Ke H : ℝ) (hs : s ≠ 0) :
    actualParameters T v s 15*(clockMass T v 6/Ke)*H/H2 (actualParameters T v s)=tileBeta T v Ke H := by
  rw [actualParameters_inverse_scale,(sourceHeight_actualParameters T v s).2]
  unfold tileBeta
  field_simp
  <;> ring

theorem tileSourceHeight_clock (T : ScheduleTree) (v : List Bool) (s : ℝ) (hs : s ≠ 0) :
    H1 (actualParameters T v s)/actualParameters T v s 15=tileSourceHeight T v := by
  rw [actualParameters_inverse_scale,(sourceHeight_actualParameters T v s).1]
  unfold tileSourceHeight
  field_simp

/-- An actual eight-phase tile, with its literal signed schedule, source
height, retained suffix energy and exact seven-gain score. Clock nearness
is derived from goodness. Only the explicit beta and negative-mass
inequalities remain as numeric inputs to be discharged by the full tile. -/
theorem actual_high_tile : ∃ δ ε cneg cstar : ℝ,
    0<δ ∧ δ ≤ 1/2 ∧ 0<ε ∧ 0<cneg ∧ 0<cstar ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      ∀ (h H : ℝ),0<h-1-SignedIntervals.drawdown (T.descend v).schedule → 0<H →
      tileBeta T v (h-1-SignedIntervals.drawdown (T.descend v).schedule) H ≤ rq+ε →
      SignedIntervals.negativeMass (T.descend v).schedule/clockMass T v 3 ≤
        cneg*tileBeta T v (h-1-SignedIntervals.drawdown (T.descend v).schedule) H →
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      ∀ (n : ℕ) (D : Data E n),D.x 0 ≠ 0 → SourceBounds D H →
      let Ke := h-1-SignedIntervals.drawdown (T.descend v).schedule
      let allSteps := ((T.descend v).schedule++[h])++List.ofFn D.steps
      ∃ R : Data (Extended E) allSteps.length,
        List.ofFn R.steps=allSteps ∧ R.x 0 ≠ 0 ∧ SourceBounds R (tileSourceHeight T v) ∧
        tileScore T v Λ cstar ≤ Real.log (‖D.x 0‖^2*tileNormFactor T v Ke/‖R.x 0‖^2) ∧
        R.d (Fin.last allSteps.length)+‖R.g (Fin.last allSteps.length)‖^2/2=
          D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D := by
  obtain ⟨κ,hκ,εclock,hεclock,ε,hε,cneg,hcneg,cstar,hcstar,hhigh⟩ := high_lemma
  obtain ⟨δ,hδ,hδhalf,hbox⟩ := actual_high_clock_neighborhood εclock hεclock
  refine ⟨δ,ε,cneg,cstar,hδ,hδhalf,hε,hcneg,hcstar,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad h H hKe hH hβ hneg E _ _ _ n D hD hb
  dsimp only
  let s := clockMass T v 3
  let θ := actualParameters T v s
  let Ke := h-1-SignedIntervals.drawdown (T.descend v).schedule
  let a2 := clockMass T v 6/Ke
  have hs : 0<s := clockMass_positive T v 3
  have hη1 : η<1 := by linarith [hηδ.trans hδhalf]
  have hp := actualParameters_positive T v s B Λ η hs hB hΛ hη1 hgood
  have hμ : 0<θ 15 := div_pos (by norm_num) hs
  have ha2 : 0<a2 := div_pos (clockMass_positive T v 6) hKe
  have hclockβ : θ 15*a2*H/H2 θ=tileBeta T v Ke H := tileBeta_clock T v s Ke H hs.ne'
  have hmax : θ 15*a2*H/H2 θ ≤ rq+ε := by rw [hclockβ]; exact hβ
  have hN : θ 15*totalNegative (tileGaps T v) ≤ cneg*(θ 15*a2*H/H2 θ) := by
    rw [hclockβ]
    change (1/s)*totalNegative (tileGaps T v) ≤ _
    rw [totalNegative_tileGaps T v B Λ η hB hgood]
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul,s,Ke] using hneg
  obtain ⟨family,hscore⟩ := hhigh E θ (hbox T v B Λ η hB hΛ hη hηδ hv hgood hpad)
    a2 H hμ ha2 hH hmax n D hD hb (tileGaps T v) (tileSteps T v h)
    (tile_gap_clocks T v s B Λ η hs hB hΛ hη1 hgood)
    (tile_phase_clocks T v s h B Λ η hs hB hΛ hη1 hgood)
    (tile_terminal_clock T v s h B Λ η hs hB hΛ hη1 hgood hKe) hN
  let W := family (HighNeighborhood.selectSign (HighClockMap.gainOf θ))
  have hfull := W.full_source_data hμ hp.2.2.1
  dsimp only at hfull
  rw [tile_phase_schedule T v h B Λ η hB hgood] at hfull
  obtain ⟨R,hsteps,hsource,hR,hbounds,henergy,hpreserve⟩ := hfull
  have hheight : H1 θ/θ 15=tileSourceHeight T v := tileSourceHeight_clock T v s hs.ne'
  rw [hheight] at hbounds
  refine ⟨R,hsteps,hR,hbounds,?_,henergy,hpreserve⟩
  change (∑ i : Fin 7,gainWeight i/HighAffine.D.real*HighClockMap.gainOf θ i)+
      cstar*(∑ i : Fin 7,|HighClockMap.gainOf θ i|) ≤
    Real.log (‖D.x 0‖^2*θ 0^2*a2^2*determinant1 θ*determinant2 θ/‖W.source‖^2) at hscore
  have hgain (i : Fin 7) : HighClockMap.gainOf θ i=T.effectiveGain (v++treeWords (HighVariation.parentNode i)) Λ :=
    gainOf_actualParameters T v s B Λ η hs hB hΛ hη1 hv hgood i
  simp_rw [hgain] at hscore
  rw [hsource]
  change tileScore T v Λ cstar ≤ Real.log (‖D.x 0‖^2*tileNormFactor T v Ke/‖W.source‖^2)
  unfold tileScore tileNormFactor
  have heq : ‖D.x 0‖^2*(θ 0^2*a2^2*determinant1 θ*determinant2 θ)=
      ‖D.x 0‖^2*θ 0^2*a2^2*determinant1 θ*determinant2 θ := by ring
  rw [heq]
  exact hscore

end
end SilverAudit.Tiles
