-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowClockScaling

namespace SilverAudit.Shallow
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 4600000

/-- The squared source norm is selected from actual tree data. Every
numerical margin and the relative negative-mass condition is discharged
using three good pivots and the cancellation-free root. Only literal
properties of the chosen first arc remain as input. -/
theorem actual_shallow_norm_choice (c0 : ℝ) (hc0 : 0 ≤ c0) :
    ∃ C δ e0 : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧ 0<e0 ∧
      ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
        T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
        T.IsJointGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
        terminalPathPadding p Λ=0 → ¬T.Cancels p η →
        B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
        B/(T.vertexValue (p++[true])-B) ≤ η →
        ∀ N F Z c e : ℝ,0<N → 0<F → 0 ≤ Z → Z ≤ 1 → 0 ≤ c → c ≤ c0 →
          0 ≤ e → e ≤ e0 → F/T.intervalMass ((p++[true])++[false]) ≤ 1+e →
          Z*(F/T.intervalMass ((p++[true])++[false])) ≤ e →
          let θ := physicalClocks T p
          let a := clockRatio θ
          let H := clockHeight θ
          let D := clockD θ
          let ε := negativeMass (T.descend (p++[false])).schedule
          ∃ X : ℝ,0<X ∧ a*F ≤ H ∧
            a^2*D*N+(H^2/(θ 1))*(a*N*Z/H) ≤ X ∧
            (7/4)*(((θ 0)/(θ 1))*a^2*N+(H^2/(θ 1))*(a*N*Z/H)) ≤ X ∧
            (ε/H)*a*(c*N/F) ≤ X/H-a*N*Z/H ∧
            (X/(a^2*D*N))*(F/(θ 4))^2 ≤ 1+C*e := by
  obtain ⟨K,σ,δg,hK,hcK,hσ,hδg,hδgh,hgood⟩ := actual_good_shallow_neighborhood c0 hc0
  obtain ⟨e1,d0,C,he1,hd0,hC,hchoose⟩ := physical_norm_choice K σ hK hσ
  obtain ⟨Cn,δn,hCn,hδn,hδnh,hnegative⟩ := shallow_left_negative_mass
  let δ := min δg (min δn (d0/Cn))
  let e0 := min e1 (1/4)
  have hδ : 0<δ := lt_min hδg (lt_min hδn (div_pos hd0 hCn))
  refine ⟨C,δ,e0,hC,hδ,(min_le_left _ _).trans hδgh,lt_min he1 (by norm_num),
    fun T p B Λ η hT hB hΛ hη hηδ hp hL hR hterm hcancel hpad hpadL hpadR N F Z c e hN hF hZ hZ1 hc hcc he hee hFM hZFM => ?_⟩
  let θ := physicalClocks T p
  have hηg := hηδ.trans (min_le_left _ _)
  have hηn := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCnη : Cn*η ≤ d0 := by
    have hh := (le_div_iff₀ hCn).mp (hηδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh]
  have hpc := physical_clock_conditions T p B K σ hp.1.1
    (hgood T p B Λ η hB hΛ hη hηg hp.1 hL hR hterm hpad hpadL hpadR)
  obtain ⟨hpos,hH,ha,hD,hr0,hrK,hs0,hsK,hsσ,hz0,hzK,hcoef⟩ := hpc
  have hεd := hnegative T p B Λ η hT hB hΛ hη hηn hp hL hR hterm hcancel hpad hpadL hpadR
  have he1' : e ≤ e1 := hee.trans (min_le_left _ _)
  have hequarter : e ≤ 1/4 := hee.trans (min_le_right _ _)
  have hcK' : c ≤ K := hcc.trans hcK
  have hε0 : 0 ≤ negativeMass (T.descend (p++[false])).schedule := SignedPhase.negativeMass_nonnegative _
  obtain ⟨X,hX,hnorm,hheight,hroom,hfactor⟩ := hchoose (θ 0) (θ 1) (θ 2) (clockHeight θ) (clockRatio θ)
    (clockD θ) N F (θ 4) Z (negativeMass (T.descend (p++[false])).schedule) c e
    (hpos 1) hH ha hD hN hF (hpos 4) rfl hr0 hrK hs0 hsK hsσ hzK hc hcK' hZ hZ1 hε0
    (hεd.trans hCnη) he he1' hFM hZFM
  refine ⟨X,hX,?_,hnorm,hheight,hroom,hfactor⟩
  have hFbound : F ≤ (1+e)*(θ 4) := (div_le_iff₀ (hpos 4)).mp hFM
  have hh := mul_le_mul_of_nonneg_left hFbound ha.le
  have hcoeff := hcoef e he hequarter
  nlinarith only [hh,hcoeff]

end
end SilverAudit.Shallow
