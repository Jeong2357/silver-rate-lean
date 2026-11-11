-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowOrdinaryArc

namespace SilverAudit.Shallow
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem intervalMass_positive (T : ScheduleTree) (p : List Bool) : 0<T.intervalMass p := by
  unfold ScheduleTree.intervalMass
  linarith [prefixMax_nonneg (T.descend p).schedule]

theorem physicalClocks_positive (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hp : T.IsGood p B Λ η) (hL : T.IsGood (p++[false]) B Λ η) :
    ∀ i : Fin 6,0<physicalClocks T p i := by
  intro i
  fin_cases i
  · exact intervalMass_positive T _
  · exact (T.record_virtual_split _ B Λ η hB hΛ hη hL).1
  · exact intervalMass_positive T _
  · exact (T.record_virtual_split _ B Λ η hB hΛ hη hp).1
  · exact intervalMass_positive T _
  · exact intervalMass_positive T _

structure ActualSetup {n : ℕ} (Q : Trajectory.Data E n) (T : ScheduleTree) (p : List Bool) (F Z C e : ℝ) where
  sourceNorm : ℝ
  sourceNorm_positive : 0<sourceNorm
  setup : Setup (Q.isometry embedding) (freshSource sourceNorm) (embedding (Q.x 0))
  t_eq : setup.t=physicalClocks T p 0
  k_eq : setup.k=physicalClocks T p 1
  u_eq : setup.u=physicalClocks T p 2
  ell_eq : setup.ell=physicalClocks T p 3
  a_eq : setup.a=clockRatio (physicalClocks T p)
  H_eq : setup.H=clockHeight (physicalClocks T p)
  F_eq : setup.F=F
  Z_eq : setup.Z=Z
  epsilon_eq : setup.ε=negativeMass (T.descend (p++[false])).schedule
  norm_control : (sourceNorm/((clockRatio (physicalClocks T p))^2*clockD (physicalClocks T p)*‖Q.x 0‖^2))*
    (F/T.intervalMass ((p++[true])++[false]))^2 ≤ 1+C*e

/-- The actual compatible frozen suffix produces a concrete setup in one
new orthogonal dimension; no source vector, interpolation function, or
numerical feasibility assumption is supplied. -/
theorem actual_frozen_setup : ∃ C δ e0 : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧ 0<e0 ∧
    ∀ (FType : Type*) [NormedAddCommGroup FType] [InnerProductSpace ℝ FType],
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
      T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsJointGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
      terminalPathPadding p Λ=0 → ¬T.Cancels p η →
      B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
      B/(T.vertexValue (p++[true])-B) ≤ η →
      ∀ (n : ℕ) (Q : Trajectory.Data FType n) (F Z e : ℝ),Q.x 0 ≠ 0 → 0<F → 0 ≤ Z → Z ≤ 1 →
        0 ≤ e → e ≤ e0 → F/T.intervalMass ((p++[true])++[false]) ≤ 1+e →
        Z*(F/T.intervalMass ((p++[true])++[false])) ≤ e →
        (∀ i,0 ≤ inner ℝ (Q.x 0) (Q.z i) ∧ max (inner ℝ (Q.x 0) (Q.z i)-Z*‖Q.x 0‖^2) 0/F ≤ Q.d i ∧
          0 ≤ inner ℝ (Q.g i) (Q.x 0) ∧ inner ℝ (Q.g i) (Q.x 0) ≤ 2*‖Q.x 0‖^2/F) →
        Nonempty (ActualSetup Q T p F Z C e) := by
  obtain ⟨C,δ,e0,hC,hδ,hδhalf,he0,hchoose⟩ := actual_shallow_norm_choice 2 (by norm_num)
  refine ⟨C,δ,e0,hC,hδ,hδhalf,he0,
    fun FType _ _ T p B Λ η hT hB hΛ hη hηδ hp hL hR hterm hcancel hpad hpadL hpadR n Q F Z e hQ hF hZ hZ1 he hee hFM hZFM hbounds => ?_⟩
  let θ := physicalClocks T p
  let Y := Q.x 0
  let N := ‖Y‖^2
  let a := clockRatio θ
  let H := clockHeight θ
  let ε := negativeMass (T.descend (p++[false])).schedule
  let L := 2*N/F
  have hN : 0<N := sq_pos_of_pos (norm_pos_iff.mpr hQ)
  have hηhalf : η ≤ 1/2 := hηδ.trans hδhalf
  have hpos : ∀ i,0<θ i := physicalClocks_positive T p B Λ η hB hΛ (by linarith) hp.1 hL
  obtain ⟨X,hX,hcoef,hnorm,hheight,hroom,hfactor⟩ := hchoose T p B Λ η hT hB hΛ hη hηδ hp hL hR hterm hcancel
    hpad hpadL hpadR N F Z 2 e hN hF hZ hZ1 (by norm_num) le_rfl he hee hFM hZFM
  let P := liftedSetup Q Y (θ 0) (θ 1) (θ 2) (θ 3) a H F Z ε L X
    (hpos 0) (hpos 1) (hpos 2) (hpos 3) rfl rfl hF hZ hX.le hcoef
    (fun i => ⟨(hbounds i).1,(hbounds i).2.1⟩) (fun i => (hbounds i).2.2) hnorm hheight hroom
  exact ⟨⟨X,hX,P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hfactor⟩⟩

end
end SilverAudit.Shallow
