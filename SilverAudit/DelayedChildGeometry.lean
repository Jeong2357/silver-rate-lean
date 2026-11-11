-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DescentFrontier

namespace SilverAudit.Bands
open Silver Set
noncomputable section
set_option maxHeartbeats 3600000

theorem good_child_mass_lower (η : ℝ) (hη : 0 ≤ η) (hηsmall : η ≤ 1/4) (P : GoodPivot η) :
    P.t ≤ P.a ∧ P.t ≤ P.b := by
  obtain ⟨hlogA,hlogB⟩ := log_distance_components P.a P.b P.t η hη P.log_bound
  have hA := log_close_mass P.a P.t η P.a_positive P.scale_positive hη (by linarith) hlogA
  have hB := log_close_mass P.b P.t η P.b_positive P.scale_positive hη (by linarith) hlogB
  have hratioA : 1 ≤ P.a/P.t := by nlinarith [(abs_le.mp hA).1,rho_bounds.1]
  have hratioB : 1 ≤ P.b/P.t := by nlinarith [(abs_le.mp hB).1,rho_bounds.1]
  constructor
  · simpa only [one_mul] using (le_div_iff₀ P.scale_positive).mp hratioA
  · simpa only [one_mul] using (le_div_iff₀ P.scale_positive).mp hratioB

theorem ScheduleTree.good_child_mass_lower (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηsmall : η ≤ 1/4) (hg : T.IsGood p B Λ η) :
    T.vertexValue p-B ≤ T.paddedMass (p++[b]) B Λ := by
  have hh := SilverAudit.Bands.good_child_mass_lower η hη hηsmall (T.goodPivot p B Λ η hB hΛ hg)
  cases b
  · exact hh.1
  · exact hh.2

def ScheduleTree.DelayedChild (T : ScheduleTree) (p : List Bool) (b : Bool) (B l ell : ℝ) : Prop :=
  max (max (T.vertexValue (p++[b])-B) 0) (Real.exp l) < Real.exp (-ell)*(T.vertexValue p-B)

def ScheduleTree.delayedGoodVertices (T : ScheduleTree) (B Λ η l r ell : ℝ) : Finset (List Bool) := by
  classical
  exact (T.effectiveVertexBand B l r).filter (fun p => T.IsGood p B Λ η ∧ ∃ b : Bool,T.DelayedChild p b B l ell)

theorem child_path_injective (p q : List Bool) (b c : Bool) (h : p++[b]=q++[c]) : p=q := by
  have hh := congrArg List.dropLast h
  simpa using hh

theorem delayed_width (ε : ℝ) (hε : 0<ε) (hε1 : ε<1) :
    0 < -Real.log ε ∧ Real.exp (-(-Real.log ε))=ε := by
  exact ⟨neg_pos.mpr (Real.log_neg hε hε1),by rw [neg_neg,Real.exp_log hε]⟩

/-- Actual descendants of a delayed child are still below the delayed
pivot scale. Every selected descent vertex stays inside the original band. -/
theorem delayed_child_descent_data (T : ScheduleTree) (hT : T.Cartesian) (p d : List Bool) (b : Bool)
    (B Λ η l r ε : ℝ) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηsmall : η ≤ 1/4)
    (hε : 0<ε) (hεsmall : ε ≤ 1/4) (hp : p ∈ T.effectiveVertexBand B l r)
    (hg : T.IsGood p B Λ η) (hdelay : T.DelayedChild p b B l (-Real.log ε))
    (hdesc : MaxMassDescent T B Λ (B+Real.exp l) (T.paddedMass (p++[b]) B Λ) (p++[b]) d) :
    B+Real.exp l<T.vertexValue p ∧ 0<T.paddedMass (p++[b]) B Λ ∧
    (∀ q ∈ descentVertices (p++[b]) d,
      T.vertexValue q-B ≤ ε*T.paddedMass (p++[b]) B Λ ∧ q ∈ T.effectiveVertexBand B l r) ∧
    (T.vertexValue ((p++[b])++d) ≤ B+Real.exp l → (p++[b])++d ∈ T.frontierPaths (B+Real.exp l)) := by
  have hmass := T.good_child_mass_lower p b B Λ η hB hΛ hη hηsmall hg
  have hwidth := (delayed_width ε hε (by linarith)).2
  have hdelay' : max (max (T.vertexValue (p++[b])-B) 0) (Real.exp l)<ε*(T.vertexValue p-B) := by
    simpa only [ScheduleTree.DelayedChild,hwidth] using hdelay
  have ht : 0<T.vertexValue p-B := sub_pos.mpr hg.1
  have hparent : B+Real.exp l<T.vertexValue p := by
    have hh := (le_max_right (max (T.vertexValue (p++[b])-B) 0) (Real.exp l)).trans_lt hdelay'
    nlinarith only [hh,ht,hεsmall]
  have hθ : 0 ≤ B+Real.exp l := by linarith [Real.exp_pos l]
  refine ⟨hparent,ht.trans_le hmass,?_,?_⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have hdata := hdesc.interior j (Finset.mem_range.mp hj)
    have hpos : 0<T.vertexValue ((p++[b])++d.take j) := hθ.trans_lt hdata.1
    have hqv := (T.vertexValue_positive_iff hT _).mp hpos
    have hchild := T.ancestor_value_le hT (p++[b]) (d.take j) hqv
    have hqv' : p++(b::d.take j) ∈ T.vertexPaths := by simpa only [List.append_assoc,List.singleton_append] using hqv
    have hpval := T.ancestor_value_le hT p (b::d.take j) hqv'
    have hpval' : T.vertexValue ((p++[b])++d.take j) ≤ T.vertexValue p := by
      simpa only [List.append_assoc,List.singleton_append] using hpval
    have hsmall : T.vertexValue ((p++[b])++d.take j)-B ≤ ε*T.paddedMass (p++[b]) B Λ := by
      have hchildsmall := (le_max_left (T.vertexValue (p++[b])-B) 0).trans
        (le_max_left (max (T.vertexValue (p++[b])-B) 0) (Real.exp l))
      have hm := mul_le_mul_of_nonneg_left hmass hε.le
      linarith only [hchild,hchildsmall,hdelay',hm]
    have htq : 0<T.vertexValue ((p++[b])++d.take j)-B := by linarith [hdata.1,Real.exp_pos l]
    have hl : l ≤ Real.log (T.vertexValue ((p++[b])++d.take j)-B) :=
      ((Real.lt_log_iff_exp_lt htq).mpr (by linarith [hdata.1])).le
    have hr : Real.log (T.vertexValue ((p++[b])++d.take j)-B) ≤ r :=
      (Real.log_le_log htq (sub_le_sub_right hpval' B)).trans ((Finset.mem_filter.mp hp).2.2.2)
    exact ⟨hsmall,Finset.mem_filter.mpr ⟨hqv,by linarith [htq],hl,hr⟩⟩
  · intro hend
    exact hdesc.endpoint_frontier hT hθ ⟨p,b,rfl,hparent⟩ hend

end
end SilverAudit.Bands
