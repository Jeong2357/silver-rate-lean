-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorAddress

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 3600000

/-- Fixed geometric contraction and fixed step growth suffice for the
exterior-target argument; both follow from the proved sharp good-edge laws. -/
theorem good_edge_contraction : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.IsGood p B Λ η → T.IsGood (p++[b]) B Λ η →
      T.effectiveWeight B (p++[b]) ≤ (3/4)*T.effectiveWeight B p ∧
      T.vertexValue p ≤ (4*rho)*T.vertexValue (p++[b]) := by
  obtain ⟨C,hC,δ0,hδ0,hbound⟩ := cartesian_good_edges
  let δ := min δ0 (min (1/(4*C)) (rho⁻¹/(2*C)))
  have hρi : 0<rho⁻¹ := inv_pos.mpr rho_positive
  have hδ : 0<δ := lt_min hδ0 (lt_min (div_pos (by norm_num) (by positivity)) (div_pos hρi (by positivity)))
  refine ⟨δ,hδ,fun T p b B Λ η hB hΛ hη hηδ hp hv => ?_⟩
  have hη0 : η ≤ δ0 := hηδ.trans (min_le_left _ _)
  have hηC : C*η ≤ 1/4 := by
    have hle : η ≤ 1/(4*C) := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ (by positivity : 0<4*C)).mp hle
    nlinarith
  have hηρ : C*η ≤ rho⁻¹/2 := by
    have hle : η ≤ rho⁻¹/(2*C) := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm := (le_div_iff₀ (by positivity : 0<2*C)).mp hle
    nlinarith
  have hh := hbound T p b B Λ η hB hΛ hη hη0 hp hv
  have hwp : 0<T.effectiveWeight B p := by
    unfold ScheduleTree.effectiveWeight
    rw [max_eq_left (sub_nonneg.mpr hp.1.le)]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hp.1) _
  have hweightRatio : T.effectiveWeight B (p++[b])/T.effectiveWeight B p ≤ 3/4 := by
    linarith [(abs_le.mp hh.2.2).2]
  have hscaleRatio : rho⁻¹/2 ≤ (T.vertexValue (p++[b])-B)/(T.vertexValue p-B) := by
    linarith [(abs_le.mp hh.1).1]
  have hscale := (le_div_iff₀ (sub_pos.mpr hp.1)).mp hscaleRatio
  have hscale' : (T.vertexValue p-B)/(2*rho) ≤ T.vertexValue (p++[b])-B := by
    have heq : (T.vertexValue p-B)/(2*rho)=rho⁻¹/2*(T.vertexValue p-B) := by ring
    rw [heq]
    exact hscale
  have hm := (div_le_iff₀ (by nlinarith [rho_positive] : 0<2*rho)).mp hscale'
  refine ⟨(div_le_iff₀ hwp).mp hweightRatio,?_⟩
  have hchild : 0<T.vertexValue (p++[b]) := by linarith [hv.1]
  nlinarith [rho_bounds.1]

def ScheduleTree.GoodPath (T : ScheduleTree) (p d : List Bool) (B Λ η : ℝ) : Prop :=
  ∀ j : ℕ,j ≤ d.length → T.IsGood (p++d.take j) B Λ η

theorem ScheduleTree.GoodPath.root {T : ScheduleTree} {p d : List Bool} {B Λ η : ℝ}
    (h : T.GoodPath p d B Λ η) : T.IsGood p B Λ η := by
  simpa only [List.take_zero,List.append_nil] using h 0 (Nat.zero_le _)

theorem ScheduleTree.GoodPath.tail {T : ScheduleTree} {p d : List Bool} {b : Bool} {B Λ η : ℝ}
    (h : T.GoodPath p (b::d) B Λ η) : T.GoodPath (p++[b]) d B Λ η := by
  intro j hj
  have hh := h (j+1) (by simp only [List.length_cons]; omega)
  simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using hh

theorem good_path_contraction : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p d : List Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.GoodPath p d B Λ η →
      T.effectiveWeight B (p++d) ≤ (3/4:ℝ)^d.length*T.effectiveWeight B p ∧
      T.vertexValue p ≤ (4*rho)^d.length*T.vertexValue (p++d) := by
  obtain ⟨δ,hδ,hstep⟩ := good_edge_contraction
  refine ⟨δ,hδ,fun T p d B Λ η hB hΛ hη hηδ hpath => ?_⟩
  induction d generalizing p with
  | nil => simp
  | cons b d ih =>
    have ht := hpath.tail
    have hfirst := hstep T p b B Λ η hB hΛ hη hηδ hpath.root ht.root
    have hrest := ih (p++[b]) ht
    have hw := mul_le_mul_of_nonneg_left hfirst.1 (by positivity : 0 ≤ (3/4:ℝ)^d.length)
    have hs := mul_le_mul_of_nonneg_left hrest.2 (by nlinarith [rho_positive] : 0 ≤ 4*rho)
    simp only [List.length_cons,List.append_assoc,List.singleton_append,pow_succ] at *
    constructor <;> nlinarith only [hfirst.1,hfirst.2,hrest.1,hrest.2,hw,hs]

end
end SilverAudit.Bands
