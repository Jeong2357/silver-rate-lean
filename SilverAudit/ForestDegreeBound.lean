-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GraphCollarVolume

namespace SilverAudit.Transport
open Bands SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

theorem bandForestGraph_degree (V : Finset (List Bool)) (v : V) :
    (Finset.univ.filter (fun w : V => (bandForestGraph V).Adj v w)).card ≤ 3 := by
  classical
  let N := Finset.univ.filter (fun w : V => (bandForestGraph V).Adj v w)
  let Q : Finset (List Bool) := {v.val.dropLast,v.val++[false],v.val++[true]}
  have hsub : N.image Subtype.val ⊆ Q := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    rcases (Finset.mem_filter.mp hw).2 with h | h
    · exact Finset.mem_insert.mpr (Or.inl h.2.symm)
    · have hh := (two_children_iff v.val w.val).mpr h
      exact Finset.mem_insert.mpr (Or.inr hh)
  have hQ : Q.card ≤ 3 := by
    change ({v.val.dropLast,v.val++[false],v.val++[true]} : Finset (List Bool)).card ≤ 3
    have h1 := Finset.card_insert_le v.val.dropLast ({v.val++[false],v.val++[true]} : Finset (List Bool))
    have h2 := Finset.card_insert_le (v.val++[false]) ({v.val++[true]} : Finset (List Bool))
    simp only [Finset.card_singleton] at h2
    omega
  have hc := (Finset.card_le_card hsub).trans hQ
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hc

/-- Fixed two-sided good-edge lengths and a positive weight loss. These
constants are uniform over all actual forest edges. -/
theorem good_forest_edge_constants : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.IsGood p B Λ η → T.IsGood (p++[b]) B Λ η →
    Real.log Silver.rho/2 ≤ Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ∧
    Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) < 2*Real.log Silver.rho ∧
    (1/4:ℝ)*T.effectiveWeight B (p++[b]) ≤ T.effectiveWeight B p-T.effectiveWeight B (p++[b]) := by
  obtain ⟨C,hC,d,hd,hgood⟩ := cartesian_good_edges
  let δ := min d (min (Real.log Silver.rho/(2*C)) (1/(4*C)))
  have hδ : 0<δ := lt_min hd (lt_min (div_pos Silver.log_rho_positive (by positivity)) (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro T p b B Λ η hB hΛ hη hηδ hp hv
  have hηd : η ≤ d := hηδ.trans (min_le_left _ _)
  have hηlog : C*η ≤ Real.log Silver.rho/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*C)).mp
      (hηδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [hh]
  have hηw : C*η ≤ 1/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*C)).mp
      (hηδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh]
  obtain ⟨h1,hlog,hweight⟩ := hgood T p b B Λ η hB hΛ hη hηd hp hv
  have hwpos : 0<T.effectiveWeight B p := by
    rw [← T.exp_effectiveWeight B p hp.1]
    exact Real.exp_pos _
  have hratio : T.effectiveWeight B (p++[b])/T.effectiveWeight B p ≤ 3/4 := by
    have hh := (abs_le.mp hweight).2
    linarith only [hh,hηw]
  have hweight' := (div_le_iff₀ hwpos).mp hratio
  have hvc := T.effectiveWeight_nonneg B (p++[b])
  refine ⟨?_,?_,?_⟩
  · have hh := (abs_le.mp hlog).1
    linarith only [hh,hηlog]
  · have hh := (abs_le.mp hlog).2
    linarith only [hh,hηlog,Silver.log_rho_positive]
  · nlinarith only [hweight',hvc]

end
end SilverAudit.Transport
