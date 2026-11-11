-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighResiduals

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def Regular (θ : Param) : Prop := θ 0 ≠ 0 ∧ θ 5 ≠ 0 ∧ H1 θ ≠ 0 ∧ H2 θ ≠ 0

theorem reference_regular : Regular HighParameters.reference := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : ℝ) ≠ 0; norm_num
  · change (1 : ℝ) ≠ 0; norm_num
  · rw [H1_reference, Q2.real_s]
    positivity
  · rw [H2_reference, Q2.real_s]
    positivity

theorem eventually_regular : ∀ᶠ θ in nhds HighParameters.reference, Regular θ := by
  have h0 : Continuous (fun θ : Param => θ 0) := continuous_apply 0
  have h5 : Continuous (fun θ : Param => θ 5) := continuous_apply 5
  have h1 : Continuous H1 := by unfold H1; fun_prop
  have h2 : Continuous H2 := by unfold H2; fun_prop
  exact (h0.continuousAt.eventually_ne reference_regular.1).and
    ((h5.continuousAt.eventually_ne reference_regular.2.1).and
    ((h1.continuousAt.eventually_ne reference_regular.2.2.1).and
      (h2.continuousAt.eventually_ne reference_regular.2.2.2)))

@[fun_prop] theorem continuousAt_inner {T : Type*} [TopologicalSpace T] {t : T}
    {ξ : T → Coordinates} {u v : T → Vector}
    (hξ : ContinuousAt ξ t) (hu : ∀ j, ContinuousAt (fun z => u z j) t)
    (hv : ∀ j, ContinuousAt (fun z => v z j) t) :
    ContinuousAt (fun z => inner (ξ z) (u z) (v z)) t := by
  have hg := continuous_gramOf.continuousAt.comp hξ
  unfold inner
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  change ContinuousAt (fun z => u z i * gramOf (ξ z) i j * v z j) t
  have he := (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hg)
  exact ((hu i).mul he).mul (hv j)

@[fun_prop] theorem continuous_offset (i : Fin 8) : Continuous (fun ξ => offset ξ i) := by
  unfold offset
  split_ifs <;> fun_prop

@[fun_prop] theorem continuousAt_gradient_joint (p : Param × Coordinates)
    (h5 : p.1 5 ≠ 0) (i j : Fin 8) :
    ContinuousAt (fun z : Param × Coordinates => gradient z.1 i j) p :=
  (analytic_gradient p.1 h5 i j).continuousAt.comp continuousAt_fst

@[fun_prop] theorem continuousAt_position_joint (p : Param × Coordinates)
    (h0 : p.1 0 ≠ 0) (h5 : p.1 5 ≠ 0) (i j : Fin 8) :
    ContinuousAt (fun z : Param × Coordinates => position z.1 i j) p :=
  (analytic_position p.1 h0 h5 i j).continuousAt.comp continuousAt_fst

@[fun_prop] theorem continuousAt_endpoint_joint (p : Param × Coordinates)
    (h0 : p.1 0 ≠ 0) (h5 : p.1 5 ≠ 0) (i : Fin 8) (e : Fin 2) (j : Fin 8) :
    ContinuousAt (fun z : Param × Coordinates => endpoint z.1 i e j) p :=
  (analytic_endpoint p.1 h0 h5 i e j).continuousAt.comp continuousAt_fst

theorem continuousAt_slope (p : Param × Coordinates) (hp : Regular p.1)
    (i : Fin 7) (j : Fin 4) : ContinuousAt (fun z => slope z.1 z.2 i j) p := by
  obtain ⟨h0,h5,h1,h2⟩ := hp
  have hc1 : ContinuousAt (fun z : Param × Coordinates => H1 z.1) p := by unfold H1; fun_prop
  have hc2 : ContinuousAt (fun z : Param × Coordinates => H2 z.1) p := by unfold H2; fun_prop
  have hn1 : 10 * H1 p.1 ≠ 0 := mul_ne_zero (by norm_num) h1
  have hn2 : 7 * H2 p.1 ≠ 0 := mul_ne_zero (by norm_num) h2
  fin_cases j <;> dsimp only [slope, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  all_goals fun_prop (disch := assumption)

theorem continuousAt_endpointResidual (p : Param × Coordinates) (hp : Regular p.1)
    (i : Fin 8) (e : Fin 2) (j : Fin 12) :
    ContinuousAt (fun z => endpointResidual z.1 z.2 i e j) p := by
  obtain ⟨h0,h5,h1,h2⟩ := hp
  have hc1 : ContinuousAt (fun z : Param × Coordinates => H1 z.1) p := by unfold H1; fun_prop
  have hn : 7 * H1 p.1 ≠ 0 := mul_ne_zero (by norm_num) h1
  fin_cases j <;> dsimp only [endpointResidual, plane, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  all_goals fun_prop (disch := assumption)

theorem continuousAt_suffixResidual (p : Param × Coordinates) (hp : Regular p.1)
    (i : Fin 8) (e : Fin 2) : ContinuousAt (fun z => suffixResidual z.1 z.2 i e) p := by
  obtain ⟨h0,h5,h1,h2⟩ := hp
  have hc2 : ContinuousAt (fun z : Param × Coordinates => H2 z.1) p := by unfold H2; fun_prop
  have hq : rq ≠ 0 := by
    rw [rq, HighVariation.real_q]
    exact ne_of_gt ClockSplit.q_positive
  have hn : 12*rq*rq*H2 p.1 ≠ 0 := by positivity
  unfold suffixResidual plane
  fun_prop (disch := assumption)

theorem continuousAt_residual (p : Param × Coordinates) (hp : Regular p.1) (i : ResidualIndex) :
    ContinuousAt (fun z => residual z.1 z.2 i) p := by
  rcases i with ⟨i,j⟩ | t | t
  · exact continuousAt_slope p hp i j
  · exact continuousAt_endpointResidual p hp t.val.1 t.val.2.1 t.val.2.2
  · exact continuousAt_suffixResidual p hp t.val.1 t.val.2

theorem eventually_StrictGood (p : Param × Coordinates) (hp : Regular p.1)
    (hs : StrictGood p.1 p.2) : ∀ᶠ z in nhds p, StrictGood z.1 z.2 := by
  apply Filter.eventually_all.mpr
  intro i
  exact (continuousAt_residual p hp i).tendsto.eventually (isOpen_Ioi.mem_nhds (hs i))

end
end SilverAudit.HighNeighborhood
