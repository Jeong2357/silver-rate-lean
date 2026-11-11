-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HuberSuffix

namespace SilverAudit.Glue
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

theorem amplitudes_range (k : ℕ) (blocks : Fin k → ArcBlock) (q : Fin (k+1)) :
    amplitudes k blocks q=∏ j ∈ Finset.range q.val,
      if hj : j < k then ((blocks ⟨j,hj⟩).b-1)/(blocks ⟨j,hj⟩).D else 1 := by
  induction q using Fin.induction with
  | zero => simp [amplitudes_zero]
  | succ i ih =>
    rw [amplitudes_succ,ih,Fin.val_succ,Finset.prod_range_succ,dif_pos i.isLt,Fin.val_castSucc]
    ring

theorem amplitudes_product (k : ℕ) (blocks : Fin k → ArcBlock) :
    amplitudes k blocks (Fin.last k)=∏ i : Fin k, ((blocks i).b-1)/(blocks i).D := by
  rw [amplitudes_range,Fin.val_last,Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  rw [dif_pos i.isLt]

/-- The first inequality of the mixed lower bound, with actual local arc
denominators, realized in the exact Euclidean worst-case definition. -/
theorem mixed_block_lower (k : ℕ) (blocks : Fin k → ArcBlock) (N : ℕ) (steps : Fin N → ℝ) :
    ENNReal.ofReal (Huber.slope N steps*(∏ i : Fin k, ((blocks i).b-1)/(blocks i).D)^2) ≤
      Problem.worstCase (blockPrefix blocks (Fin.last k)++List.ofFn steps) := by
  let F := EuclideanSpace ℝ (Fin 0)
  let D := Huber.suffixData (F := F) N steps
  cases k with
  | zero =>
    have hnorm : ‖D.x 0‖^2=1 := by
      rw [Huber.suffix_source,← real_inner_self_eq_norm_sq,Huber.axis_inner]
    have hne : D.x 0 ≠ 0 := by intro he; rw [he,norm_zero,zero_pow (by decide)] at hnorm; norm_num at hnorm
    have hr := Problem.realized_le_worstCase (List.ofFn D.steps) _ (Problem.data_realized D hne)
    have hbound := Huber.suffix_final_lower (F := F) N steps
    change ENNReal.ofReal (2*(D.d (Fin.last N)+‖D.g (Fin.last N)‖^2/2)/‖D.x 0‖^2) ≤ _ at hr
    rw [hnorm,div_one] at hr
    have hsteps : D.steps=steps := rfl
    rw [hsteps] at hr
    simpa [blockPrefix] using (ENNReal.ofReal_le_ofReal hbound).trans hr
  | succ k =>
    obtain ⟨S,hlocal,hsuffix,hsmooth⟩ := glue_exists (F := F) (by omega : 1 ≤ k+1) blocks N D
      (fun t => (Huber.suffix_positive N steps t).1) (fun t => (Huber.suffix_positive N steps t).2)
      (Huber.suffix_source N steps)
    have hval := (hsuffix (Fin.last N)).2
    try dsimp only at hval
    have htake : (List.ofFn D.steps).take N=List.ofFn steps := by
      change (List.ofFn steps).take N=List.ofFn steps
      rw [List.take_of_length_le (by simp)]
    simp only [Fin.val_last,htake] at hval
    have hnorm : ‖chainBasis (F := F) (k+1) 0‖^2=1 := chainBasis_zero_norm_sq
    have hne : chainBasis (F := F) (k+1) 0 ≠ 0 := by
      intro he
      rw [he,norm_zero,zero_pow (by decide)] at hnorm
      norm_num at hnorm
    have hr := Problem.envelope_list_lower_bound S
      (blockPrefix blocks (Fin.last (k+1))++List.ofFn steps) (chainBasis (k+1) 0) hne
    rw [hnorm,div_one] at hr
    have hbase := Huber.suffix_final_lower (F := F) N steps
    have htotal : Huber.slope N steps*(amplitudes (k+1) blocks (Fin.last (k+1)))^2 ≤
        2*Moreau.envelope S (SignedPhase.run (blockPrefix blocks (Fin.last (k+1))++List.ofFn steps)
          (Moreau.gradient S) (chainBasis (k+1) 0)) := by
      have hscaled := mul_le_mul_of_nonneg_left hbase (sq_nonneg (amplitudes (k+1) blocks (Fin.last (k+1))))
      change Huber.slope N steps ≤ 2*(D.d (Fin.last N)+‖D.g (Fin.last N)‖^2/2) at hbase
      nlinarith [hscaled]
    rw [amplitudes_product] at htotal
    exact (ENNReal.ofReal_le_ofReal htotal).trans hr

end
end SilverAudit.Glue
