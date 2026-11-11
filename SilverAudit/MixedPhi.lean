-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MixedBlocks
import SilverAudit.ArcCostDenominator

namespace SilverAudit.Glue
open Set Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 800000

theorem approximate_block (gap : List ℝ) (b η : ℝ) (hb : 1 < b) (hη : 0 < η) :
    ∃ B : ArcBlock, B.b=b ∧ List.ofFn B.data.steps=gap++[b] ∧
      ArcCost.phi (SignedIntervals.prefixMax gap) ≤ B.D ∧
      B.D < ArcCost.phi (SignedIntervals.prefixMax gap)+η := by
  let steps : Fin gap.length → ℝ := fun i => gap[i.val]
  have hsteps : List.ofFn steps=gap := List.ofFn_getElem
  obtain ⟨κ,X,W,V,hX,hW,hWV,hV,⟨A⟩,hlo,hhi⟩ := ArcCost.denominator_approximation gap.length steps b η hb hη
  have hδ : 0 < ArcCost.affineCost κ (SignedIntervals.prefixMax (List.ofFn steps)) := by
    have h := ArcCost.affineCost_lower κ (SignedIntervals.prefixMax (List.ofFn steps)) (SignedIntervals.prefixMax_nonneg (List.ofFn steps))
    have hm := SignedIntervals.prefixMax_nonneg (List.ofFn steps)
    linarith
  let B := localBlock (2*κ.val) gap.length steps b _ X W V (ArcCost.c κ) A hδ hb hW
  refine ⟨B,rfl,?_,?_,?_⟩
  · change List.ofFn A.data.steps=gap++[b]
    rw [A.schedule,List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,hsteps]
  · change ArcCost.phi (SignedIntervals.prefixMax gap) ≤ ArcCost.affineCost κ (SignedIntervals.prefixMax (List.ofFn steps))
    simpa only [hsteps] using hlo
  · change ArcCost.affineCost κ (SignedIntervals.prefixMax (List.ofFn steps)) < ArcCost.phi (SignedIntervals.prefixMax gap)+η
    simpa only [hsteps] using hhi

def mixedSchedule (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ) : List ℝ :=
  (List.ofFn (fun i => gaps i++[b i])).flatten++tail

theorem blockPrefix_schedule (k : ℕ) (blocks : Fin k → ArcBlock) (gaps : Fin k → List ℝ)
    (b : Fin k → ℝ) (hs : ∀ i, List.ofFn (blocks i).data.steps=gaps i++[b i]) :
    blockPrefix blocks (Fin.last k)=(List.ofFn (fun i => gaps i++[b i])).flatten := by
  unfold blockPrefix
  rw [Fin.val_last,List.take_of_length_le (by simp)]
  have hf : (fun i => List.ofFn (blocks i).data.steps)=(fun i => gaps i++[b i]) := funext hs
  rw [hf]

/-- Passing to the infimum of actual denominators, after realizing every
approximating lower bound in the paper's exact worst-case problem. -/
theorem mixed_phi_lower (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ)
    (hb : ∀ i, 1 < b i) (N : ℕ) (steps : Fin N → ℝ) :
    ENNReal.ofReal (Huber.slope N steps*
      (∏ i : Fin k, (b i-1)/ArcCost.phi (SignedIntervals.prefixMax (gaps i)))^2) ≤
      Problem.worstCase (mixedSchedule k gaps b (List.ofFn steps)) := by
  let f : ℝ → ℝ := fun η => Huber.slope N steps*
    (∏ i : Fin k, (b i-1)/(ArcCost.phi (SignedIntervals.prefixMax (gaps i))+η))^2
  have hφ (i : Fin k) : 0 < ArcCost.phi (SignedIntervals.prefixMax (gaps i)) := by
    have hm := SignedIntervals.prefixMax_nonneg (gaps i)
    have h := ArcCost.phi_lower _ hm
    linarith
  have hbound (η : ℝ) (hη : 0 < η) : ENNReal.ofReal (f η) ≤
      Problem.worstCase (mixedSchedule k gaps b (List.ofFn steps)) := by
    choose blocks hblocks using fun i : Fin k => approximate_block (gaps i) (b i) η (hb i) hη
    have hactual := mixed_block_lower k blocks N steps
    rw [blockPrefix_schedule k blocks gaps b (fun i => (hblocks i).2.1)] at hactual
    have hprod : (∏ i : Fin k, (b i-1)/(ArcCost.phi (SignedIntervals.prefixMax (gaps i))+η)) ≤
        ∏ i : Fin k, ((blocks i).b-1)/(blocks i).D := by
      apply Finset.prod_le_prod
      · intro i hi
        exact div_nonneg (sub_nonneg.mpr (hb i).le) (by linarith [hφ i])
      · intro i hi
        rw [(hblocks i).1]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hb i).le) (blocks i).denominator_positive
          (hblocks i).2.2.2.le
    have hpnonneg : 0 ≤ ∏ i : Fin k, (b i-1)/(ArcCost.phi (SignedIntervals.prefixMax (gaps i))+η) :=
      Finset.prod_nonneg (fun i _ => div_nonneg (sub_nonneg.mpr (hb i).le) (by linarith [hφ i]))
    have hscalar : f η ≤ Huber.slope N steps*(∏ i : Fin k, ((blocks i).b-1)/(blocks i).D)^2 := by
      have hsquares : (∏ i : Fin k, (b i-1)/(ArcCost.phi (SignedIntervals.prefixMax (gaps i))+η))^2 ≤
          (∏ i : Fin k, ((blocks i).b-1)/(blocks i).D)^2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsquares (Huber.slope_positive N steps).le
    exact (ENNReal.ofReal_le_ofReal hscalar).trans hactual
  have hcont : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := intros; simpa using (hφ _).ne')
  have hlim : Tendsto (fun η => ENNReal.ofReal (f η)) (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (f 0))) :=
    (ENNReal.continuous_ofReal.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ∈ Ioi 0 := self_mem_nhdsWithin
  have hle := le_of_tendsto hlim (hmem.mono (fun η hη => hbound η hη))
  simpa only [f,add_zero] using hle

end
end SilverAudit.Glue
