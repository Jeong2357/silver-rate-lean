-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowTaperArc
import SilverAudit.ArcCostDenominator
import SilverAudit.ArcCostAsymptotic

namespace SilverAudit.Shallow
open Silver Arc ArcCost Glue SignedIntervals
noncomputable section
set_option maxHeartbeats 4200000

/-- A real ordinary arc with the required band-scale denominator. The
following selected checkpoint is arbitrary above one; no upper bound on
that exterior step is needed. -/
theorem shallow_ordinary_arc : ∃ C u0 : ℝ,0<C ∧ 1 ≤ u0 ∧
    ∀ u : ℝ,u0 ≤ u → ∀ (n : ℕ) (steps : Fin n → ℝ) (b A : ℝ),
      0<A → u/8 ≤ Real.log A → A=1+prefixMax (List.ofFn steps) → 1<b →
      ∃ block : ArcBlock,block.b=b ∧ List.ofFn block.data.steps=List.ofFn steps++[b] ∧
        block.D ≤ (1+C/u)*A := by
  obtain ⟨C0,hC0,s0,hs0,hphi⟩ := phi_asymptotic_upper
  let C := 16*C0+2
  let u0 := max 1 (max (16*Real.log 2) (8*Real.log (s0+1)))
  refine ⟨C,u0,by dsimp [C]; positivity,le_max_left _ _,fun u hu n steps b A hA hlog hmass hb => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0<u := by linarith
  have hu2 : 16*Real.log 2 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hus : 8*Real.log (s0+1) ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  let m := prefixMax (List.ofFn steps)
  have hm0 : 0 ≤ m := prefixMax_nonneg _
  have hms : s0 ≤ m := by
    have hh := (Real.log_le_iff_le_exp (by linarith : 0<s0+1)).mp (show Real.log (s0+1) ≤ u/8 by linarith only [hus])
    have hAexp := (Real.le_log_iff_exp_le hA).mp hlog
    change A=1+m at hmass
    linarith only [hh,hAexp,hmass]
  have hm : 0<m := hs0.trans_le hms
  have hA2 : 2 ≤ A := by
    have hlog2 : Real.log 2 ≤ u/8 := by linarith only [hu2,Real.log_pos (by norm_num : (1:ℝ)<2)]
    have he := (Real.le_log_iff_exp_le hA).mp (hlog2.trans hlog)
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have hAm : A ≤ 2*m := by change A=1+m at hmass; linarith only [hmass,hA2]
  have hlogm : u/16 ≤ Real.log m := by
    have hh := Real.log_le_log hA hAm
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hm.ne'] at hh
    linarith only [hh,hlog,hu2]
  have hlogmpos : 0<Real.log m := (by positivity : 0<u/16).trans_le hlogm
  have hfrac : C0/Real.log m ≤ 16*C0/u := by
    have hh := div_le_div_of_nonneg_left hC0.le (by positivity : 0<u/16) hlogm
    have heq : C0/(u/16)=16*C0/u := by ring
    rwa [heq] at hh
  have hphiA : phi m ≤ A*(1+16*C0/u) := by
    have h0 := hphi m hms
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hfrac) hm0
    have hmA : m ≤ A := by change A=1+m at hmass; linarith only [hmass]
    have h2 := mul_le_mul_of_nonneg_right hmA (by positivity : 0 ≤ 1+16*C0/u)
    exact h0.trans (h1.trans h2)
  obtain ⟨k,X0,W0,W,hX0,hW0,hWW,hW,hwitness,hlo,hhi⟩ := denominator_approximation n steps b (A/u) hb (div_pos hA hu0)
  let F := affineCost k m
  have hF : 0<F := (ArcCost.phi_positive m hm0).trans_le hlo
  obtain ⟨witness⟩ := hwitness
  let block := localBlock (2*k.val) n steps b F X0 W0 W (ArcCost.c k) witness hF hb hW0
  have hschedule : List.ofFn block.data.steps=List.ofFn steps++[b] := by
    change List.ofFn witness.data.steps=List.ofFn steps++[b]
    rw [witness.schedule,List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
  refine ⟨block,rfl,hschedule,?_⟩
  change F ≤ (1+C/u)*A
  change F<phi m+A/u at hhi
  have hid : A*(1+16*C0/u)+A/u ≤ (1+C/u)*A := by
    have hAu : 0 ≤ A/u := (div_pos hA hu0).le
    have heq : (1+C/u)*A-(A*(1+16*C0/u)+A/u)=A/u := by dsimp only [C]; ring
    linarith only [hAu,heq]
  exact hhi.le.trans ((add_le_add hphiA le_rfl).trans hid)

end
end SilverAudit.Shallow
