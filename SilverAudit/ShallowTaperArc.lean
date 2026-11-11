-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowActualNorm
import SilverAudit.TaperLemma

namespace SilverAudit.Shallow
open Silver Arc Glue SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4600000

/-- A real first tapered arc with a common frozen-gradient coefficient 2.
Its denominator and offset satisfy exactly the small-error hypotheses
needed by the actual shallow source-norm choice. -/
theorem shallow_taper_arc : ∃ C u0 : ℝ,0<C ∧ 1 ≤ u0 ∧
    ∀ u : ℝ,u0 ≤ u → ∀ (n : ℕ) (steps : Fin n → ℝ) (b A : ℝ),
      0<A → u/8 ≤ Real.log A → A=1+prefixMax (List.ofFn steps) →
      1<b → A/8 ≤ b → b ≤ 2*A →
      ∃ block : ArcBlock,block.b=b ∧ List.ofFn block.data.steps=List.ofFn steps++[b] ∧
        block.D ≤ (1+C/u)*A ∧ ∃ ell Z : ℝ,FirstBounds block ell block.D 2 Z ∧
          Z ≤ 1 ∧ Z*(block.D/A) ≤ C/u := by
  obtain ⟨K,hK,C0,hC0,c,hc,hcore⟩ := taper_lemma 3 (1/8) 1 (1/8) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨uT,huT⟩ := eventually_atTop.mp hcore
  let C := C0+2
  let u0 := max uT (max 1 C0)
  refine ⟨C,u0,by dsimp [C]; linarith,le_trans (le_max_left _ _) (le_max_right _ _),
    fun u hu n steps b A hA hlog hmass hb hblo hbhi => ?_⟩
  have huT' : uT ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ u := (le_max_left 1 C0).trans ((le_max_right _ _).trans hu)
  have huC : C0 ≤ u := (le_max_right 1 C0).trans ((le_max_right _ _).trans hu)
  have hu0 : 0<u := by linarith
  have hε : 0<u^(-3:ℝ) := Real.rpow_pos_of_pos hu0 _
  obtain ⟨hrad,hcap,X0,W0,hX0,hW0,hWW,hgeneral,hF,hFbound,hallow,hZ,hwitness⟩ :=
    huT u huT' A hA (by nlinarith only [hlog]) n steps b hb (by rw [← hmass]; norm_num) (by linarith only [hblo]) hbhi
  let ε := u^(-3:ℝ)
  let F := X0+(b-1)*ε
  let Z := (b-1)*ε/F
  let R := taperRadius (K/u) ε 0
  let W := taperHeight (K/u) ε
  have hFpos : 0<F := hF
  obtain ⟨witness⟩ := hwitness
  let block := localBlock ε n steps b F X0 W0 W R witness hFpos hb hW0
  have hR : 0 ≤ R := (taperRadius_positive _ _ _).le
  have hR2 : R ≤ 2 := by
    have hh : C0/u ≤ 1 := (div_le_one hu0).mpr huC
    linarith only [hrad,hh]
  have hbounds := localBlock_firstBounds ε hε n steps b F X0 W0 W R witness hFpos hb hW0 hWW hR hallow rfl
  have hbounds2 : FirstBounds block (-(W-W0)/F) F 2 Z := by
    refine ⟨hbounds.floor_nonpositive,hbounds.denominator_positive,by norm_num,hbounds.offset_nonnegative,
      hbounds.checkpoint_zero,hbounds.query_floor,hbounds.zero_first,hbounds.height,fun t => ?_⟩
    refine ⟨(hbounds.gradient t).1,?_⟩
    exact (hbounds.gradient t).2.trans (div_le_div_of_nonneg_right hR2 hFpos.le)
  have hblocksteps : List.ofFn block.data.steps=List.ofFn steps++[b] := by
    change List.ofFn witness.data.steps=List.ofFn steps++[b]
    rw [witness.schedule,List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
  have hFC : block.D ≤ (1+C/u)*A := by
    change F ≤ (1+C/u)*A
    have hh := div_le_div_of_nonneg_right (show C0 ≤ C by dsimp [C]; linarith) hu0.le
    have hm := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hh) hA.le
    have hFboundA : F ≤ (1+C0/u)*A := by simpa only [← hmass] using hFbound
    exact hFboundA.trans hm
  have hεu : ε ≤ 1/u := by
    have hh := Real.rpow_le_rpow_of_exponent_le hu1 (show (-3:ℝ) ≤ -1 by norm_num)
    simpa only [Real.rpow_neg_one,one_div] using hh
  have hZidentity : Z*(F/A)=((b-1)/A)*ε := by dsimp only [Z]; field_simp <;> ring
  have hbA : (b-1)/A ≤ 2 := (div_le_iff₀ hA).mpr (by linarith only [hbhi])
  have hZu : Z*(F/A) ≤ C/u := by
    rw [hZidentity]
    have hh := mul_le_mul_of_nonneg_right hbA hε.le
    change ((b-1)/A)*ε ≤ 2*ε at hh
    have hpow := mul_le_mul_of_nonneg_left hεu (by norm_num : (0:ℝ) ≤ 2)
    have hdiv : (2:ℝ)*(1/u)=2/u := by ring
    rw [hdiv] at hpow
    have hc := div_le_div_of_nonneg_right (show (2:ℝ) ≤ C by dsimp [C]; linarith) hu0.le
    nlinarith only [hh,hpow,hc]
  exact ⟨block,rfl,hblocksteps,hFC,-(W-W0)/F,Z,hbounds2,hZ.2,hZu⟩

end
end SilverAudit.Shallow
