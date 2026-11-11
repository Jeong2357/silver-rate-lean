-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileDebtCorrection

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 5600000

theorem sum_level_children {α : Type*} [AddCommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∑ a ∈ levelWords d,(f (a++[false])+f (a++[true])))=∑ b ∈ levelWords (d+1),f b := by
  classical
  rw [sum_levelWords_add,← levelWords_one]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_image (fun b hb c hc heq => by simpa using heq),Fintype.sum_bool]
  exact add_comm _ _

theorem actualPairFactor_positive (T : ScheduleTree) (v a : List Bool) (Λ Ke : ℝ)
    (hv : v.all id=false) (hk : 0<T.virtualPivot (v++a))
    (he : 0<relativePivot T v Ke (followingTarget a)) : 0<actualPairFactor T v Λ Ke a := by
  rw [actualPairFactor_rational T v a Λ Ke hv hk]
  exact div_pos (mul_pos hk (sq_pos_of_pos he))
    (mul_pos (mul_pos (Shallow.intervalMass_positive T _) (Shallow.intervalMass_positive T _)) (Shallow.intervalMass_positive T _))

theorem level_pair_positive (T : ScheduleTree) (v : List Bool) (d : ℕ) (B Λ η Ke : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false) (hKe : 0<Ke)
    (hgood : ∀ a : List Bool,a.length ≤ d+1 → T.IsGood (v++a) B Λ η)
    (a : List Bool) (ha : a ∈ levelWords (d+1)) : 0<actualPairFactor T v Λ Ke a := by
  have hK := tilePivot_positive T v (d+1) B Λ η hB hΛ hη hgood
  have he : 0<targetPivot (tilePivot T v (d+1)) Ke (followingTarget a) := by
    cases followingTarget a with
    | none => exact hKe
    | some p => exact hK p
  rw [tile_targetPivot_eq T v a d Ke ha] at he
  have hk := (T.record_virtual_split (v++a) B Λ η hB hΛ hη
    (hgood a (by have hh := (mem_levelWords a (d+1)).mp ha; omega))).1
  exact actualPairFactor_positive T v a Λ Ke hv hk he

theorem completeGroup_pair_log_sum (T : ScheduleTree) (v : List Bool) (d : ℕ) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false)
    (hKe : 0<h-1-drawdown (T.descend v).schedule)
    (hgood : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η) :
    let Ke := h-1-drawdown (T.descend v).schedule
    (∑ a ∈ levelWords d,
      let g : TileGroup := ⟨v++a,exteriorStep T v h (followingTarget a)⟩
      Real.log (actualPairFactor T g.root Λ (groupKe T g) [false]*actualPairFactor T g.root Λ (groupKe T g) [true]))=
      2*Real.log (Ke/T.intervalMass v)+2*(∑ a ∈ prefixWords d,T.effectiveGain (v++a) Λ)+
        ∑ a ∈ levelWords (d+1),T.effectiveGain (v++a) Λ := by
  classical
  dsimp only
  let Ke := h-1-drawdown (T.descend v).schedule
  have hg : ∀ a : List Bool,a.length ≤ d+1 → T.IsGood (v++a) B Λ η := fun a ha => hgood a (by omega)
  have hg0 : ∀ a : List Bool,a.length < d → T.IsGood (v++a) B Λ η := fun a ha => hgood a (by omega)
  have hpos := level_pair_positive T v d B Λ η Ke hB hΛ hη hv hKe hg
  have hraw := actual_complete_pair_product T v d B Λ η Ke hB hΛ hη hv hg
  have hlog := congrArg Real.log hraw
  rw [Real.log_prod (fun a ha => (hpos a ha).ne'),
    Real.log_mul (sq_pos_of_pos (div_pos hKe (Shallow.intervalMass_positive T v))).ne' (Real.exp_pos _).ne',
    Real.log_pow,Real.log_exp] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  calc
    _ = ∑ a ∈ levelWords d,Real.log (actualPairFactor T v Λ Ke (a++[false])*actualPairFactor T v Λ Ke (a++[true])) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [completeGroup_pair_factors T v a d h B Λ η hB hΛ hη ((mem_levelWords a d).mp ha) hg0]
    _ = ∑ a ∈ levelWords d,(Real.log (actualPairFactor T v Λ Ke (a++[false]))+Real.log (actualPairFactor T v Λ Ke (a++[true]))) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hlen := (mem_levelWords a d).mp ha
      rw [Real.log_mul (hpos _ ((mem_levelWords _ _).mpr (by simp only [List.length_append,List.length_singleton,hlen]))).ne'
        (hpos _ ((mem_levelWords _ _).mpr (by simp only [List.length_append,List.length_singleton,hlen]))).ne']
    _ = ∑ a ∈ levelWords (d+1),Real.log (actualPairFactor T v Λ Ke a) :=
      sum_level_children d (fun a => Real.log (actualPairFactor T v Λ Ke a))
    _ = _ := by rw [hlog]; ring

/-- The cost of the entire actual chronological chain is exactly the
source's full alpha_j score plus its single exterior/root norm factor. -/
theorem complete_chain_cost (T : ScheduleTree) (v : List Bool) (d : ℕ) (h B Λ η cstar : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false)
    (hKe : 0<h-1-drawdown (T.descend v).schedule)
    (hgood : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η) :
    chainCost T Λ cstar (completeGroups T v d h)=
      2*Real.log ((h-1-drawdown (T.descend v).schedule)/T.intervalMass v)+completeScore T v d Λ cstar := by
  classical
  rw [chainCost_eq_sum,completeGroups_sum]
  unfold groupCost
  rw [Finset.sum_add_distrib,completeGroup_pair_log_sum T v d h B Λ η hB hΛ hη hv hKe hgood,
    completeScore_decomposition]
  ring

end
end SilverAudit.Tiles
