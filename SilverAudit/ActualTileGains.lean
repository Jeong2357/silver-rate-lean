-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TilePairProduct

namespace SilverAudit.Tiles
open Silver Bands Shallow
noncomputable section
set_option maxHeartbeats 5000000

theorem followingTarget_append (v a : List Bool) :
    followingTarget (v++a)=(followingTarget a).elim (followingTarget v) (fun p => some (v++p)) := by
  by_cases ha : a.all id=true
  · have har := (all_right_iff_replicate a).mp ha
    rw [(followingTarget_none a).mpr ha]
    change followingTarget (v++a)=followingTarget v
    rw [har,followingTarget_right_suffix]
  · obtain ⟨j,hj⟩ := exteriorAddress_spec a ha
    generalize hp : exteriorAddress a ha=p at hj
    have heq : a=exteriorLine p (j+1) := hj
    have hext : v++a=exteriorLine (v++p) (j+1) := by rw [heq]; simp only [exteriorLine,List.append_assoc]
    rw [hext,heq,followingTarget_exteriorLine,followingTarget_exteriorLine]
    rfl

theorem terminalPadding_descendant (v a : List Bool) (Λ : ℝ) (hv : v.all id=false) :
    terminalPathPadding (v++a) Λ=0 := by simp [terminalPathPadding,List.all_append,hv]

def tileMass (T : ScheduleTree) (v : List Bool) (a : List Bool) : ℝ := T.intervalMass (v++a)

/-- Extend the finite selected pivot family by the harmless positive
value one elsewhere; all used values are proved to be the actual pivots. -/
def tilePivot (T : ScheduleTree) (v : List Bool) (d : ℕ) (a : List Bool) : ℝ :=
  if a ∈ prefixWords d then T.virtualPivot (v++a) else 1

theorem tilePivot_positive (T : ScheduleTree) (v : List Bool) (d : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ d → T.IsGood (v++a) B Λ η) :
    ∀ a,0<tilePivot T v d a := by
  classical
  intro a
  unfold tilePivot
  split_ifs with ha
  · exact (T.record_virtual_split (v++a) B Λ η hB hΛ hη (hgood a ((mem_prefixWords a d).mp ha))).1
  · norm_num

theorem actual_tile_gain_eq (T : ScheduleTree) (v a : List Bool) (d : ℕ) (Λ : ℝ)
    (hv : v.all id=false) (ha : a ∈ prefixWords d) :
    T.effectiveGain (v++a) Λ=Real.log (gainFactor (tileMass T v) (tilePivot T v d) a) := by
  rw [T.effectiveGain_eq_virtual (v++a) Λ (terminalPadding_descendant v a Λ hv)]
  unfold Silver.gain gainFactor tileMass tilePivot
  rw [if_pos ha]
  simp only [List.append_assoc]

def relativePivot (T : ScheduleTree) (v : List Bool) (Ke : ℝ) : Option (List Bool) → ℝ
  | none => Ke
  | some a => T.virtualPivot (v++a)

def actualPairFactor (T : ScheduleTree) (v : List Bool) (Λ Ke : ℝ) (a : List Bool) : ℝ :=
  (T.virtualPivot (v++a)*relativePivot T v Ke (followingTarget a)/
    (T.intervalMass ((v++a)++[false])*T.intervalMass ((v++a)++[true])))^2*
      Real.exp (-T.effectiveGain (v++a) Λ)

theorem tile_targetPivot_eq (T : ScheduleTree) (v a : List Bool) (d : ℕ) (Ke : ℝ)
    (ha : a ∈ levelWords (d+1)) :
    targetPivot (tilePivot T v (d+1)) Ke (followingTarget a)=relativePivot T v Ke (followingTarget a) := by
  classical
  have ht : followingTarget a ∈ targetWords d := by
    rw [← followingTarget_image]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  cases heq : followingTarget a with
  | none => rfl
  | some p =>
    rw [heq] at ht
    have hp : p ∈ prefixWords d := by
      rcases Finset.mem_insert.mp ht with hn | ht
      · cases hn
      · obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp ht
        have he := Option.some.inj hqp
        rwa [he] at hq
    have hp' : p ∈ prefixWords (d+1) := (mem_prefixWords _ _).mpr (by
      have hh := (mem_prefixWords p d).mp hp
      omega)
    simp only [targetPivot,relativePivot,tilePivot,if_pos hp']

theorem actual_pairFactor_eq (T : ScheduleTree) (v a : List Bool) (d : ℕ) (Λ Ke : ℝ)
    (hv : v.all id=false) (ha : a ∈ levelWords (d+1)) :
    actualPairFactor T v Λ Ke a=pairFactor (tileMass T v) (tilePivot T v (d+1)) Ke a := by
  classical
  have ha' : a ∈ prefixWords (d+1) := (mem_prefixWords a (d+1)).mpr ((mem_levelWords a (d+1)).mp ha).le
  unfold actualPairFactor pairFactor
  rw [← actual_tile_gain_eq T v a (d+1) Λ hv ha',tile_targetPivot_eq T v a d Ke ha]
  simp only [tilePivot,if_pos ha',tileMass,List.append_assoc]

/-- The complete-tile pair product is now stated with the actual signed
Cartesian interval masses, virtual pivots, and effective gains. -/
theorem actual_complete_pair_product (T : ScheduleTree) (v : List Bool) (d : ℕ) (B Λ η Ke : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false)
    (hgood : ∀ a : List Bool,a.length ≤ d+1 → T.IsGood (v++a) B Λ η) :
    (∏ a ∈ levelWords (d+1),actualPairFactor T v Λ Ke a)=
      (Ke/T.intervalMass v)^2*Real.exp (2*(∑ a ∈ prefixWords d,T.effectiveGain (v++a) Λ)+
        ∑ a ∈ levelWords (d+1),T.effectiveGain (v++a) Λ) := by
  classical
  have hM : ∀ a,0<tileMass T v a := fun a => intervalMass_positive T (v++a)
  have hK := tilePivot_positive T v (d+1) B Λ η hB hΛ hη hgood
  have hproduct := complete_pair_product (tileMass T v) (tilePivot T v (d+1)) Ke d hM hK
  have hpre : (∑ a ∈ prefixWords d,Real.log (gainFactor (tileMass T v) (tilePivot T v (d+1)) a))=
      ∑ a ∈ prefixWords d,T.effectiveGain (v++a) Λ := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ∈ prefixWords (d+1) := (mem_prefixWords _ _).mpr (by have hh := (mem_prefixWords a d).mp ha; omega)
    exact (actual_tile_gain_eq T v a (d+1) Λ hv ha').symm
  have hlast : (∑ a ∈ levelWords (d+1),Real.log (gainFactor (tileMass T v) (tilePivot T v (d+1)) a))=
      ∑ a ∈ levelWords (d+1),T.effectiveGain (v++a) Λ := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ∈ prefixWords (d+1) := (mem_prefixWords _ _).mpr ((mem_levelWords a _).mp ha).le
    exact (actual_tile_gain_eq T v a (d+1) Λ hv ha').symm
  rw [hpre,hlast] at hproduct
  have hpair : (∏ a ∈ levelWords (d+1),actualPairFactor T v Λ Ke a)=
      ∏ a ∈ levelWords (d+1),pairFactor (tileMass T v) (tilePivot T v (d+1)) Ke a := by
    apply Finset.prod_congr rfl
    intro a ha
    exact actual_pairFactor_eq T v a d Λ Ke hv ha
  rw [hpair,hproduct]
  simp only [tileMass,List.append_nil]

end
end SilverAudit.Tiles
