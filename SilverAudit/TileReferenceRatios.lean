-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodPathScaleRatios
import SilverAudit.ActualTileParameters

namespace SilverAudit.Tiles
open Silver Bands HighVariation
noncomputable section
set_option maxHeartbeats 5000000

def referenceMass : Fin 15 → ℝ :=
  ![rho^2,rho,rho,1,1,1,1,rho⁻¹,rho⁻¹,rho⁻¹,rho⁻¹,rho⁻¹,rho⁻¹,rho⁻¹,rho⁻¹]
def referencePivot : Fin 7 → ℝ := ![1,rho⁻¹,rho⁻¹,rho⁻¹^2,rho⁻¹^2,rho⁻¹^2,rho⁻¹^2]
def childIndex (i : Fin 7) (b : Bool) : Fin 15 := if b then childR i else childL i

theorem treeWords_child (i : Fin 7) (b : Bool) :
    treeWords (childIndex i b)=treeWords (parentNode i)++[b] := by
  cases b
  · exact treeWords_left i
  · exact treeWords_right i

theorem referencePivot_formula (i : Fin 7) :
    referencePivot i=(rho⁻¹)^(treeWords (parentNode i)).length := by
  fin_cases i <;> norm_num [referencePivot,treeWords,parentNode]

theorem referenceMass_child (i : Fin 7) (b : Bool) :
    referenceMass (childIndex i b)=rho*(rho⁻¹)^(treeWords (parentNode i)).length := by
  fin_cases i <;> cases b <;>
    norm_num [referenceMass,childIndex,childL,childR,parentNode,treeWords] <;>
    field_simp [rho_positive.ne']

theorem childIndex_covers : ∀ i : Fin 15,i=0 ∨ ∃ j : Fin 7,∃ b : Bool,i=childIndex j b := by decide +kernel

/-- All actual depth-three interval masses and selected virtual pivots,
normalized by the root pivot scale, approach their explicit silver data. -/
theorem actual_reference_ratios : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      (∀ i,|clockMass T v i/(T.vertexValue v-B)-referenceMass i| ≤ C*η) ∧
      (∀ i,|clockPivot T v i/(T.vertexValue v-B)-referencePivot i| ≤ C*η) := by
  obtain ⟨A,δ,hA,hδ,hδhalf,hscale⟩ := good_path_scale_ratios 2
  let q := rho⁻¹
  let U := 2*rho+1
  let M := U*(1+A)+rho*A
  let K := 2*(1+A)+A
  let C := M+K+goodMassConstant+1
  have hq : 0<q := inv_pos.mpr rho_positive
  have hq1 : q ≤ 1 := (inv_le_one₀ rho_positive).mpr (by linarith [rho_bounds.1])
  have hU : 0<U := by dsimp only [U]; linarith [rho_positive]
  have hM : 0<M := add_pos (mul_pos hU (by linarith)) (mul_pos rho_positive hA)
  have hK : 0<K := by dsimp only [K]; linarith
  have hC : 0<C := by dsimp only [C]; linarith [goodMassConstant_positive]
  have hMC : M ≤ C := by dsimp only [C]; linarith [goodMassConstant_positive]
  have hKC : K ≤ C := by dsimp only [C]; linarith [goodMassConstant_positive]
  have hGC : goodMassConstant+1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C,δ,hC,hδ,hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hηhalf := hηδ.trans hδhalf
  have hη1 : η ≤ 1 := by linarith
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  have ht : 0<T.vertexValue v-B := sub_pos.mpr hroot.1
  have hscales := hscale T v B Λ η hB hΛ hη hηδ hgood
  have hchild (i : Fin 7) (b : Bool) :
      |clockMass T v (childIndex i b)/(T.vertexValue v-B)-referenceMass (childIndex i b)| ≤ M*η := by
    let a := treeWords (parentNode i)
    let t := T.vertexValue (v++a)-B
    have ha : a.length ≤ 2 := treeWords_parent_length i
    have hg := hgood a ha
    have hta : 0<t := sub_pos.mpr hg.1
    have hr := good_virtual_mass_ratios T (v++a) B Λ η hB hΛ hη hηhalf hg
      (terminalPadding_descendant v a Λ hv)
    have hx : |T.intervalMass ((v++a)++[b])/t-rho| ≤ U*η := by
      dsimp only [U]
      linarith only [hr.1 b,hpad a ha]
    have hy := hscales a ha
    have hh := Shallow.positive_product_perturbation _ (t/(T.vertexValue v-B)) rho (q^a.length) U A η
      (div_nonneg hta.le ht.le) rho_positive.le (pow_nonneg hq.le _) hU.le hA.le hη hη1 hx hy
    have heq : (T.intervalMass ((v++a)++[b])/t)*(t/(T.vertexValue v-B))=
        clockMass T v (childIndex i b)/(T.vertexValue v-B) := by
      unfold clockMass
      rw [treeWords_child]
      simp only [a,List.append_assoc]
      field_simp [hta.ne']
    rw [heq,← referenceMass_child] at hh
    have hcoeff : U*(q^a.length+A)+rho*A ≤ M := by
      dsimp only [M]
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1 : q^a.length ≤ 1) hU.le]
    exact hh.trans (mul_le_mul_of_nonneg_right hcoeff hη)
  constructor
  · intro i
    rcases childIndex_covers i with rfl | ⟨j,b,rfl⟩
    · have hr := good_virtual_mass_ratios T v B Λ η hB hΛ hη hηhalf hroot
        (by simpa only [List.append_nil] using terminalPadding_descendant v [] Λ hv)
      have hp : B/(T.vertexValue v-B) ≤ η := by simpa using hpad [] (by simp)
      have hh : |clockMass T v 0/(T.vertexValue v-B)-referenceMass 0| ≤ (goodMassConstant+1)*η := by
        change |T.intervalMass (v++[])/(T.vertexValue v-B)-rho^2| ≤ _
        rw [List.append_nil]
        linarith only [hr.2.1,hp]
      exact hh.trans (mul_le_mul_of_nonneg_right hGC hη)
    · exact (hchild j b).trans (mul_le_mul_of_nonneg_right hMC hη)
  · intro i
    let a := treeWords (parentNode i)
    let t := T.vertexValue (v++a)-B
    have ha : a.length ≤ 2 := treeWords_parent_length i
    have hg := hgood a ha
    have hta : 0<t := sub_pos.mpr hg.1
    have hr := good_virtual_mass_ratios T (v++a) B Λ η hB hΛ hη hηhalf hg
      (terminalPadding_descendant v a Λ hv)
    have hx : |T.virtualPivot (v++a)/t-1| ≤ 2*η := by linarith only [hr.2.2,hpad a ha]
    have hy := hscales a ha
    have hh := Shallow.positive_product_perturbation _ (t/(T.vertexValue v-B)) 1 (q^a.length) 2 A η
      (div_nonneg hta.le ht.le) (by norm_num) (pow_nonneg hq.le _) (by norm_num) hA.le hη hη1 hx hy
    have heq : (T.virtualPivot (v++a)/t)*(t/(T.vertexValue v-B))=clockPivot T v i/(T.vertexValue v-B) := by
      change (T.virtualPivot (v++a)/t)*(t/(T.vertexValue v-B))=T.virtualPivot (v++a)/(T.vertexValue v-B)
      field_simp [hta.ne']
    rw [heq,one_mul] at hh
    have hcoeff : 2*(q^a.length+A)+1*A ≤ K := by
      dsimp only [K]
      nlinarith only [(pow_le_one₀ hq.le hq1 : q^a.length ≤ 1)]
    simpa only [referencePivot_formula] using
      hh.trans ((mul_le_mul_of_nonneg_right hcoeff hη).trans (mul_le_mul_of_nonneg_right hKC hη))

end
end SilverAudit.Tiles
