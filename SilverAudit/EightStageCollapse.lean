-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GainfreeCollapse

namespace SilverAudit.EightStage
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 0

def first : Fin 7 → Fin 8 := ![0,0,2,0,4,4,6]
def after : Fin 7 → Fin 8 := ![1,3,3,7,5,7,7]
def leftMass (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![m 0,m 0+b 0+m 1,m 2,(m 0+b 0+m 1)+b 1+(m 2+b 2+m 3),
    m 4,m 4+b 4+m 5,m 6]
def rightMass (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![m 1,m 2+b 2+m 3,m 3,(m 4+b 4+m 5)+b 5+(m 6+b 6+m 7),
    m 5,m 6+b 6+m 7,m 7]
def totalMass (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  leftMass m b i+rightMass m b i+b i
def position (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 8) : E :=
  m 7 • G 7 + ∑ k : Fin 7, if i.val ≤ k.val then (m k.castSucc+b k) • G k.castSucc else 0
def endpoint (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 8) : E :=
  position m b G i-m i • G i

def Active (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) : Prop :=
  ∀ (i : Fin 7) (j : Fin 8), i.val ≤ j.val → j.val < (after i).val →
    ⟪G j-G (after i),endpoint m b G i.castSucc⟫=0 ∧
    ⟪G j-G (after i),endpoint m b G (after i)⟫=0

def Collapsed (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 7) : Prop :=
  ‖position m b G (first i)‖^2 =
    ‖position m b G (after i)+(totalMass m b i-m (after i)) • G (after i)‖^2

theorem endpoint_before (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 7) :
    endpoint m b G i.castSucc = position m b G i.succ+b i • G i.castSucc := by
  fin_cases i <;> simp [endpoint,position,Fin.sum_univ_succ] <;> module

theorem right_difference (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 7) :
    position m b G i.succ -
      (position m b G (after i)+(rightMass m b i-m (after i)) • G (after i)) =
      ∑ j : Fin 7, if i.val < j.val ∧ j.val < (after i).val then
        (m j.castSucc+b j) • (G j.castSucc-G (after i)) else 0 := by
  fin_cases i <;> simp [position,after,rightMass,Fin.sum_univ_succ] <;> module

theorem collapse_step (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 7)
    (ha : Active m b G) (hb : b i ≠ 0)
    (hg : b i*totalMass m b i=leftMass m b i*rightMass m b i)
    (hl : ‖position m b G (first i)‖^2 =
      ‖position m b G i.succ+(leftMass m b i+b i) • G i.castSucc‖^2)
    (hr : ‖position m b G i.succ‖^2 =
      ‖position m b G (after i)+(rightMass m b i-m (after i)) • G (after i)‖^2) :
    Collapsed m b G i := by
  let V := position m b G i.succ
  let W := position m b G (after i)+(rightMass m b i-m (after i)) • G (after i)
  have hz : endpoint m b G (after i)=W-rightMass m b i • G (after i) := by
    dsimp [endpoint,W]
    module
  have ht : i.val < (after i).val := by fin_cases i <;> decide
  have hG := ha i i.castSucc (by simp) ht
  have hV (k : Fin 8) (hk : ∀ j : Fin 8, i.val ≤ j.val → j.val < (after i).val →
      ⟪G j-G (after i),endpoint m b G k⟫=0) : ⟪V-W,endpoint m b G k⟫=0 := by
    dsimp [V,W]
    rw [right_difference,sum_inner]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · rw [real_inner_smul_left,hk j.castSucc (by simp; omega) hj.2,mul_zero]
    · exact inner_zero_left _
  have h1 := hV i.castSucc (fun j h1 h2 => (ha i j h1 h2).1)
  have h2 := hV (after i) (fun j h1 h2 => (ha i j h1 h2).2)
  rw [endpoint_before] at h1 hG
  rw [hz] at h2 hG
  have hc := gainfree_norm_collapse V W (G i.castSucc) (G (after i))
    (leftMass m b i) (rightMass m b i) (b i) hb hg hr h1 h2 hG.1 hG.2
  have he : W+(leftMass m b i+b i) • G (after i) =
      position m b G (after i)+(totalMass m b i-m (after i)) • G (after i) := by
    dsimp [W,totalMass]
    module
  exact hl.trans (by simpa only [he] using hc)

theorem position_step (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 7) :
    position m b G i.castSucc = position m b G i.succ+(m i.castSucc+b i) • G i.castSucc := by
  fin_cases i <;> simp [position,Fin.sum_univ_succ] <;> module

theorem collapse_leaf (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E) (i : Fin 7)
    (ha : Active m b G) (hb : b i ≠ 0)
    (hg : b i*totalMass m b i=leftMass m b i*rightMass m b i)
    (hf : first i=i.castSucc) (he : after i=i.succ)
    (hl : leftMass m b i=m i.castSucc) (hr : rightMass m b i=m i.succ) :
    Collapsed m b G i := by
  apply collapse_step m b G i ha hb hg
  · rw [hf,hl,position_step]
  · rw [he,hr,sub_self,zero_smul,add_zero]

theorem collapse_from_children (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E)
    (i l r : Fin 7) (ha : Active m b G) (hb : b i ≠ 0)
    (hg : b i*totalMass m b i=leftMass m b i*rightMass m b i)
    (hfl : first l=first i) (hel : after l=i.castSucc)
    (hfr : first r=i.succ) (her : after r=after i)
    (hml : totalMass m b l=leftMass m b i)
    (hmr : totalMass m b r=rightMass m b i)
    (hl : Collapsed m b G l) (hr : Collapsed m b G r) : Collapsed m b G i := by
  unfold Collapsed at hl hr
  rw [hfl,hel,hml] at hl
  rw [hfr,her,hmr] at hr
  apply collapse_step m b G i ha hb hg _ hr
  rw [hl,position_step]
  congr 2
  module

theorem full_collapse (m : Fin 8 → ℝ) (b : Fin 7 → ℝ) (G : Fin 8 → E)
    (ha : Active m b G) (hb : ∀ i, b i ≠ 0)
    (hg : ∀ i, b i*totalMass m b i=leftMass m b i*rightMass m b i) :
    ‖position m b G 0‖^2 = ‖totalMass m b 3 • G 7‖^2 := by
  have h0 := collapse_leaf m b G 0 ha (hb 0) (hg 0) rfl rfl rfl rfl
  have h2 := collapse_leaf m b G 2 ha (hb 2) (hg 2) rfl rfl rfl rfl
  have h4 := collapse_leaf m b G 4 ha (hb 4) (hg 4) rfl rfl rfl rfl
  have h6 := collapse_leaf m b G 6 ha (hb 6) (hg 6) rfl rfl rfl rfl
  have h1 : Collapsed m b G 1 := by
    apply collapse_from_children m b G 1 0 2 ha (hb 1) (hg 1)
      rfl rfl rfl rfl _ _ h0 h2
    all_goals simp [totalMass,leftMass,rightMass]; ring
  have h5 : Collapsed m b G 5 := by
    apply collapse_from_children m b G 5 4 6 ha (hb 5) (hg 5)
      rfl rfl rfl rfl _ _ h4 h6
    all_goals simp [totalMass,leftMass,rightMass]; ring
  have h3 : Collapsed m b G 3 := by
    apply collapse_from_children m b G 3 1 5 ha (hb 3) (hg 3)
      rfl rfl rfl rfl _ _ h1 h5
    all_goals simp [totalMass,leftMass,rightMass]; ring
  have hp : position m b G 7 = m 7 • G 7 := by
    simp [position,Fin.sum_univ_succ]
  have he : position m b G (after 3)+(totalMass m b 3-m (after 3)) • G (after 3) =
      totalMass m b 3 • G 7 := by
    change position m b G 7 + (totalMass m b 3-m 7) • G 7 = _
    rw [hp]
    module
  exact h3.trans (congrArg (fun v : E => ‖v‖^2) he)

end
end SilverAudit.EightStage
