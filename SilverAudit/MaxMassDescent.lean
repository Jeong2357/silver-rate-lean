-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DelayedSmallPivotRegion

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3800000

/-- A finite descent through selected roots, always following a child with
maximal actual padded mass. Its final interval fails one stopping condition. -/
inductive MaxMassDescent (T : ScheduleTree) (B Λ θ S : ℝ) : List Bool → List Bool → Prop
  | stop (p : List Bool) (hstop : T.vertexValue p ≤ θ ∨ T.paddedMass p B Λ<S/2) :
      MaxMassDescent T B Λ θ S p []
  | step (p : List Bool) (b : Bool) (d : List Bool)
      (hselected : θ<T.vertexValue p) (hhalf : S/2 ≤ T.paddedMass p B Λ)
      (hmax : T.paddedMass (p++[b]) B Λ=
        max (T.paddedMass (p++[false]) B Λ) (T.paddedMass (p++[true]) B Λ))
      (htail : MaxMassDescent T B Λ θ S (p++[b]) d) :
      MaxMassDescent T B Λ θ S p (b::d)

/-- Existence follows by structural descent in the actual finite tree;
the input schedule need not satisfy any mass monotonicity assumption. -/
theorem maxMassDescent_exists (T : ScheduleTree) (p : List Bool) (B Λ θ S : ℝ) (hθ : 0 ≤ θ) :
    ∃ d : List Bool,MaxMassDescent T B Λ θ S p d := by
  have aux : ∀ A : ScheduleTree,∀ p : List Bool,T.descend p=A →
      ∃ d : List Bool,MaxMassDescent T B Λ θ S p d := by
    intro A
    induction A with
    | leaf xs =>
      intro p hp
      have hroot := T.descend_value p []
      simp only [hp,ScheduleTree.vertexValue,List.append_nil] at hroot
      exact ⟨[],MaxMassDescent.stop p (Or.inl (by linarith))⟩
    | node left q right ihL ihR =>
      intro p hp
      by_cases hsel : θ<T.vertexValue p
      · by_cases hhalf : S/2 ≤ T.paddedMass p B Λ
        · by_cases hside : T.paddedMass (p++[false]) B Λ ≤ T.paddedMass (p++[true]) B Λ
          · have hchild : T.descend (p++[true])=right := by
              rw [← T.descend_append,hp]
              cases right <;> rfl
            obtain ⟨d,hd⟩ := ihR (p++[true]) hchild
            exact ⟨true::d,MaxMassDescent.step p true d hsel hhalf (max_eq_right hside).symm hd⟩
          · have hchild : T.descend (p++[false])=left := by
              rw [← T.descend_append,hp]
              cases left <;> rfl
            obtain ⟨d,hd⟩ := ihL (p++[false]) hchild
            exact ⟨false::d,MaxMassDescent.step p false d hsel hhalf (max_eq_left (le_of_not_ge hside)).symm hd⟩
        · exact ⟨[],MaxMassDescent.stop p (Or.inr (lt_of_not_ge hhalf))⟩
      · exact ⟨[],MaxMassDescent.stop p (Or.inl (le_of_not_gt hsel))⟩
  exact aux (T.descend p) p rfl

theorem MaxMassDescent.endpoint {T : ScheduleTree} {B Λ θ S : ℝ} {p d : List Bool}
    (h : MaxMassDescent T B Λ θ S p d) :
    T.vertexValue (p++d) ≤ θ ∨ T.paddedMass (p++d) B Λ<S/2 := by
  induction h with
  | stop p hs => simpa only [List.append_nil] using hs
  | step p b d hsel hhalf hmax ht ih =>
    simpa only [List.append_assoc,List.singleton_append] using ih

theorem MaxMassDescent.interior {T : ScheduleTree} {B Λ θ S : ℝ} {p d : List Bool}
    (h : MaxMassDescent T B Λ θ S p d) : ∀ j : ℕ,j<d.length →
      θ<T.vertexValue (p++d.take j) ∧ S/2 ≤ T.paddedMass (p++d.take j) B Λ ∧
      T.paddedMass (p++d.take (j+1)) B Λ=
        max (T.paddedMass ((p++d.take j)++[false]) B Λ) (T.paddedMass ((p++d.take j)++[true]) B Λ) := by
  induction h with
  | stop p hs => simp
  | step p b d hsel hhalf hmax ht ih =>
    intro j hj
    cases j with
    | zero => simpa using And.intro hsel (And.intro hhalf hmax)
    | succ j =>
      have hj' : j<d.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj
      simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using ih j hj'

theorem path_take_injective (p d : List Bool) :
    Set.InjOn (fun j : ℕ => p++d.take j) (Finset.range d.length : Set ℕ) := by
  intro i hi j hj heq
  have hil : i ≤ d.length := (Finset.mem_range.mp hi).le
  have hjl : j ≤ d.length := (Finset.mem_range.mp hj).le
  have hlen := congrArg List.length heq
  simp only [List.length_append,List.length_take,min_eq_left hil,min_eq_left hjl] at hlen
  omega

def descentVertices (p d : List Bool) : Finset (List Bool) :=
  (Finset.range d.length).image (fun j => p++d.take j)

theorem sum_descentVertices (p d : List Bool) (f : List Bool → ℝ) :
    (∑ q ∈ descentVertices p d,f q)=∑ j ∈ Finset.range d.length,f (p++d.take j) := by
  classical
  exact Finset.sum_image (path_take_injective p d)

/-- Local positive-part power inequalities telescope on every certified
descent, even when signed interval masses increase at some steps. -/
theorem MaxMassDescent.energy {T : ScheduleTree} {B Λ θ S : ℝ} {p d : List Bool}
    (h : MaxMassDescent T B Λ θ S p d) (c : ℝ) (hc : 0 ≤ c)
    (hpay : ∀ j : ℕ,j<d.length →
      c*max ((T.paddedMass (p++d.take j) B Λ)^Silver.nu-
        (max (T.paddedMass ((p++d.take j)++[false]) B Λ)
          (T.paddedMass ((p++d.take j)++[true]) B Λ))^Silver.nu) 0 ≤
        T.splitExcess (p++d.take j) B Λ) :
    c*((T.paddedMass p B Λ)^Silver.nu-(T.paddedMass (p++d) B Λ)^Silver.nu) ≤
      ∑ q ∈ descentVertices p d,T.splitExcess q B Λ := by
  have hterm : ∀ j ∈ Finset.range d.length,
      c*((T.paddedMass (p++d.take j) B Λ)^Silver.nu-
        (T.paddedMass (p++d.take (j+1)) B Λ)^Silver.nu) ≤ T.splitExcess (p++d.take j) B Λ := by
    intro j hj
    have hh := (mul_le_mul_of_nonneg_left (le_max_left _ _) hc).trans (hpay j (Finset.mem_range.mp hj))
    rw [← (h.interior j (Finset.mem_range.mp hj)).2.2] at hh
    exact hh
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum,sum_state_differences (fun j => (T.paddedMass (p++d.take j) B Λ)^Silver.nu)] at hsum
  rw [sum_descentVertices p d (fun q => T.splitExcess q B Λ)]
  simpa only [List.take_zero,List.append_nil,List.take_length] using hsum

end
end SilverAudit.Bands
