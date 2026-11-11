-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BinaryTileGrouping

namespace SilverAudit.Tiles
noncomputable section
set_option maxHeartbeats 4400000

theorem levelWords_zero : levelWords 0={[]} := by
  ext v
  rw [mem_levelWords,Finset.mem_singleton]
  simp

theorem levelWords_one : (Finset.univ : Finset Bool).image (fun b => [b])=levelWords 1 := by
  classical
  have hinj : Function.Injective (fun b : Bool => [b]) := by intro a b h; simpa using h
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_levelWords _ _).mpr rfl
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,levelWords_card]
    norm_num

theorem prod_level_children {α : Type*} [CommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∏ v ∈ levelWords d,f (v++[false])*f (v++[true]))=∏ v ∈ levelWords (d+1),f v := by
  classical
  rw [prod_levelWords_add,← levelWords_one]
  apply Finset.prod_congr rfl
  intro v hv
  rw [Finset.prod_image (fun a ha b hb heq => by simpa using heq),Fintype.prod_bool]
  exact mul_comm _ _

def gainFactor (M K : List Bool → ℝ) (v : List Bool) : ℝ :=
  K v*M v/(M (v++[false])*M (v++[true]))

theorem level_gain_product (M K : List Bool → ℝ) (d : ℕ) :
    (∏ v ∈ levelWords d,gainFactor M K v)=
      ((∏ v ∈ levelWords d,K v)*(∏ v ∈ levelWords d,M v))/(∏ v ∈ levelWords (d+1),M v) := by
  unfold gainFactor
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,← prod_level_children]

/-- Exact cancellation of every internal interval mass in a full binary
pruning, retaining only the root and bottom interval masses. -/
theorem complete_gain_product (M K : List Bool → ℝ) (d : ℕ) (hM : ∀ v,M v ≠ 0) :
    (∏ v ∈ prefixWords d,gainFactor M K v)=
      M []*(∏ v ∈ prefixWords d,K v)/(∏ v ∈ levelWords (d+1),M v) := by
  classical
  let A := fun j : ℕ => ∏ v ∈ levelWords j,M v
  have hA : ∀ j,A j ≠ 0 := fun j => Finset.prod_ne_zero_iff.mpr (fun v hv => hM v)
  have htel : ∀ n : ℕ,(∏ j ∈ Finset.range n,A j/A (j+1))=A 0/A n := by
    intro n
    induction n with
    | zero => simp [hA]
    | succ n ih =>
      rw [Finset.prod_range_succ,ih]
      field_simp [hA]
      <;> ring
  have hA0 : A 0=M [] := by dsimp only [A]; rw [levelWords_zero,Finset.prod_singleton]
  calc
    _ = ∏ j ∈ Finset.range (d+1),(∏ v ∈ levelWords j,K v)*(A j/A (j+1)) := by
      rw [prod_prefixWords]
      apply Finset.prod_congr rfl
      intro j hj
      rw [level_gain_product]
      change ((∏ v ∈ levelWords j,K v)*A j)/A (j+1)=(∏ v ∈ levelWords j,K v)*(A j/A (j+1))
      ring
    _ = (∏ j ∈ Finset.range (d+1),∏ v ∈ levelWords j,K v)*(A 0/A (d+1)) := by
      rw [Finset.prod_mul_distrib,htel]
    _ = _ := by rw [← prod_prefixWords,hA0]; ring

theorem gainFactor_positive (M K : List Bool → ℝ) (v : List Bool)
    (hM : ∀ v,0<M v) (hK : ∀ v,0<K v) : 0<gainFactor M K v :=
  div_pos (mul_pos (hK v) (hM v)) (mul_pos (hM _) (hM _))

theorem complete_log_gain (M K : List Bool → ℝ) (d : ℕ)
    (hM : ∀ v,0<M v) (hK : ∀ v,0<K v) :
    (∑ v ∈ prefixWords d,Real.log (gainFactor M K v))=
      Real.log (M []*(∏ v ∈ prefixWords d,K v)/(∏ v ∈ levelWords (d+1),M v)) := by
  apply Real.exp_injective
  rw [Real.exp_sum]
  have hprod : (∏ v ∈ prefixWords d,Real.exp (Real.log (gainFactor M K v)))=
      ∏ v ∈ prefixWords d,gainFactor M K v := by
    apply Finset.prod_congr rfl
    intro v hv
    exact Real.exp_log (gainFactor_positive M K v hM hK)
  rw [hprod,complete_gain_product M K d (fun v => (hM v).ne')]
  rw [Real.exp_log (div_pos (mul_pos (hM []) (Finset.prod_pos (fun v hv => hK v)))
    (Finset.prod_pos (fun v hv => hM v)))]

theorem prod_prefixWords_succ {α : Type*} [CommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∏ v ∈ prefixWords (d+1),f v)=(∏ v ∈ prefixWords d,f v)*(∏ v ∈ levelWords (d+1),f v) := by
  rw [prod_prefixWords,Finset.prod_range_succ,← prod_prefixWords]

theorem sum_prefixWords_succ {α : Type*} [AddCommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∑ v ∈ prefixWords (d+1),f v)=(∑ v ∈ prefixWords d,f v)+(∑ v ∈ levelWords (d+1),f v) := by
  rw [sum_prefixWords,Finset.sum_range_succ,← sum_prefixWords]

end
end SilverAudit.Tiles
