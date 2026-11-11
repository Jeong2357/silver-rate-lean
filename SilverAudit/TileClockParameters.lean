-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileClockTree

namespace SilverAudit.Tiles
open HighParameters HighClockMap HighVariation HighNeighborhood
noncomputable section
set_option maxHeartbeats 4800000

/-- The literal sixteen physical clocks obtained from a conserved
three-level signed interval tree and one common scale. -/
def parametersFromTree (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s : ℝ) : Param :=
  ![M 4/K 0,M 3/s,M 4/s,K 1/s,M 5/s,M 6/s,K 2/s,
    M 7/s,K 3/s,M 9/s,K 4/s,M 11/s,K 5/s,M 13/s,K 6/s,1/s]

theorem parameter_root_pivot (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s : ℝ)
    (hM : M 4 ≠ 0) (hK : K 0 ≠ 0) (hs : s ≠ 0) :
    (M 4/s)/(M 4/K 0)=K 0/s := by field_simp <;> ring

theorem pivotOf_parametersFromTree (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s : ℝ)
    (hM : M 4 ≠ 0) (hK : K 0 ≠ 0) (hs : s ≠ 0) (i : Fin 7) :
    pivotOf (parametersFromTree M K s) i=K i/s := by
  fin_cases i
  · exact parameter_root_pivot M K s hM hK hs
  all_goals rfl

theorem massOf_parametersFromTree (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s : ℝ)
    (hM : M 4 ≠ 0) (hK : K 0 ≠ 0) (hs : s ≠ 0)
    (hcons : ∀ i : Fin 7,M (childL i)+M (childR i)+K i=M (parentNode i)) (i : Fin 15) :
    massOf (parametersFromTree M K s) i=M i/s := by
  have h0 := hcons 0
  have h1 := hcons 1
  have h2 := hcons 2
  have h3 := hcons 3
  have h4 := hcons 4
  have h5 := hcons 5
  have h6 := hcons 6
  change M 1+M 2+K 0=M 0 at h0
  change M 3+M 4+K 1=M 1 at h1
  change M 5+M 6+K 2=M 2 at h2
  change M 7+M 8+K 3=M 3 at h3
  change M 9+M 10+K 4=M 4 at h4
  change M 11+M 12+K 5=M 5 at h5
  change M 13+M 14+K 6=M 6 at h6
  fin_cases i
  · change (M 3/s+M 4/s+K 1/s)+(M 5/s+M 6/s+K 2/s)+(M 4/s)/(M 4/K 0)=M 0/s
    rw [parameter_root_pivot M K s hM hK hs]
    field_simp
    <;> linarith only [h0,h1,h2]
  · change M 3/s+M 4/s+K 1/s=M 1/s
    field_simp
    <;> linarith only [h1]
  · change M 5/s+M 6/s+K 2/s=M 2/s
    field_simp
    <;> linarith only [h2]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change M 3/s-M 7/s-K 3/s=M 8/s
    field_simp
    <;> linarith only [h3]
  · rfl
  · change M 4/s-M 9/s-K 4/s=M 10/s
    field_simp
    <;> linarith only [h4]
  · rfl
  · change M 5/s-M 11/s-K 5/s=M 12/s
    field_simp
    <;> linarith only [h5]
  · rfl
  · change M 6/s-M 13/s-K 6/s=M 14/s
    field_simp
    <;> linarith only [h6]

theorem parametersFromTree_positive (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s : ℝ)
    (hM : ∀ i,0<M i) (hK : ∀ i,0<K i) (hs : 0<s)
    (hcons : ∀ i : Fin 7,M (childL i)+M (childR i)+K i=M (parentNode i)) :
    ParametersPositive (parametersFromTree M K s) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact div_pos (hM 4) (hK 0)
  · exact div_pos (hM 6) hs
  · change 0<M 3/s+K 1/s
    exact add_pos (div_pos (hM 3) hs) (div_pos (hK 1) hs)
  · change 0<M 5/s+K 2/s
    exact add_pos (div_pos (hM 5) hs) (div_pos (hK 2) hs)
  · intro i
    rw [← massOf_leaf,massOf_parametersFromTree M K s (hM 4).ne' (hK 0).ne' hs.ne' hcons]
    exact div_pos (hM _) hs
  · intro i
    fin_cases i
    · exact div_pos (hK 3) hs
    · exact div_pos (hK 1) hs
    · exact div_pos (hK 4) hs
    · change 0<(M 4/s)/(M 4/K 0)
      rw [parameter_root_pivot M K s (hM 4).ne' (hK 0).ne' hs.ne']
      exact div_pos (hK 0) hs
    · exact div_pos (hK 5) hs
    · exact div_pos (hK 2) hs
    · exact div_pos (hK 6) hs

/-- The high interpolation lemma's seven gain coordinates are exactly
the original signed virtual-pivot gains; common scaling cancels. -/
theorem gainOf_parametersFromTree (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (s : ℝ)
    (hM : ∀ i,0<M i) (hK : ∀ i,0<K i) (hs : 0<s)
    (hcons : ∀ i : Fin 7,M (childL i)+M (childR i)+K i=M (parentNode i)) (i : Fin 7) :
    gainOf (parametersFromTree M K s) i=Real.log (K i*M (parentNode i)/(M (childL i)*M (childR i))) := by
  unfold gainOf
  rw [pivotOf_parametersFromTree M K s (hM 4).ne' (hK 0).ne' hs.ne']
  simp only [massOf_parametersFromTree M K s (hM 4).ne' (hK 0).ne' hs.ne' hcons]
  congr 1
  field_simp [(hM (childL i)).ne',(hM (childR i)).ne',hs.ne']
  <;> ring

end
end SilverAudit.Tiles
