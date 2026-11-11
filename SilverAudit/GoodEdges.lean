-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodScaleWeights

namespace SilverAudit.Bands
open Silver SilverAudit.SignedIntervals
noncomputable section
set_option maxHeartbeats 1000000

structure GoodPivot (η : ℝ) where
  a : ℝ
  b : ℝ
  t : ℝ
  z : ℝ
  ell : ℝ
  a_positive : 0 < a
  b_positive : 0 < b
  scale_positive : 0 < t
  parent_positive : 0 < z
  log_bound : (Real.log (a/(rho*t)))^2+(Real.log (b/(rho*t)))^2 ≤ η^2
  deficit_nonnegative : 0 ≤ ell
  deficit_small : ell ≤ η*t
  parent_identity : z=a+b+t-ell

def signedGoodPivot (L R : List ℝ) (h B Λ η : ℝ) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hh : B < h)
    (hlog : (Real.log ((prefixMax L+B)/(rho*(h-B))))^2+
      (Real.log ((prefixMax R+B+Λ)/(rho*(h-B))))^2 ≤ η^2)
    (hsmall : min (drawdown L) (h+prefixMax R) ≤ η*(h-B)) : GoodPivot η where
  a := prefixMax L+B
  b := prefixMax R+B+Λ
  t := h-B
  z := prefixMax (L++h::R)+B+Λ
  ell := min (drawdown L) (h+prefixMax R)
  a_positive := (padded_split_masses L R h B Λ hB hΛ hh).1
  b_positive := (padded_split_masses L R h B Λ hB hΛ hh).2.1
  scale_positive := sub_pos.mpr hh
  parent_positive := by have h := prefixMax_nonneg (L++h::R); linarith
  log_bound := hlog
  deficit_nonnegative := le_min (drawdown_nonneg L) (by have := prefixMax_nonneg R; linarith)
  deficit_small := hsmall
  parent_identity := by have h := (padded_split_masses L R h B Λ hB hΛ hh).2.2.2.2.2; linarith

/-- All parent/child asymptotic conclusions, with fixed uniform constants.
The parent relation is the exact common padded interval mass, on either side.
`signedGoodPivot` instantiates this with the original signed interval data. -/
theorem good_edges : ∃ C > 0, ∃ δ > 0, ∀ η : ℝ, 0 ≤ η → η ≤ δ →
    ∀ p v : GoodPivot η, v.z=p.a ∨ v.z=p.b →
      |v.t/p.t-rho⁻¹| ≤ C*η ∧
      |Real.log p.t-Real.log v.t-Real.log rho| ≤ C*η ∧
      |v.t^nu/p.t^nu-1/2| ≤ C*η := by
  obtain ⟨C,hC,d,hd,hscale⟩ := good_edge_scales
  let δ := min d 1
  refine ⟨C,hC,δ,lt_min hd zero_lt_one,fun η hη hηδ p v hparent => ?_⟩
  have hη1 : η ≤ 1 := hηδ.trans (min_le_right _ _)
  have hηd : η ≤ d := hηδ.trans (min_le_left _ _)
  obtain ⟨ha,hb,hz⟩ := good_parent_mass v.a v.b v.t v.z v.ell η v.a_positive v.b_positive
    v.scale_positive hη hη1 v.log_bound ⟨v.deficit_nonnegative,v.deficit_small⟩ v.parent_identity
  obtain ⟨hlogA,hlogB⟩ := log_distance_components p.a p.b p.t η hη p.log_bound
  have hmass : |v.z/p.t-rho| ≤ 2*rho*η := by
    cases hparent with
    | inl h => rw [h]; exact log_close_mass p.a p.t η p.a_positive p.scale_positive hη hη1 hlogA
    | inr h => rw [h]; exact log_close_mass p.b p.t η p.b_positive p.scale_positive hη hη1 hlogB
  exact hscale v.z p.t v.t η v.parent_positive p.scale_positive v.scale_positive hη hηd hmass hz

end
end SilverAudit.Bands
