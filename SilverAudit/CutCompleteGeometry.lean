-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ChronologicalFrontier

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 5400000

/-- The literal immediately-following cut gap supplies all geometric
inputs used in the complete construction. No following-gap location or
logarithmic comparison is assumed separately. -/
theorem completeGeometry_of_cut (T : ScheduleTree) (hT : T.Cartesian) (v r p : List Bool)
    (d j : ℕ) (B Λ η y L : ℝ) (hB : 0 ≤ B)
    (hv : v.all id=false)
    (hgood : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η)
    (hpad : ∀ a : List Bool,a.length ≤ d+2 → B/(T.vertexValue (v++a)-B) ≤ η)
    (hline : v=exteriorLine p (j+1)) (hi : ImmediateFollowing T (B+Real.exp y) v r)
    (hp : T.IsJointGood p B Λ η) (hr : T.IsGood r B Λ η)
    (hL : T.IsGood (r++[false]) B Λ η) (hR : T.IsGood (r++[true]) B Λ η)
    (htermP : terminalPathPadding p Λ=0) (htermR : terminalPathPadding r Λ=0)
    (hpadP : B/(T.vertexValue p-B) ≤ η) (hpadR : B/(T.vertexValue r-B) ≤ η)
    (hpadL : B/(T.vertexValue (r++[false])-B) ≤ η) (hpadRR : B/(T.vertexValue (r++[true])-B) ≤ η)
    (hvis : |Real.log (T.vertexValue r-B)-y| ≤ L) : CompleteGeometry T v r p d B Λ η L := by
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  refine {
    nonterminal := hv
    selected_good := hgood
    selected_padding := hpad
    following_left := ⟨j,?_⟩
    following_right := following_frontier_right T _ v r p j hline hi
    exterior_good := hp
    fallback_good := hr
    fallback_left := hL
    fallback_right := hR
    exterior_terminal := htermP
    fallback_terminal := htermR
    exterior_padding := hpadP
    fallback_padding := hpadR
    fallback_left_padding := hpadL
    fallback_right_padding := hpadRR
    logarithmic_visibility := frontier_log_visibility T hT v r B y L hB hroot.1 hi hvis
  }
  simpa only [exteriorLine,List.append_assoc,List.singleton_append] using hline

end
end SilverAudit.Tiles
