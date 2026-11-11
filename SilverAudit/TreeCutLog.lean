-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TreeCutStates

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3200000

def MarkedAbove (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B : ℝ) : Prop :=
  ∀ p ∈ T.vertexPaths,keep (path++p)=true → B < T.vertexValue p

theorem MarkedAbove.left {left right : ScheduleTree} {v B : ℝ} {keep : List Bool → Bool} {path : List Bool}
    (hh : MarkedAbove (.node left v right) keep path B) : MarkedAbove left keep (path++[false]) B := by
  intro p hp hs
  have hm := (ScheduleTree.left_path_mem left right v p).mpr hp
  exact hh (false::p) hm (by simpa only [List.append_assoc,List.singleton_append] using hs)

theorem MarkedAbove.right {left right : ScheduleTree} {v B : ℝ} {keep : List Bool → Bool} {path : List Bool}
    (hh : MarkedAbove (.node left v right) keep path B) : MarkedAbove right keep (path++[true]) B := by
  intro p hp hs
  have hm := (ScheduleTree.right_path_mem left right v p).mpr hp
  exact hh (true::p) hm (by simpa only [List.append_assoc,List.singleton_append] using hs)

theorem ScheduleTree.markedPivots_positive (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B : ℝ)
    (hh : MarkedAbove T keep path B) : ∀ x ∈ markedPivots (T.marked keep path) B,0 < x := by
  induction T generalizing path with
  | leaf xs => simp only [marked,markedPivots_unselected,List.not_mem_nil,false_implies,implies_true]
  | node left q right ihL ihR =>
    rw [marked,markedPivots_append,markedPivots]
    by_cases hroot : keep path=true
    · rw [if_pos hroot]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ihL _ hh.left x hx
      · rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]
          exact sub_pos.mpr (hh [] (root_mem left right q) (by simpa using hroot))
        · exact ihR _ hh.right x hx
    · rw [if_neg hroot]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ihL _ hh.left x hx
      · exact ihR _ hh.right x hx

theorem logCost_concat (xs ys ps qs : List ℝ) (t : ℝ)
    (hxs : ∀ x ∈ xs,0 < x) (hys : ∀ y ∈ ys,0 < y)
    (hps : ∀ x ∈ ps,0 < x) (hqs : ∀ y ∈ qs,0 < y) (ht : 0 < t) :
    logCost (xs++ys) (ps++t::qs)=logCost xs ps+logCost ys qs-Real.log t := by
  have hx := list_product_positive xs hxs
  have hy := list_product_positive ys hys
  have hp := list_product_positive ps hps
  have hq := list_product_positive qs hqs
  unfold logCost
  rw [List.prod_append,List.prod_append,List.prod_cons,
    Real.log_div (mul_pos hx hy).ne' (mul_pos hp (mul_pos ht hq)).ne',
    Real.log_mul hx.ne' hy.ne',Real.log_mul hp.ne' (mul_pos ht hq).ne',Real.log_mul ht.ne' hq.ne',
    Real.log_div hx.ne' hp.ne',Real.log_div hy.ne' hq.ne']
  ring

/-- The recursive tree logarithm is the actual logarithmic product cut cost. -/
theorem ScheduleTree.cutLogState_eq (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) (hc : AncestorClosedMark T keep path) (ha : MarkedAbove T keep path B) :
    T.cutLogState keep path B Λ=
      logCost (paddedGapMasses (T.pruningGaps keep path) B Λ) (markedPivots (T.marked keep path) B) := by
  induction T generalizing path Λ with
  | leaf xs => simp [cutLogState,pruningGaps,marked,markedPivots_unselected,paddedGapMasses,logCost]
  | node left q right ihL ihR =>
    by_cases hroot : keep path=true
    · have hq : B<q := ha [] (root_mem left right q) (by simpa using hroot)
      rw [cutLogState,if_pos hroot,pruningGaps,if_pos hroot,marked,markedPivots_append,markedPivots,if_pos hroot,
        paddedGapMasses_append _ _ B Λ (right.pruningGaps_nonempty keep (path++[true])),← paddedGapMasses_zero,
        logCost_concat _ _ _ _ (q-B)
          (paddedGapMasses_positive _ B 0 hB le_rfl) (paddedGapMasses_positive _ B Λ hB hΛ)
          (left.markedPivots_positive keep (path++[false]) B ha.left)
          (right.markedPivots_positive keep (path++[true]) B ha.right) (sub_pos.mpr hq),
        ihL _ 0 le_rfl hc.left ha.left,ihR _ Λ hΛ hc.right ha.right]
    · have hnone : ∀ p ∈ (ScheduleTree.node left q right).vertexPaths,keep (path++p)=false := by
        intro p hp
        apply Bool.eq_false_of_not_eq_true
        intro hs
        have hh := hc [] p hp (by simpa using hs)
        exact hroot (by simpa using hh)
      rw [cutLogState,if_neg hroot,pruningGaps,if_neg hroot,
        (ScheduleTree.node left q right).marked_unselected keep path hnone,markedPivots_unselected]
      simp [paddedGapMasses,logCost]

end
end SilverAudit.Bands
