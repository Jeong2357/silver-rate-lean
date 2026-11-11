-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.NegativeShadowSet

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3200000

/-- Literal suffix interval identities behind the small exterior debt
estimate; the signed schedule and every negative step are retained. -/
theorem exterior_interval_debt (T : ScheduleTree) (p : List Bool) (j : ℕ) :
    let xs := (T.descend ((p++[false])++List.replicate j true)).schedule
    drawdown xs ≤ T.leftDebt p ∧
      negativeMass xs ≤ positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule+T.leftDebt p := by
  let xs := (T.descend ((p++[false])++List.replicate j true)).schedule
  have hsuff := (T.descend (p++[false])).right_chain_suffix j
  rw [T.descend_append] at hsuff
  obtain ⟨before,hbefore⟩ := hsuff
  have hd : drawdown xs ≤ T.leftDebt p := by
    have hh := suffix_drawdown_mono before xs
    change drawdown xs ≤ drawdown (T.descend (p++[false])).schedule
    rwa [hbefore] at hh
  refine ⟨hd,?_⟩
  change negativeMass xs ≤ positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule+T.leftDebt p
  have hroot := T.descend_value p []
  cases htree : T.descend p with
  | leaf ys =>
    have hleft : T.descend (p++[false])=ScheduleTree.leaf [] := by rw [← T.descend_append,htree]; rfl
    have hxnil : xs=[] := by
      have hh : before++xs=[] := by simpa only [hleft,ScheduleTree.schedule] using hbefore
      exact (List.append_eq_nil_iff.mp hh).2
    rw [hxnil]
    simp only [negativeMass,List.map_nil,List.sum_nil]
    change 0 ≤ positiveMass ys-prefixMax ys+T.leftDebt p
    have hdef := prefixMax_le_positiveMass ys
    have hdebt := T.leftDebt_nonneg p
    linarith only [hdef,hdebt]
  | node left q right =>
    have hleft : T.descend (p++[false])=left := by
      rw [← T.descend_append,htree]
      cases left <;> rfl
    have hprefix : before++xs=left.schedule := by simpa only [hleft] using hbefore
    have hdef := interval_deficit_mono before xs (q::right.schedule)
    rw [hprefix] at hdef
    change negativeMass xs ≤ positiveMass (left.schedule++q::right.schedule)-
      prefixMax (left.schedule++q::right.schedule)+T.leftDebt p
    rw [negativeMass_identity xs]
    linarith only [hdef,hd]

theorem ScheduleTree.frontier_left_mem (left right : ScheduleTree) (q θ : ℝ) (hsel : θ<q) (p : List Bool) :
    false::p ∈ (ScheduleTree.node left q right).frontierPaths θ ↔ p ∈ left.frontierPaths θ := by
  classical
  simp [ScheduleTree.frontierPaths,hsel]

theorem ScheduleTree.frontier_right_mem (left right : ScheduleTree) (q θ : ℝ) (hsel : θ<q) (p : List Bool) :
    true::p ∈ (ScheduleTree.node left q right).frontierPaths θ ↔ p ∈ right.frontierPaths θ := by
  classical
  simp [ScheduleTree.frontierPaths,hsel]

/-- Every strict ancestor of a gap at a threshold is an actual selected
pivot of that cut, including the following exterior pivot. -/
theorem ScheduleTree.frontier_ancestor_selected (T : ScheduleTree) (θ : ℝ) (p d : List Bool)
    (hd : d ≠ []) (hp : p++d ∈ T.frontierPaths θ) : θ<T.vertexValue p := by
  induction p generalizing T with
  | nil =>
    cases T with
    | leaf xs => simpa [ScheduleTree.frontierPaths,hd] using hp
    | node left q right =>
      by_cases hq : θ<q
      · exact hq
      · have hh : d=[] := by simpa only [List.nil_append,ScheduleTree.frontierPaths,if_neg hq,Finset.mem_singleton] using hp
        exact False.elim (hd hh)
  | cons b p ih =>
    cases T with
    | leaf xs => simp [ScheduleTree.frontierPaths] at hp
    | node left q right =>
      have hq : θ<q := by
        by_contra hn
        simp only [ScheduleTree.frontierPaths,if_neg hn,Finset.mem_singleton,List.cons_append,List.cons_ne_nil] at hp
      cases b
      · exact ih left ((ScheduleTree.frontier_left_mem left right q θ hq (p++d)).mp hp)
      · exact ih right ((ScheduleTree.frontier_right_mem left right q θ hq (p++d)).mp hp)

theorem following_exterior_selected (T : ScheduleTree) (θ : ℝ) (v : List Bool)
    (hv : v.all id ≠ true) (hfront : v ∈ T.frontierPaths θ) : θ<T.vertexValue (exteriorAddress v hv) := by
  obtain ⟨j,hj⟩ := exteriorAddress_spec v hv
  have hh : exteriorAddress v hv++(false::List.replicate j true) ∈ T.frontierPaths θ := by rwa [← hj]
  exact T.frontier_ancestor_selected θ _ _ (List.cons_ne_nil _ _) hh

end
end SilverAudit.Bands
