-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningGainCap

namespace SilverAudit.Transport
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6000000

theorem pruningScore_gain_identity {T : ScheduleTree} (P : RecordPruning T) (reward : List Bool → ℝ)
    (path : List Bool) (B Λ penalty : ℝ)
    (hag : ∀ a ∈ T.vertexPaths,reward (path++a)=T.splitGain a B Λ-penalty) :
    pruningScore P reward path=pruningGainSum P B Λ-penalty*(pruningCount P : ℝ) := by
  induction P generalizing path Λ with
  | stop T => simp only [pruningScore,pruningGainSum,pruningCount,Nat.cast_zero,mul_zero,sub_self]
  | @split left right q L R ihL ihR =>
    have hroot : reward path=(ScheduleTree.node left q right).splitGain [] B Λ-penalty := by
      simpa only [List.append_nil] using hag [] (ScheduleTree.root_mem _ _ _)
    have hleft : ∀ a ∈ left.vertexPaths,reward ((path++[false])++a)=left.splitGain a B 0-penalty := by
      intro a ha
      have hh := hag (false::a) ((ScheduleTree.left_path_mem left right q a).mpr ha)
      simpa only [ScheduleTree.splitGain_left,List.append_assoc,List.singleton_append] using hh
    have hright : ∀ a ∈ right.vertexPaths,reward ((path++[true])++a)=right.splitGain a B Λ-penalty := by
      intro a ha
      have hh := hag (true::a) ((ScheduleTree.right_path_mem left right q a).mpr ha)
      simpa only [ScheduleTree.splitGain_right,List.append_assoc,List.singleton_append] using hh
    rw [pruningScore,hroot,ihL _ 0 hleft,ihR _ Λ hright]
    simp only [pruningGainSum,pruningCount,Nat.cast_add,Nat.cast_one]
    ring

theorem bellman_actual_gain_cap (T : ScheduleTree) (U : Finset (List Bool)) (reward : List Bool → ℝ)
    (path : List Bool) (B Λ δ penalty : ℝ) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hpenalty : 2*δ ≤ penalty)
    (hag : ∀ a ∈ T.vertexPaths,reward (path++a)=T.splitGain a B Λ-penalty)
    (helig : MarkedAbove T (fun p => decide (p ∈ U)) path B)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    bellmanValue T U reward path ≤ localRefinementBudget T B Λ := by
  obtain ⟨P,hP,heq⟩ := bellmanValue_attained T U reward path
  have hAbove := pruningAbove_of_allowed P U path B hP helig
  rw [← heq,pruningScore_gain_identity P reward path B Λ penalty hag]
  exact pruning_penalized_gain_cap P B Λ δ penalty hB hΛ hδ hpenalty hAbove hphi

theorem terminal_padding_append (v a : List Bool) (Λ : ℝ) :
    terminalPathPadding (v++a) Λ=terminalPathPadding a (terminalPathPadding v Λ) := by
  by_cases hv : v.all id=true
  · simp [terminalPathPadding,List.all_append,hv]
  · have hf : v.all id=false := Bool.eq_false_of_not_eq_true hv
    simp [terminalPathPadding,List.all_append,hf]

theorem padded_mass_descend (T : ScheduleTree) (v a : List Bool) (B Λ : ℝ) :
    (T.descend v).paddedMass a B (terminalPathPadding v Λ)=T.paddedMass (v++a) B Λ := by
  unfold ScheduleTree.paddedMass
  rw [T.descend_append,terminal_padding_append]

theorem split_gain_descend (T : ScheduleTree) (v a : List Bool) (B Λ : ℝ) :
    (T.descend v).splitGain a B (terminalPathPadding v Λ)=T.splitGain (v++a) B Λ := by
  unfold ScheduleTree.splitGain
  simp only [padded_mass_descend,ScheduleTree.descend_value,List.append_assoc]

def actualValue (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty : ℝ) (v : List Bool) : ℝ :=
  bellmanValue (T.descend v) U (fun p => T.splitGain p B Λ-penalty) v

theorem actualValue_nonneg (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty : ℝ) (v : List Bool) :
    0 ≤ actualValue T U B Λ penalty v := bellmanValue_nonneg _ _ _ _

theorem actualValue_mono (T : ScheduleTree) (U V : Finset (List Bool)) (B Λ penalty : ℝ)
    (hUV : U ⊆ V) (v : List Bool) : actualValue T U B Λ penalty v ≤ actualValue T V B Λ penalty v :=
  bellmanValue_mono _ U V _ hUV v

theorem actualValue_cap (T : ScheduleTree) (U : Finset (List Bool)) (B Λ δ penalty : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hpenalty : 2*δ ≤ penalty)
    (helig : ∀ p ∈ U,B<T.vertexValue p)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) (v : List Bool) :
    actualValue T U B Λ penalty v ≤ localRefinementBudget (T.descend v) B (terminalPathPadding v Λ) := by
  apply bellman_actual_gain_cap _ U _ v B _ δ penalty hB (terminalPathPadding_nonneg v Λ hΛ) hδ hpenalty
  · intro a ha
    rw [split_gain_descend]
  · intro a ha hs
    rw [T.descend_value]
    exact helig (v++a) (of_decide_eq_true hs)
  · exact hphi

/-- A fixed source penalty eta/u bounds every actual admissible pruning
by D_v+A_v, uniformly before the arbitrary tree, vertex set and root. -/
theorem uniform_pruning_value_bound (c1 : ℝ) (hc1 : 0<c1) :
    ∃ eta u0 : ℝ,0<eta ∧ 1 ≤ u0 ∧ ∀ u : ℝ,u0 ≤ u →
      ∀ (T : ScheduleTree) (Λ : ℝ),0 ≤ Λ → ∀ U : Finset (List Bool),
      (∀ p ∈ U,Real.exp (c1*u)<T.vertexValue p) → ∀ v : List Bool,
      0 ≤ actualValue T U (Real.exp (c1*u)) Λ (eta/u) v ∧
      actualValue T U (Real.exp (c1*u)) Λ (eta/u) v ≤
        localRefinementBudget (T.descend v) (Real.exp (c1*u)) (terminalPathPadding v Λ) := by
  obtain ⟨C,hC,X0,hX0,hupper⟩ := ArcCost.phi_padded_upper
  let eta := C/c1
  let u0 := max 1 (max (X0/(2*c1)) (Real.log 2/c1))
  refine ⟨eta,u0,div_pos hC hc1,le_max_left _ _,?_⟩
  intro u hu T Λ hΛ U helig v
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0<u := by linarith
  have hX : X0 ≤ 2*c1*u := by
    have hh := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hc1)).mp
      (hu.trans' ((le_max_left _ _).trans (le_max_right _ _)))
    nlinarith only [hh]
  have hlog : Real.log 2 ≤ c1*u := by
    have hh := (div_le_iff₀ hc1).mp (hu.trans' ((le_max_right _ _).trans (le_max_right _ _)))
    nlinarith only [hh]
  have hB : 2 ≤ Real.exp (c1*u) := by
    have hh := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
  let δ := (C/(2*c1))/u
  have hδ : 0 ≤ δ := (div_pos (div_pos hC (mul_pos (by norm_num) hc1)) hu0).le
  have hpen : 2*δ ≤ eta/u := by
    have heq : 2*δ=eta/u := by dsimp only [δ,eta]; field_simp <;> ring
    exact heq.le
  have hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+Real.exp (c1*u)) := by
    intro s hs
    have hh := hupper (2*c1*u) hX s hs
    have heq : C/(2*c1*u)=δ := by dsimp only [δ]; field_simp <;> ring
    rw [heq,show (2*c1*u)/2=c1*u by ring] at hh
    exact hh
  exact ⟨actualValue_nonneg T U _ Λ _ v,actualValue_cap T U _ Λ δ _ hB hΛ hδ hpen helig hphi v⟩

end
end SilverAudit.Transport
