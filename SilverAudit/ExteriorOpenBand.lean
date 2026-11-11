-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorTargetsLemma

namespace SilverAudit.Bands
open Silver SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

/-- The paper's literal half-open band (l,r], including all upper ties. -/
def ScheduleTree.effectiveOpenBand (T : ScheduleTree) (B l r : ℝ) : Finset (List Bool) := by
  classical
  exact (T.effectiveVertexBand B l r).filter (fun v => l<Real.log (T.vertexValue v-B))

theorem exteriorLine_open_parent (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (j : ℕ) (B l r : ℝ)
    (hv : exteriorLine p (j+1) ∈ T.effectiveOpenBand B l r)
    (hp : p ∈ T.effectiveVertexBand B l r) : p ∈ T.effectiveOpenBand B l r := by
  classical
  obtain ⟨hvband,hvlower⟩ := Finset.mem_filter.mp hv
  have hvdata := Finset.mem_filter.mp hvband
  have hpriority := exteriorLine_value_antitone T hT p 0 (j+1) (j+1) (Nat.zero_le _) le_rfl hvdata.1
  have hlog := Real.log_le_log (sub_pos.mpr hvdata.2.1) (sub_le_sub_right hpriority B)
  exact Finset.mem_filter.mpr ⟨hp,hvlower.trans_le hlog⟩

/-- Full source exterior-target lemma for its half-open band convention.
This restricts the stronger closed-band construction and proves that each
remaining following pivot also satisfies the strict lower endpoint. -/
theorem exterior_targets_open_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β C : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
        ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
          (∀ v ∈ S\M,let p := followingExterior v
            ∃ j : ℕ,v=exteriorLine p (j+1) ∧ p ∈ T.effectiveOpenBand B l r ∧
              (∀ i : ℕ,i ≤ j+1 → T.IsJointGood (exteriorLine p i) B Λ η) ∧
              T.vertexValue p/T.vertexValue v ≤ C*u^γ ∧
              negativeMass (T.descend v).schedule ≤ C*u^(-a+γ)*T.intervalMass v) ∧
          (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ C*rankW D k := by
  classical
  obtain ⟨γ,β,C,hγ,hγa,hβ,hC,u0,hu0,hclosed⟩ := exterior_targets_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha ha2
  refine ⟨γ,β,C,hγ,hγa,hβ,hC,u0,hu0,?_⟩
  filter_upwards [hclosed] with k hk
  intro u hu hmargin
  dsimp only
  intro l r hl hlr hr
  obtain ⟨M,hMsub,hMw,hprops,hdebt⟩ := hk u hu hmargin l r hl hlr hr
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  let S0 := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
  let M0 := M∩S
  have hSS0 : S ⊆ S0 := by
    intro v hv
    obtain ⟨hvband,hgood⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvband).1,hgood⟩
  have hremain : S\M0 ⊆ S0\M := by
    intro v hv
    obtain ⟨hvS,hvM⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨hSS0 hvS,?_⟩
    intro hv
    exact hvM (Finset.mem_inter.mpr ⟨hv,hvS⟩)
  refine ⟨M0,Finset.inter_subset_right,?_,?_,?_⟩
  · have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left : M0 ⊆ M)
      (fun v hv hn => T.effectiveWeight_nonneg B v)
    exact hs.trans hMw
  · intro v hv
    obtain ⟨j,heq,hp,hgood,hratio,hnegative⟩ := hprops v (hremain hv)
    have hvopen := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
    have hpopen := exteriorLine_open_parent T (cartesianTree_valid _) (followingExterior v) j B l r (by rwa [← heq]) hp
    exact ⟨j,heq,hpopen,hgood,hratio,hnegative⟩
  · have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun v => T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v)))
      hremain (fun v hv hn => by
      obtain ⟨j,heq,hp,hgood,hratio,hnegative⟩ := hprops v hv
      have hpB := (Finset.mem_filter.mp hp).2.1
      have hp0 : 0 ≤ T.vertexValue (followingExterior v) := by linarith [Real.exp_pos (c1*u)]
      exact mul_nonneg (T.effectiveWeight_nonneg B v) (div_nonneg (drawdown_nonneg (T.descend v).schedule) hp0))
    exact hs.trans hdebt

end
end SilverAudit.Bands
