-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningActualValue

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 5800000

def forestChildren (U : Finset (List Bool)) (p : List Bool) : Finset (List Bool) :=
  ({p++[false],p++[true]} : Finset (List Bool)).filter (fun v => v ∈ U)
def forestRoots (U : Finset (List Bool)) : Finset (List Bool) := U.filter (fun v => v=[] ∨ v.dropLast ∉ U)
def forestNonroots (U : Finset (List Bool)) : Finset (List Bool) := U.filter (fun v => v ≠ [] ∧ v.dropLast ∈ U)
def forestEdges (U : Finset (List Bool)) : Finset (List Bool × List Bool) :=
  (forestNonroots U).image (fun v => (v.dropLast,v))

theorem two_children_iff (p v : List Bool) :
    v ∈ ({p++[false],p++[true]} : Finset (List Bool)) ↔ v ≠ [] ∧ v.dropLast=p := by
  constructor
  · intro hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · have heq := Finset.mem_singleton.mp hv
      subst v
      simp
  · intro ⟨hv,hp⟩
    have heq : p++[v.getLast hv]=v := by rw [← hp]; exact List.dropLast_append_getLast hv
    cases hb : v.getLast hv with
    | false =>
      rw [hb] at heq
      exact Finset.mem_insert.mpr (Or.inl heq.symm)
    | true =>
      rw [hb] at heq
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq.symm))

theorem forestChildren_fiber (U : Finset (List Bool)) (p : List Bool) (hp : p ∈ U) :
    forestChildren U p=(forestNonroots U).filter (fun v => v.dropLast=p) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hchild,hvU⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvne,hparent⟩ := (two_children_iff p v).mp hchild
    have hparentU : v.dropLast ∈ U := by rw [hparent]; exact hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvU,hvne,hparentU⟩,hparent⟩
  · intro hv
    obtain ⟨hvN,hparent⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvU,hvne,hparentU⟩ := Finset.mem_filter.mp hvN
    exact Finset.mem_filter.mpr ⟨(two_children_iff p v).mpr ⟨hvne,hparent⟩,hvU⟩

/-- Every nonroot has exactly one actual parent; this reindexes the
double child sum without any overlap or missing component root. -/
theorem forest_child_sum (U : Finset (List Bool)) (weight value : List Bool → ℝ) :
    (∑ p ∈ U,weight p*(∑ v ∈ forestChildren U p,value v))=
      ∑ v ∈ forestNonroots U,weight v.dropLast*value v := by
  classical
  calc
    _ = ∑ p ∈ U,∑ v ∈ (forestNonroots U).filter (fun v => v.dropLast=p),weight v.dropLast*value v := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [forestChildren_fiber U p hp,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [(Finset.mem_filter.mp hv).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun v hv => (Finset.mem_filter.mp hv).2.2) (fun v => weight v.dropLast*value v)

theorem forest_partition (U : Finset (List Bool)) :
    Disjoint (forestRoots U) (forestNonroots U) ∧ forestRoots U∪forestNonroots U=U := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hr hn
    obtain ⟨hv,hr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hv',hne,hparent⟩ := Finset.mem_filter.mp hn
    rcases hr with rfl | hr
    · exact hne rfl
    · exact hr hparent
  · ext v
    simp only [forestRoots,forestNonroots,Finset.mem_union,Finset.mem_filter]
    tauto

theorem forest_edge_sum (U : Finset (List Bool)) (f : List Bool → List Bool → ℝ) :
    (∑ e ∈ forestEdges U,f e.1 e.2)=∑ v ∈ forestNonroots U,f v.dropLast v := by
  classical
  rw [forestEdges,Finset.sum_image (fun a ha b hb hab => congrArg Prod.snd hab)]

/-- Literal finite forest form of the marked Bellman inequality. -/
theorem finite_forest_bellman (U : Finset (List Bool)) (reward weight value : List Bool → ℝ)
    (hw : ∀ p ∈ U,0 ≤ weight p)
    (hb : ∀ p ∈ U,reward p ≤ value p-∑ v ∈ forestChildren U p,value v) :
    (∑ p ∈ U,weight p*reward p) ≤ (∑ p ∈ forestRoots U,weight p*value p)-
      ∑ e ∈ forestEdges U,(weight e.1-weight e.2)*value e.2 := by
  classical
  have hpoint := Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hb p hp) (hw p hp))
  have haccount : (∑ p ∈ U,weight p*(value p-∑ v ∈ forestChildren U p,value v))=
      (∑ p ∈ U,weight p*value p)-(∑ v ∈ forestNonroots U,weight v.dropLast*value v) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,forest_child_sum]
  rw [haccount] at hpoint
  obtain ⟨hdisj,hunion⟩ := forest_partition U
  have htotal : (∑ p ∈ U,weight p*value p)=
      (∑ p ∈ forestRoots U,weight p*value p)+(∑ p ∈ forestNonroots U,weight p*value p) := by
    rw [← Finset.sum_union hdisj,hunion]
  rw [htotal] at hpoint
  rw [forest_edge_sum U (fun p v => (weight p-weight v)*value v)]
  simp only [sub_mul,Finset.sum_sub_distrib]
  linarith only [hpoint]

end
end SilverAudit.Transport
