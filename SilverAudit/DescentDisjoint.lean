-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaxMassDescent

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3200000

theorem mem_descentVertices_iff (p d q : List Bool) :
    q ∈ descentVertices p d ↔ p <+: q ∧ q <+: p++d ∧ q.length<(p++d).length := by
  classical
  constructor
  · intro hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have hj' := Finset.mem_range.mp hj
    refine ⟨List.prefix_append _ _,(List.prefix_append_right_inj p).mpr (List.take_prefix j d),?_⟩
    simp only [List.length_append,List.length_take,min_eq_left hj'.le]
    omega
  · rintro ⟨⟨e,rfl⟩,hq,hlen⟩
    have hed : e <+: d := (List.prefix_append_right_inj p).mp hq
    have he := List.prefix_iff_eq_take.mp hed
    have hel : e.length<d.length := by simpa only [List.length_append,Nat.add_lt_add_iff_left] using hlen
    apply Finset.mem_image.mpr
    exact ⟨e.length,Finset.mem_range.mpr hel,congrArg (fun w => p++w) he.symm⟩

/-- A longer starting child can lie below a descent only by crossing its
parent in the interior of that descent. -/
theorem parent_mem_descent_of_start_prefix (p d q : List Bool) (b : Bool)
    (hprefix : q++[b] <+: p++d) (hlen : p.length<(q++[b]).length) :
    q ∈ descentVertices p d := by
  have hqend : q <+: p++d := (List.prefix_append q [b]).trans hprefix
  have hpq : p <+: q := List.prefix_of_prefix_length_le (List.prefix_append p d) hqend (by
    simp only [List.length_append,List.length_singleton] at hlen
    omega)
  have hqendlen := hprefix.length_le
  apply (mem_descentVertices_iff p d q).mpr
  refine ⟨hpq,hqend,?_⟩
  simp only [List.length_append,List.length_singleton] at hqendlen
  simp only [List.length_append]
  omega

theorem descent_start_length_bound (G : List Bool → Prop) (p d q : List Bool) (b : Bool)
    (hbad : ∀ r ∈ descentVertices p d,¬G r) (hq : G q) (hprefix : q++[b] <+: p++d) :
    (q++[b]).length ≤ p.length := by
  by_contra hn
  exact hbad q (parent_mem_descent_of_start_prefix p d q b hprefix (lt_of_not_ge hn)) hq

/-- Descents starting at distinct children of good vertices have disjoint
interiors as soon as their selected vertices are all nongood. -/
theorem descent_vertices_disjoint (G : List Bool → Prop) (p q d e : List Bool) (b c : Bool)
    (hne : p++[b] ≠ q++[c]) (hp : G p) (hq : G q)
    (hbadP : ∀ r ∈ descentVertices (p++[b]) d,¬G r)
    (hbadQ : ∀ r ∈ descentVertices (q++[c]) e,¬G r) :
    Disjoint (descentVertices (p++[b]) d) (descentVertices (q++[c]) e) := by
  classical
  apply Finset.disjoint_left.mpr
  intro r hr hs
  obtain ⟨hpr,hpend,hplen⟩ := (mem_descentVertices_iff _ _ _).mp hr
  obtain ⟨hqr,hqend,hqlen⟩ := (mem_descentVertices_iff _ _ _).mp hs
  have hqp := descent_start_length_bound G _ d q c hbadP hq (hqr.trans hpend)
  have hpq := descent_start_length_bound G _ e p b hbadQ hp (hpr.trans hqend)
  exact hne ((List.prefix_of_prefix_length_le hpr hqr hpq).eq_of_length (Nat.le_antisymm hpq hqp))

/-- The final intervals are distinct as well, including the case where a
starting interval is already a threshold gap and the descent is empty. -/
theorem descent_endpoints_ne (G : List Bool → Prop) (p q d e : List Bool) (b c : Bool)
    (hne : p++[b] ≠ q++[c]) (hp : G p) (hq : G q)
    (hbadP : ∀ r ∈ descentVertices (p++[b]) d,¬G r)
    (hbadQ : ∀ r ∈ descentVertices (q++[c]) e,¬G r) :
    (p++[b])++d ≠ (q++[c])++e := by
  intro heq
  have hpr : p++[b] <+: (p++[b])++d := List.prefix_append _ _
  have hqr : q++[c] <+: (p++[b])++d := by rw [heq]; exact List.prefix_append _ _
  have hpr' : p++[b] <+: (q++[c])++e := by rw [← heq]; exact hpr
  have hqp := descent_start_length_bound G _ d q c hbadP hq hqr
  have hpq := descent_start_length_bound G _ e p b hbadQ hp hpr'
  exact hne ((List.prefix_of_prefix_length_le hpr hqr hpq).eq_of_length (Nat.le_antisymm hpq hqp))

end
end SilverAudit.Bands
