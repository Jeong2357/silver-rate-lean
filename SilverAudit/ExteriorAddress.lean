-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RightChainExterior

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

theorem all_right_iff_replicate (v : List Bool) : v.all id=true ↔ v=List.replicate v.length true := by
  induction v with
  | nil => simp
  | cons b v ih => cases b <;> simp [List.all_cons,List.replicate_succ,ih]

/-- A nonterminal interval has a following pivot: ascend through its
trailing right edges and then through its last left edge. -/
theorem exterior_address_exists (v : List Bool) (hv : v.all id ≠ true) :
    ∃ p : List Bool,∃ j : ℕ,v=p++false::List.replicate j true := by
  induction v with
  | nil => simp at hv
  | cons b v ih =>
    by_cases htail : v.all id=true
    · have hvright := (all_right_iff_replicate v).mp htail
      have hb : b=false := by
        cases b
        · rfl
        · exfalso
          apply hv
          simp [htail]
      subst b
      exact ⟨[],v.length,by simpa only [List.nil_append] using congrArg (List.cons false) hvright⟩
    · obtain ⟨p,j,hp⟩ := ih htail
      exact ⟨b::p,j,by simp only [List.cons_append,hp]⟩

theorem exterior_address_unique (p q : List Bool) (j k : ℕ)
    (h : p++false::List.replicate j true=q++false::List.replicate k true) : p=q ∧ j=k := by
  have hreverse := congrArg List.reverse h
  have hidx := congrArg (List.idxOf false) hreverse
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate] at hidx
  have hj : false ∉ List.replicate j true := by simp
  have hk : false ∉ List.replicate k true := by simp
  have hflat : List.replicate j true++[false]++p.reverse=List.replicate k true++[false]++q.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc] using hreverse
  have hindex := congrArg (List.idxOf false) hflat
  simp only [List.append_assoc,List.singleton_append,List.idxOf_append_of_notMem hj,List.idxOf_append_of_notMem hk,
    List.length_replicate,List.idxOf_cons_self,Nat.add_zero] at hindex
  have hjk : j=k := hindex
  subst k
  exact ⟨List.append_cancel_right h,rfl⟩

def exteriorAddress (v : List Bool) (hv : v.all id ≠ true) : List Bool := (exterior_address_exists v hv).choose

theorem exteriorAddress_spec (v : List Bool) (hv : v.all id ≠ true) :
    ∃ j : ℕ,v=exteriorAddress v hv++false::List.replicate j true :=
  (exterior_address_exists v hv).choose_spec

theorem exteriorAddress_eq (v p : List Bool) (j : ℕ) (hv : v.all id ≠ true)
    (h : v=p++false::List.replicate j true) : exteriorAddress v hv=p := by
  obtain ⟨k,hk⟩ := exteriorAddress_spec v hv
  exact (exterior_address_unique _ _ _ _ (hk.symm.trans h)).1

end
end SilverAudit.Bands
