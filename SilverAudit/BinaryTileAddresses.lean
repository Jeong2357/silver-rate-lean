-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowSmoothRealization

namespace SilverAudit.Tiles
open Bands Shallow
noncomputable section
set_option maxHeartbeats 4200000

def levelWords (d : ℕ) : Finset (List Bool) := by
  classical
  exact (Finset.univ : Finset (Fin d → Bool)).image List.ofFn

theorem mem_levelWords (v : List Bool) (d : ℕ) : v ∈ levelWords d ↔ v.length=d := by
  classical
  constructor
  · intro hv
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
    exact List.length_ofFn
  · intro hv
    subst d
    exact Finset.mem_image.mpr ⟨(fun i : Fin v.length => v[i.val]),Finset.mem_univ _,List.ofFn_getElem⟩

theorem levelWords_card (d : ℕ) : (levelWords d).card=2^d := by
  classical
  rw [levelWords,Finset.card_image_of_injective _ List.ofFn_injective]
  simp

def prefixWords (d : ℕ) : Finset (List Bool) := (Finset.range (d+1)).biUnion levelWords

theorem mem_prefixWords (v : List Bool) (d : ℕ) : v ∈ prefixWords d ↔ v.length ≤ d := by
  classical
  constructor
  · intro hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    have hvlen := (mem_levelWords v i).mp hv
    have hi' := Finset.mem_range.mp hi
    omega
  · intro hv
    exact Finset.mem_biUnion.mpr ⟨v.length,Finset.mem_range.mpr (by omega),(mem_levelWords v v.length).mpr rfl⟩

/-- None denotes the exterior pivot, distinct from the interior root []. -/
def followingTarget (v : List Bool) : Option (List Bool) :=
  if h : v.all id=true then none else some (exteriorAddress v h)

theorem followingTarget_none (v : List Bool) : followingTarget v=none ↔ v.all id=true := by
  unfold followingTarget
  split_ifs <;> simp_all

theorem followingTarget_exteriorLine (p : List Bool) (j : ℕ) :
    followingTarget (exteriorLine p (j+1))=some p := by
  have hv : (exteriorLine p (j+1)).all id ≠ true := by simp [exteriorLine,List.all_append]
  rw [followingTarget,dif_neg hv,exteriorAddress_eq _ p j hv rfl]

theorem followingTarget_right_suffix (v : List Bool) (j : ℕ) :
    followingTarget (v++List.replicate j true)=followingTarget v := by
  by_cases hv : v.all id=true
  · have hright : (v++List.replicate j true).all id=true := by simp [List.all_append,hv]
    rw [(followingTarget_none _).mpr hright,(followingTarget_none _).mpr hv]
  · obtain ⟨k,hk⟩ := exteriorAddress_spec v hv
    generalize hp : exteriorAddress v hv=p at hk
    have heq : v=exteriorLine p (k+1) := hk
    have hext : v++List.replicate j true=exteriorLine p (k+j+1) := by
      rw [heq]
      simp only [exteriorLine,List.append_assoc,List.cons_append,← List.replicate_add]
    rw [hext,heq,followingTarget_exteriorLine,followingTarget_exteriorLine]

theorem followingTarget_injective_level (d : ℕ) : Set.InjOn followingTarget (↑(levelWords (d+1))) := by
  classical
  intro v hv w hw heq
  have hvl := (mem_levelWords v (d+1)).mp hv
  have hwl := (mem_levelWords w (d+1)).mp hw
  by_cases hvterm : v.all id=true
  · have hwterm : w.all id=true := (followingTarget_none w).mp (by rw [← heq]; exact (followingTarget_none v).mpr hvterm)
    have hvrep := (all_right_iff_replicate v).mp hvterm
    have hwrep := (all_right_iff_replicate w).mp hwterm
    rw [hvrep,hwrep,hvl,hwl]
  · have hwterm : w.all id ≠ true := by
      intro hwt
      exact hvterm ((followingTarget_none v).mp (by rw [heq]; exact (followingTarget_none w).mpr hwt))
    obtain ⟨j,hj⟩ := exteriorAddress_spec v hvterm
    obtain ⟨k,hk⟩ := exteriorAddress_spec w hwterm
    have hV : followingTarget v=some (exteriorAddress v hvterm) := by rw [followingTarget,dif_neg hvterm]
    have hW : followingTarget w=some (exteriorAddress w hwterm) := by rw [followingTarget,dif_neg hwterm]
    have hparent := Option.some.inj (hV.symm.trans (heq.trans hW))
    have hlenV := congrArg List.length hj
    have hlenW := congrArg List.length hk
    simp only [List.length_append,List.length_cons,List.length_replicate] at hlenV hlenW
    rw [hparent] at hlenV hj
    have hjk : j=k := by omega
    exact hj.trans (by rw [hjk]; exact hk.symm)

def targetWords (d : ℕ) : Finset (Option (List Bool)) := insert none ((prefixWords d).image some)

/-- The depth d+1 pivots pair bijectively with every pivot at depths at
most d and the single exterior pivot. -/
theorem followingTarget_image (d : ℕ) : (levelWords (d+1)).image followingTarget=targetWords d := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    by_cases hterm : v.all id=true
    · rw [(followingTarget_none v).mpr hterm]
      exact Finset.mem_insert_self _ _
    · obtain ⟨j,hj⟩ := exteriorAddress_spec v hterm
      have heq : v=exteriorLine (exteriorAddress v hterm) (j+1) := hj
      rw [heq,followingTarget_exteriorLine]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨exteriorAddress v hterm,(mem_prefixWords _ d).mpr ?_,rfl⟩
      have hlen := congrArg List.length hj
      simp only [List.length_append,List.length_cons,List.length_replicate] at hlen
      have hvlen := (mem_levelWords v (d+1)).mp hv
      omega
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine Finset.mem_image.mpr ⟨List.replicate (d+1) true,(mem_levelWords _ _).mpr (by simp),?_⟩
      exact (followingTarget_none _).mpr (by simp)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have hplen := (mem_prefixWords p d).mp hp
      refine Finset.mem_image.mpr ⟨exteriorLine p (d-p.length+1),(mem_levelWords _ _).mpr ?_,followingTarget_exteriorLine p _⟩
      rw [exteriorLine_length]
      omega

end
end SilverAudit.Tiles
