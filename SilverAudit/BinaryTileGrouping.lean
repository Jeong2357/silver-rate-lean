-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BinaryTileProducts

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 3800000

theorem levelWords_add (d e : ℕ) : levelWords (d+e)=
    (levelWords d).biUnion (fun a => (levelWords e).image (fun b => a++b)) := by
  classical
  apply Finset.ext
  intro v
  constructor
  · intro hv
    have hlen := (mem_levelWords v (d+e)).mp hv
    have ha : v.take d ∈ levelWords d := (mem_levelWords _ _).mpr (by
      rw [List.length_take]
      exact min_eq_left (by omega))
    have hb : v.drop d ∈ levelWords e := (mem_levelWords _ _).mpr (by rw [List.length_drop]; omega)
    exact Finset.mem_biUnion.mpr ⟨v.take d,ha,Finset.mem_image.mpr ⟨v.drop d,hb,List.take_append_drop _ _⟩⟩
  · intro hv
    obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_levelWords _ _).mpr (by rw [List.length_append,(mem_levelWords a d).mp ha,(mem_levelWords b e).mp hb])

theorem level_slices_disjoint (d e : ℕ) : Set.PairwiseDisjoint (↑(levelWords d))
    (fun a => (levelWords e).image (fun b => a++b)) := by
  classical
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro v hva hvb
  obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp hva
  obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp hvb
  have heq := congrArg (fun w : List Bool => w.take d) (hxv.trans hyv.symm)
  have hta : (a++x).take d=a := List.take_left' ((mem_levelWords a d).mp ha)
  have htb : (b++y).take d=b := List.take_left' ((mem_levelWords b d).mp hb)
  exact hne (by rwa [hta,htb] at heq)

/-- Every depth d+e address has one and only one depth d tile prefix. -/
theorem sum_levelWords_add {α : Type*} [AddCommMonoid α] (d e : ℕ) (f : List Bool → α) :
    (∑ v ∈ levelWords (d+e),f v)=∑ a ∈ levelWords d,∑ b ∈ levelWords e,f (a++b) := by
  classical
  rw [levelWords_add,Finset.sum_biUnion (level_slices_disjoint d e)]
  apply Finset.sum_congr rfl
  intro a ha
  exact Finset.sum_image (fun b hb c hc heq => List.append_cancel_left heq)

theorem prod_levelWords_add {α : Type*} [CommMonoid α] (d e : ℕ) (f : List Bool → α) :
    (∏ v ∈ levelWords (d+e),f v)=∏ a ∈ levelWords d,∏ b ∈ levelWords e,f (a++b) := by
  classical
  rw [levelWords_add,Finset.prod_biUnion (level_slices_disjoint d e)]
  apply Finset.prod_congr rfl
  intro a ha
  exact Finset.prod_image (fun b hb c hc heq => List.append_cancel_left heq)

def tileBits : Fin 8 → List Bool :=
  ![[false,false,false],[false,false,true],[false,true,false],[false,true,true],
    [true,false,false],[true,false,true],[true,true,false],[true,true,true]]

theorem tileBits_length : ∀ i : Fin 8,(tileBits i).length=3 := by decide +kernel
theorem tileBits_injective : Function.Injective tileBits := by decide +kernel

theorem levelWords_three : (Finset.univ : Finset (Fin 8)).image tileBits=levelWords 3 := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_levelWords _ _).mpr (tileBits_length i)
  · rw [Finset.card_image_of_injective _ tileBits_injective,Finset.card_univ,Fintype.card_fin,levelWords_card]
    norm_num

def tileTargets (a : List Bool) : Fin 8 → Option (List Bool) :=
  ![some (a++[false,false]),some (a++[false]),some (a++[false,true]),some a,
    some (a++[true,false]),some (a++[true]),some (a++[true,true]),followingTarget a]

/-- The eight chronological phases of one complete tile have exactly
the source pivot order LL,L,LR,root,RL,R,RR,following exterior. -/
theorem followingTarget_tileBits (a : List Bool) (i : Fin 8) :
    followingTarget (a++tileBits i)=tileTargets a i := by
  fin_cases i
  · change followingTarget (a++[false,false,false])=some (a++[false,false])
    simpa only [exteriorLine,List.replicate_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using followingTarget_exteriorLine (a++[false,false]) 0
  · change followingTarget (a++[false,false,true])=some (a++[false])
    simpa only [exteriorLine,List.replicate_succ,List.replicate_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using followingTarget_exteriorLine (a++[false]) 1
  · change followingTarget (a++[false,true,false])=some (a++[false,true])
    simpa only [exteriorLine,List.replicate_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using followingTarget_exteriorLine (a++[false,true]) 0
  · change followingTarget (a++[false,true,true])=some a
    simpa only [exteriorLine,List.replicate_succ,List.replicate_zero] using followingTarget_exteriorLine a 2
  · change followingTarget (a++[true,false,false])=some (a++[true,false])
    simpa only [exteriorLine,List.replicate_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using followingTarget_exteriorLine (a++[true,false]) 0
  · change followingTarget (a++[true,false,true])=some (a++[true])
    simpa only [exteriorLine,List.replicate_succ,List.replicate_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using followingTarget_exteriorLine (a++[true]) 1
  · change followingTarget (a++[true,true,false])=some (a++[true,true])
    simpa only [exteriorLine,List.replicate_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using followingTarget_exteriorLine (a++[true,true]) 0
  · change followingTarget (a++[true,true,true])=followingTarget a
    simpa only [List.replicate_succ,List.replicate_zero] using followingTarget_right_suffix a 3

end
end SilverAudit.Tiles
