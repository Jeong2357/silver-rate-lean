-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportGoodNeighbors

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 7500000

def ancestorPath (v : List Bool) : ℕ → List Bool
  | 0 => v
  | j+1 => ancestorPath v.dropLast j

/-- A radius larger than the depth times the fixed edge width protects
every literal descendant, including existence of all those descendants. -/
theorem descendant_distance_protection (V Bad : Finset (List Bool)) (distance : List Bool → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hzero : ∀ v ∈ Bad,distance v=0)
    (hstep : ∀ v ∈ V\Bad,∀ b : Bool,v++[b] ∈ V ∧ distance v-L ≤ distance (v++[b]))
    (v a : List Bool) (hv : v ∈ V) (hradius : L*a.length<distance v) :
    v++a ∈ V\Bad ∧ distance v-L*a.length ≤ distance (v++a) := by
  induction a generalizing v with
  | nil =>
    have hpos : 0<distance v := by simpa only [List.length_nil,Nat.cast_zero,mul_zero] using hradius
    have hnot : v ∉ Bad := fun h => by rw [hzero v h] at hpos; exact (lt_irrefl 0) hpos
    simpa only [List.append_nil,List.length_nil,Nat.cast_zero,mul_zero,sub_zero] using
      (And.intro (Finset.mem_sdiff.mpr ⟨hv,hnot⟩) (le_refl (distance v)))
  | cons b a ih =>
    have hlen : (↑(b::a).length : ℝ)=(a.length:ℝ)+1 := by simp
    have hpos : 0<distance v := lt_of_le_of_lt (mul_nonneg hL (Nat.cast_nonneg _)) hradius
    have hnot : v ∉ Bad := fun h => by rw [hzero v h] at hpos; exact (lt_irrefl 0) hpos
    obtain ⟨hcV,hcDist⟩ := hstep v (Finset.mem_sdiff.mpr ⟨hv,hnot⟩) b
    have hcRadius : L*a.length<distance (v++[b]) := by
      rw [hlen] at hradius
      nlinarith only [hradius,hcDist]
    obtain ⟨hm,hd⟩ := ih (v++[b]) hcV hcRadius
    refine ⟨by simpa only [List.append_assoc,List.singleton_append] using hm,?_⟩
    rw [hlen]
    have heq : (v++[b])++a=v++(b::a) := by simp only [List.append_assoc,List.singleton_append]
    rw [heq] at hd
    nlinarith only [hd,hcDist]

/-- The corresponding upward protection includes the actual number of
available ancestors, so no totalized missing-parent value is used. -/
theorem ancestor_distance_protection (V Bad : Finset (List Bool)) (distance : List Bool → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hzero : ∀ v ∈ Bad,distance v=0)
    (hstep : ∀ v ∈ V\Bad,v ≠ [] ∧ v.dropLast ∈ V ∧ distance v-L ≤ distance v.dropLast)
    (v : List Bool) (j : ℕ) (hv : v ∈ V) (hradius : L*j<distance v) :
    ancestorPath v j ∈ V\Bad ∧ j ≤ v.length ∧ distance v-L*j ≤ distance (ancestorPath v j) := by
  induction j generalizing v with
  | zero =>
    have hpos : 0<distance v := by simpa only [Nat.cast_zero,mul_zero] using hradius
    have hnot : v ∉ Bad := fun h => by rw [hzero v h] at hpos; exact (lt_irrefl 0) hpos
    exact ⟨Finset.mem_sdiff.mpr ⟨hv,hnot⟩,Nat.zero_le _,by simp only [ancestorPath,Nat.cast_zero,mul_zero,sub_zero,le_refl]⟩
  | succ j ih =>
    have hpos : 0<distance v := lt_of_le_of_lt (mul_nonneg hL (Nat.cast_nonneg _)) hradius
    have hnot : v ∉ Bad := fun h => by rw [hzero v h] at hpos; exact (lt_irrefl 0) hpos
    obtain ⟨hvne,hpV,hpDist⟩ := hstep v (Finset.mem_sdiff.mpr ⟨hv,hnot⟩)
    have hpRadius : L*j<distance v.dropLast := by
      push_cast at hradius
      nlinarith only [hradius,hpDist]
    obtain ⟨hm,hj,hd⟩ := ih v.dropLast hpV hpRadius
    refine ⟨hm,?_,?_⟩
    · simp only [List.length_dropLast] at hj
      have hh := List.length_pos_iff.mpr hvne
      omega
    · simp only [ancestorPath,Nat.cast_add,Nat.cast_one]
      nlinarith only [hd,hpDist]

end
end SilverAudit.Transport
