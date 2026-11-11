-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodPathWeightPrecision
import SilverAudit.ScoreCoefficientBounds

namespace SilverAudit.Transport
open Bands Tiles
open scoped Classical
noncomputable section
set_option maxHeartbeats 10000000

def selectedDescendants (R : Finset (List Bool)) (d : ℕ) : Finset (List Bool) :=
  R.biUnion (fun v => (prefixWords d).image (fun a => v++a))

theorem selectedDescendants_mem (R : Finset (List Bool)) (d : ℕ) (v : List Bool)
    (hv : v ∈ R) (a : List Bool) (ha : a.length ≤ d) : v++a ∈ selectedDescendants R d :=
  Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨a,(mem_prefixWords a d).mpr ha,rfl⟩⟩

theorem selectedDescendants_roots (R : Finset (List Bool)) (d : ℕ) : R ⊆ selectedDescendants R d := by
  intro v hv
  simpa only [List.append_nil] using selectedDescendants_mem R d v hv [] (by simp)

/-- Fixed-depth append is injective and all omitted ancestor contributions
have zero mask. This is the exact finite reindexing used by band-final. -/
theorem descendant_level_reindex (R I : Finset (List Bool)) (j : ℕ) (w H f : List Bool → ℝ)
    (hCover : ∀ v ∈ R,∀ a ∈ levelWords j,v++a ∈ I)
    (hLength : ∀ b ∈ I,j ≤ b.length)
    (hSupport : ∀ b ∈ I,0<H (ancestorPath b j) → ancestorPath b j ∈ R)
    (hH : ∀ b ∈ I,0 ≤ H (ancestorPath b j)) :
    (∑ v ∈ R,w v*H v*(∑ a ∈ levelWords j,f (v++a)))=
      ∑ b ∈ I,w (ancestorPath b j)*H (ancestorPath b j)*f b := by
  let P := R.product (levelWords j)
  let S := P.image (fun p => p.1++p.2)
  have hinj : Set.InjOn (fun p : List Bool × List Bool => p.1++p.2) (↑P : Set (List Bool × List Bool)) := by
    intro p hp q hq heq
    have hpLen := (mem_levelWords p.2 j).mp (Finset.mem_product.mp hp).2
    have hqLen := (mem_levelWords q.2 j).mp (Finset.mem_product.mp hq).2
    obtain ⟨h1,h2⟩ := append_fixed_suffix_length_injective p.1 q.1 p.2 q.2 j hpLen hqLen heq
    exact Prod.ext h1 h2
  have hSI : S ⊆ I := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    exact hCover p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  have hImage : (∑ b ∈ S,w (ancestorPath b j)*H (ancestorPath b j)*f b)=
      ∑ p ∈ P,w p.1*H p.1*f (p.1++p.2) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have hlen := (mem_levelWords p.2 j).mp (Finset.mem_product.mp hp).2
    have hanc : ancestorPath (p.1++p.2) j=p.1 := by rw [← hlen]; exact ancestorPath_append _ _
    rw [hanc]
  have hProduct : (∑ p ∈ P,w p.1*H p.1*f (p.1++p.2))=
      ∑ v ∈ R,w v*H v*(∑ a ∈ levelWords j,f (v++a)) := by
    calc
      _ = ∑ v ∈ R,∑ a ∈ levelWords j,w v*H v*f (v++a) := Finset.sum_product R (levelWords j) _
      _ = _ := by simp_rw [Finset.mul_sum]
  have hExtend : (∑ b ∈ S,w (ancestorPath b j)*H (ancestorPath b j)*f b)=
      ∑ b ∈ I,w (ancestorPath b j)*H (ancestorPath b j)*f b := by
    apply Finset.sum_subset hSI
    intro b hb hbS
    by_cases hp : 0<H (ancestorPath b j)
    · have hroot := hSupport b hb hp
      have hsuffix := (mem_levelWords (b.drop (b.length-j)) j).mpr (ancestor_suffix_length b j (hLength b hb))
      exact False.elim (hbS (Finset.mem_image.mpr
        ⟨(ancestorPath b j,b.drop (b.length-j)),Finset.mem_product.mpr ⟨hroot,hsuffix⟩,ancestorPath_decompose b j⟩))
    · have hz : H (ancestorPath b j)=0 := le_antisymm (le_of_not_gt hp) (hH b hb)
      simp only [hz,mul_zero,zero_mul]
  exact (hImage.trans hProduct).symm.trans hExtend

theorem weighted_levels_reindex (R I : Finset (List Bool)) (D : Finset ℕ)
    (depth : ℕ → ℕ) (coeff : ℕ → ℝ) (w H f : List Bool → ℝ)
    (hCover : ∀ i ∈ D,∀ v ∈ R,∀ a ∈ levelWords (depth i),v++a ∈ I)
    (hLength : ∀ i ∈ D,∀ b ∈ I,depth i ≤ b.length)
    (hSupport : ∀ i ∈ D,∀ b ∈ I,0<H (ancestorPath b (depth i)) → ancestorPath b (depth i) ∈ R)
    (hH : ∀ i ∈ D,∀ b ∈ I,0 ≤ H (ancestorPath b (depth i))) :
    (∑ v ∈ R,w v*H v*(∑ i ∈ D,coeff i*(∑ a ∈ levelWords (depth i),f (v++a))))=
      ∑ b ∈ I,(∑ i ∈ D,coeff i*w (ancestorPath b (depth i))*H (ancestorPath b (depth i)))*f b := by
  have hfirst : (∑ v ∈ R,w v*H v*(∑ i ∈ D,coeff i*(∑ a ∈ levelWords (depth i),f (v++a))))=
      ∑ i ∈ D,coeff i*(∑ v ∈ R,w v*H v*(∑ a ∈ levelWords (depth i),f (v++a))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [hfirst]
  have hEach : ∀ i ∈ D,(∑ v ∈ R,w v*H v*(∑ a ∈ levelWords (depth i),f (v++a)))=
      ∑ b ∈ I,w (ancestorPath b (depth i))*H (ancestorPath b (depth i))*f b :=
    fun i hi => descendant_level_reindex R I (depth i) w H f (hCover i hi) (hLength i hi) (hSupport i hi) (hH i hi)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hEach i hi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

end
end SilverAudit.Transport
