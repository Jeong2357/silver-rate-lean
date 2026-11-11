-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExponentialCollarVolume

namespace SilverAudit.Transport
open Bands SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

def bandDistance (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ) (v : List Bool) : ℝ :=
  if hv : v ∈ V then bandForestDistance T V Bad B ⟨v,hv⟩ else 0

theorem bandDistance_subtype (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ) (v : V) :
    bandDistance T V Bad B v.val=bandForestDistance T V Bad B v := by
  simp only [bandDistance,dif_pos v.property]

theorem bandDistance_nonneg (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ) (v : List Bool) :
    0 ≤ bandDistance T V Bad B v := by
  unfold bandDistance
  split_ifs
  · exact bandForestDistance_nonneg _ _ _ _ _
  · exact le_rfl

theorem bandDistance_bad (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ)
    (v : List Bool) (hv : v ∈ Bad) : bandDistance T V Bad B v=0 := by
  unfold bandDistance
  split_ifs with h
  · exact bandForestDistance_bad _ _ _ _ _ hv
  · rfl

/-- The exponential collar-volume estimate on the literal finite band forest,
with all metric, degree and good-edge inputs proved from the actual data. -/
theorem band_collar_volume : ∃ δ C0 : ℝ,0<δ ∧ 0<C0 ∧
    ∀ (T : ScheduleTree) (V Bad : Finset (List Bool)) (B Λ η τ : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ τ → Bad ⊆ V → forestRoots V ⊆ Bad →
    (∀ v ∈ V,B<T.vertexValue v) → (∀ v ∈ V\Bad,T.IsGood v B Λ η) →
    (∑ v ∈ collarSet V (bandDistance T V Bad B) τ,T.effectiveWeight B v) ≤
      16*Real.exp (C0*τ)*(∑ b ∈ Bad,T.effectiveWeight B b) := by
  obtain ⟨δ,hδ,hconstants⟩ := good_forest_edge_constants
  let ω := Real.log Silver.rho
  let ell := ω/2
  let C0 := Silver.nu+Real.log 4/ell
  have hell : 0<ell := div_pos Silver.log_rho_positive (by norm_num)
  have hC0 : 0<C0 := add_pos Silver.nu_positive (div_pos (Real.log_pos (by norm_num)) hell)
  refine ⟨δ,C0,hδ,hC0,?_⟩
  intro T V Bad B Λ η τ hB hΛ hη hηδ hτ hBad hroots helig hgood
  let G := bandForestGraph V
  let BadV := bandBadVertices V Bad
  let z : V → ℝ := fun v => Real.log (T.vertexValue v.val-B)
  have hexp : ∀ v : V,Real.exp (Silver.nu*z v)=T.effectiveWeight B v.val :=
    fun v => T.exp_effectiveWeight B v.val (helig v.val v.property)
  have hlength : ∀ p v : V,p.val ≠ [] → p.val.dropLast=v.val →
      p.val ∉ Bad → v.val ∉ Bad → ell ≤ |z p-z v| := by
    intro p v hpne hpval hpBad hvBad
    let b := p.val.getLast hpne
    have heq : v.val++[b]=p.val := by
      rw [← hpval]
      exact List.dropLast_append_getLast hpne
    have hpG := hgood p.val (Finset.mem_sdiff.mpr ⟨p.property,hpBad⟩)
    have hvG := hgood v.val (Finset.mem_sdiff.mpr ⟨v.property,hvBad⟩)
    have hbound := (hconstants T v.val b B Λ η hB hΛ hη hηδ hvG (by rwa [heq])).1
    rw [heq] at hbound
    change ell ≤ Real.log (T.vertexValue v.val-B)-Real.log (T.vertexValue p.val-B) at hbound
    exact hbound.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hgoodEdge : ∀ v t : V,G.Adj v t → v ∉ BadV → t ∉ BadV → ell ≤ |z v-z t| := by
    intro v t hadj hv ht
    have hvBad : v.val ∉ Bad := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have htBad : t.val ∉ Bad := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rcases hadj with h | h
    · exact hlength v t h.1 h.2 hvBad htBad
    · rw [abs_sub_comm]
      exact hlength t v h.1 h.2 htBad hvBad
  have hvolume := graph_collar_volume_exponential G BadV z Silver.nu ell τ Silver.nu_positive.le hell hτ
    (bandForestGraph_degree V) hgoodEdge (band_bad_reachable V Bad hroots)
  simp_rw [hexp] at hvolume
  have hleft : (∑ v ∈ Finset.univ.filter (fun v : V => graphBadDistance G BadV z v ≤ τ),T.effectiveWeight B v.val)=
      ∑ v ∈ collarSet V (bandDistance T V Bad B) τ,T.effectiveWeight B v := by
    simp only [Finset.sum_filter]
    change (∑ v : V,if bandForestDistance T V Bad B v ≤ τ then T.effectiveWeight B v.val else 0)=_
    simp_rw [← bandDistance_subtype T V Bad B]
    rw [Finset.sum_coe_sort V (fun v => if bandDistance T V Bad B v ≤ τ then T.effectiveWeight B v else 0)]
    rw [collarSet,Finset.sum_filter]
  have hright : (∑ b ∈ BadV,T.effectiveWeight B b.val)=∑ b ∈ Bad,T.effectiveWeight B b := by
    change (∑ b ∈ bandBadVertices V Bad,T.effectiveWeight B b.val)=_
    rw [bandBadVertices,Finset.sum_filter,
      Finset.sum_coe_sort V (fun b => if b ∈ Bad then T.effectiveWeight B b else 0),← Finset.sum_filter]
    have heq : V.filter (fun v => v ∈ Bad)=Bad := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hBad h,h⟩⟩
    rw [heq]
  rw [hleft,hright] at hvolume
  exact hvolume

end
end SilverAudit.Transport
