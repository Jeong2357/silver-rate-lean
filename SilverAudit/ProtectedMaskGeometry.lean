-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ProtectedForestCones
import SilverAudit.LogisticRemainderDecay

namespace SilverAudit.Transport
open Bands Tiles Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 9000000

theorem tile_depth_radius (L κ : ℝ) (hL : 0<L) (hκ : 0<κ) :
    ∀ᶠ u : ℝ in atTop,2*L*((tileDepth u:ℝ)+2)<κ*Real.log u := by
  have htwo : Tendsto (fun u : ℝ => (2:ℝ)/Real.log u) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun u : ℝ => ((tileDepth u:ℝ)+2)/Real.log u) atTop (nhds 0) := by
    have heq : (fun u : ℝ => (tileDepth u:ℝ)/Real.log u+2/Real.log u)=
        fun u => ((tileDepth u:ℝ)+2)/Real.log u := by funext u; ring
    simpa only [heq,add_zero] using tileDepth_sublog.add htwo
  filter_upwards [hlim.eventually_lt_const (show 0<κ/(2*L) from div_pos hκ (by positivity)),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with u hu hlog
  have hh := (div_lt_div_iff₀ hlog (by positivity : 0<2*L)).mp hu
  nlinarith only [hh]

/-- Positive actual logistic weights protect the complete depth-(d+2)
descendant cone and all required ancestors inside the original good band. -/
theorem positive_mask_protected : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u κ0 κ1 ell s : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 2*Real.log Silver.rho+2 ≤ L → 0 ≤ ell →
    (∀ v ∈ A,T.IsJointGood v B Λ η) →
    2*L*((tileDepth u:ℝ)+2)<κ0*Real.log u →
    let V := T.effectiveOpenBand B l r
    let Bad := transportExcluded T A B Λ η l r L
    let H := logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s
    ∀ v ∈ V,0<H v → v ∈ A ∧
      ∀ a : List Bool,a.length ≤ tileDepth u+2 →
        v++a ∈ V\Bad ∧ T.IsJointGood (v++a) B Λ η ∧
        ∀ j : ℕ,j ≤ tileDepth u+2 → j ≤ (v++a).length ∧
          ancestorPath (v++a) j ∈ V\Bad ∧ T.IsJointGood (ancestorPath (v++a) j) B Λ η := by
  obtain ⟨δ,hδ,hsteps⟩ := outside_transport_distance_steps
  refine ⟨δ,hδ,?_⟩
  intro T A B Λ η l r L u κ0 κ1 ell s hT hB hΛ hη hηδ hL hell hA hradius
  dsimp only
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let distance := bandDistance T V Bad B
  let H := logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s
  have hL0 : 0<L := by linarith only [hL,Silver.log_rho_positive]
  have hzero : ∀ v ∈ Bad,distance v=0 := fun v hv => bandDistance_bad T V Bad B v hv
  have hlocal := hsteps T A B Λ η l r L hT hB hΛ hη hηδ hL hA
  have hdown : ∀ v ∈ V\Bad,∀ b : Bool,v++[b] ∈ V ∧ distance v-L ≤ distance (v++[b]) :=
    fun v hv => (hlocal v hv).2.2.2
  have hup : ∀ v ∈ V\Bad,v ≠ [] ∧ v.dropLast ∈ V ∧ distance v-L ≤ distance v.dropLast :=
    fun v hv => ⟨(hlocal v hv).1,(hlocal v hv).2.1,(hlocal v hv).2.2.1⟩
  intro v hv hHv
  have hvDist := logisticTransportMask_positive T A B Λ η l r L u κ0 κ1 ell s hell v hHv
  have hvPositive : 0<distance v := by
    have hh : 0 ≤ 2*L*((tileDepth u:ℝ)+2) := by positivity
    change κ0*Real.log u<distance v at hvDist
    linarith only [hh,hradius,hvDist]
  have hvNot : v ∉ Bad := fun h => by rw [hzero v h] at hvPositive; exact (lt_irrefl 0) hvPositive
  refine ⟨outside_transport_selected T A B Λ η l r L v (Finset.mem_sdiff.mpr ⟨hv,hvNot⟩),?_⟩
  intro a ha
  have hlen : L*a.length ≤ L*((tileDepth u:ℝ)+2) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hL0.le
  have hdescRadius : L*a.length<distance v := by
    have hh : 0 ≤ L*((tileDepth u:ℝ)+2) := by positivity
    change κ0*Real.log u<distance v at hvDist
    nlinarith only [hlen,hradius,hvDist,hh]
  obtain ⟨hdesc,hdescDist⟩ := descendant_distance_protection V Bad distance L hL0.le hzero hdown v a hv hdescRadius
  have hdescGood := outside_transport_good T A B Λ η l r L hA (v++a) hdesc
  refine ⟨hdesc,hdescGood,?_⟩
  intro j hj
  have hjlen : L*j ≤ L*((tileDepth u:ℝ)+2) := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hL0.le
  have hancestorRadius : L*j<distance (v++a) := by
    change κ0*Real.log u<distance v at hvDist
    nlinarith only [hjlen,hlen,hdescDist,hradius,hvDist]
  obtain ⟨hm,hj',hd⟩ := ancestor_distance_protection V Bad distance L hL0.le hzero hup
    (v++a) j (Finset.mem_sdiff.mp hdesc).1 hancestorRadius
  exact ⟨hj',hm,outside_transport_good T A B Λ η l r L hA _ hm⟩

end
end SilverAudit.Transport
