-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcLocalScaling
import SilverAudit.ArcTrace

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

structure LocalWitness (ε : ℝ) (n : ℕ) (steps : Fin n → ℝ) (b D X₀ W₀ W c : ℝ) where
  rows : List (Plane × ℝ)
  offsets : ∀ r ∈ rows, 0 ≤ r.2
  data : Trajectory.Data Plane (n+1)
  schedule : data.steps=Fin.snoc steps b
  initial : data.x 0=vec 1 0
  supported : ∀ i, Moreau.Supports (Moreau.planeEpigraph rows offsets) (data.z i) (data.d i) (data.g i)
  smoothValues : ∀ i, Moreau.gradient (Moreau.planeEpigraph rows offsets) (data.x i)=data.g i ∧
    Moreau.envelope (Moreau.planeEpigraph rows offsets) (data.x i)=data.d i+‖data.g i‖^2/2
  queryRegion : ∀ i : Fin (n+1), 0 ≤ (data.z i.castSucc) 0 ∧ (data.z i.castSucc) 1 ≤ W₀/D
  zeroRegion : ∀ x : Plane, x 0 ≤ 0 → 0 ≤ x 1 → Moreau.planeMaximum rows x=0
  horizontal : ∃ φ : ℝ → ℝ, ConvexOn ℝ univ φ ∧ (∀ x, 0 ≤ φ x) ∧
    (∀ x : Plane, φ (x 0) ≤ Moreau.planeMaximum rows x) ∧
    (∀ x : Plane, W₀/D ≤ x 1 → Moreau.planeMaximum rows x=φ (x 0))
  checkpoint : (data.x (Fin.last (n+1))) 1=W₀/D+(b-1)/D
  special : W ≤ (b-1)*ε^2 → D=X₀+(b-1)*ε →
    (data.x (Fin.last (n+1))) 0=0 ∧
    (∀ i : Fin (n+1), -(W-W₀)/D ≤ (data.z i.castSucc) 1) ∧
    (∀ y : ℝ, -(W-W₀)/D ≤ y → Moreau.planeMaximum rows (vec 0 y)=0) ∧
    ∀ i : Fin (n+1),
      D⁻¹*max ((data.z i.castSucc) 0-(b-1)*ε/D) 0 ≤ Moreau.planeMaximum rows (data.z i.castSucc) ∧
      0 ≤ (data.g i.castSucc) 0 ∧ (data.g i.castSucc) 0 ≤ c/D

theorem build_local_witness (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (hg : Geometry ε P)
    (n : ℕ) (steps : Fin n → ℝ) (b : ℝ) (R : Fin (n+1) → Plane)
    (hR : ∀ i, R i ∈ P.domain) (hend : R (Fin.last n)=P.point (terminalAngle ε))
    (hupdate : ∀ i : Fin n, R i.succ=R i.castSucc-steps i • arcProject ε hε P (R i.castSucc))
    (hne : R 0 ≠ 0) (horder : ∀ i, 0 ≤ (R i-arcProject ε hε P (R i)) 0 ∧
      0 ≤ (R i-arcProject ε hε P (R i)) 1)
    (W : ℝ) (hW : 0 < W) (hheight : ∀ i, (R i) 1 ≤ W)
    (D : ℝ) (hcost : (R 0) 0+(R 0) 1/ε ≤ D) :
    Nonempty (LocalWitness ε n steps b D ((R 0) 0) ((R 0) 1) W (P.r 0)) := by
  have hbase := initial_cost_positive ε hε (R 0) (hR 0).1 (hR 0).2.1 hne
  have hD : 0 < D := hbase.trans_le hcost
  let σ := D⁻¹
  let Z := localShift D (R 0)
  let v := fun i => arcProject ε hε P (R i)
  have hσ : 0 ≤ σ := (inv_pos.mpr hD).le
  have hfit := localShift_fits ε D hε hD (R 0) (hR 0).2.1 hcost
  have hmem (i : Fin (n+1)) : v i ∈ P.hull := ConvexProjection.project_mem _ _ _ _ (R i)
  have hcone (i : Fin (n+1)) : v i ∈ cone ε := hull_subset_cone ε hε P (hmem i)
  obtain ⟨hr,A,hsched,hold,hlast,hsupport,hgrad,hval⟩ := shifted_supported_trace ε hε P n R steps hupdate
    σ hσ Z hfit.1 hfit.2.1 (fun i => (horder i).2) b
  let rows := projectionRows (n+1) v σ Z
  have hlastv : v (Fin.last n)=vec ε 1 := by
    dsimp [v]
    rw [hend,arcProject_of_mem ε hε P _ (P.point_mem_hull _ ⟨P.theta_nonnegative,le_rfl⟩),hg.2.2.2.1]
  have hlastR : R (Fin.last n)=vec ε 1 := hend.trans hg.2.2.2.1
  have hlastpoint : A.x (Fin.last (n+1))=Z+σ • reflect (vec ε 1)-b • (σ • reflect (vec ε 1)) := by
    rw [hlast]
    change Z+σ • reflect (R (Fin.last n))-b • (σ • reflect (v (Fin.last n)))=_
    rw [hlastv,hlastR]
  have hzform (i : Fin (n+1)) : (A.z i.castSucc) 0=Z 0+σ*(R i-v i) 0 ∧
      (A.z i.castSucc) 1=Z 1-σ*(R i-v i) 1 := by
    rw [(hold i).2.1]
    constructor
    · rfl
    · change Z 1+σ*(-(R i-v i) 1)=Z 1-σ*(R i-v i) 1
      ring
  refine ⟨⟨rows,hr,A,hsched,?_,hsupport,hgrad,?_,?_,?_,?_,?_⟩⟩
  · have hh := (hold (0 : Fin (n+1))).1
    change A.x 0=vec 1 0
    exact hh.trans (localShift_start D hD.ne' (R 0))
  · intro i
    rw [(hzform i).1,(hzform i).2]
    change 0 ≤ Z 0+σ*(R i-v i) 0 ∧ Z 1-σ*(R i-v i) 1 ≤ Z 1
    exact ⟨add_nonneg hfit.2.2 (mul_nonneg hσ (horder i).1),by nlinarith [mul_nonneg hσ (horder i).2]⟩
  · intro x hx hy
    exact projected_potential_zero_region ε hε (n+1) v hcone σ hσ Z 0 hfit.1
      (by simpa only [sub_zero] using hfit.2.1) x hx hy
  · exact ⟨horizontalPotential (n+1) v σ Z,horizontalPotential_convex _ _ _ _,
      horizontalPotential_nonnegative _ _ _ _,projected_potential_above_slice _ _ _ _,
      projected_potential_slice _ _ _ hσ (fun i => (hcone i).1) Z⟩
  · rw [hlastpoint]
    change Z 1+σ*(-1)-b*(σ*(-1))=(R 0) 1/D+(b-1)/D
    change (R 0) 1/D+D⁻¹*(-1)-b*(D⁻¹*(-1))=_
    ring
  · intro hsmall hden
    have hspecial := localShift_special ε b D W hD (R 0) hden hsmall
    have hell : -(W-(R 0) 1)/D=Z 1-σ*W := by change _=(R 0) 1/D-D⁻¹*W; ring
    refine ⟨?_,?_,?_,?_⟩
    · rw [hlastpoint]
      change Z 0+σ*ε-b*(σ*ε)=0
      rw [hspecial.1]
      dsimp [σ]
      ring
    · intro i
      rw [hell,(hzform i).2]
      have hvpos := (hcone i).1
      have hb : (R i-v i) 1 ≤ W := by change (R i) 1-v i 1 ≤ W; linarith [hheight i]
      nlinarith [mul_le_mul_of_nonneg_left hb hσ]
    · intro y hy
      rw [hell] at hy
      apply projected_potential_zero_region ε hε (n+1) v hcone σ hσ Z (Z 1-σ*W)
        (by nlinarith [mul_nonneg hσ hW.le]) _ (vec 0 y) le_rfl hy
      simpa only [sub_sub_cancel] using hspecial.2
    · intro i
      have hs : Moreau.Supports (Moreau.planeEpigraph rows hr)
          (Z+σ • reflect (R i-v i)) (σ^2*inner ℝ (v i) (R i-v i)) (σ • reflect (v i)) := by
        rw [← (hold i).2.1,← (hold i).2.2.1,← (hold i).2.2.2]
        exact hsupport i.castSucc
      have hh := supported_trace_height ε hε P (geometry_radius_ge_one ε hε P hg)
        (n+1) R σ hσ Z hr i (horder i).1 hs
      have hp := projection_first_bounds ε hε P (R i)
      refine ⟨?_,?_,?_⟩
      · rw [(hold i).2.1]
        rw [hspecial.1] at hh
        exact hh
      · rw [(hold i).2.2.1]
        exact mul_nonneg hσ hp.1
      · rw [(hold i).2.2.1]
        change σ*v i 0 ≤ P.r 0/D
        have hm := mul_le_mul_of_nonneg_left hp.2 hσ
        calc
          σ*v i 0 ≤ σ*P.r 0 := hm
          _ = P.r 0/D := by dsimp [σ]; ring

end
end SilverAudit.Arc
