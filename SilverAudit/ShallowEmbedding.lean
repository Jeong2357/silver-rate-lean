-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.VirtualMassRatios

namespace SilverAudit.Shallow
noncomputable section
set_option maxHeartbeats 3400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Extended (E : Type*) := WithLp 2 (E × ℝ)

def embedding : E →ₗᵢ[ℝ] Extended E where
  toLinearMap := Trajectory.oldEmbedding (F:=ℝ)
  norm_map' v := Trajectory.oldEmbedding_norm v

def freshSource (B : ℝ) : Extended E := WithLp.toLp 2 (0,Real.sqrt B)

theorem freshSource_norm_sq (B : ℝ) (hB : 0 ≤ B) : ‖freshSource (E:=E) B‖^2=B := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (0:E) 0+inner ℝ (Real.sqrt B) (Real.sqrt B)=B
  simp only [inner_zero_left,zero_add,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hB]

theorem freshSource_nonzero (B : ℝ) (hB : 0<B) : freshSource (E:=E) B ≠ 0 := by
  intro hn
  have hh := freshSource_norm_sq (E:=E) B hB.le
  rw [hn,norm_zero,zero_pow (by decide)] at hh
  linarith

theorem freshSource_orthogonal (B : ℝ) (v : E) : inner ℝ (freshSource B) (embedding v)=0 := by
  change inner ℝ (0:E) v+inner ℝ (Real.sqrt B) (0:ℝ)=0
  simp

/-- An explicit extra coordinate supplies the chosen source norm and all
orthogonality conditions; the original trajectory is embedded isometrically. -/
def liftedSetup {n : ℕ} (D : Trajectory.Data E n) (Y : E)
    (t k u ell a H F Z ε L B : ℝ)
    (ht : 0<t) (hk : 0<k) (hu : 0<u) (hell : 0<ell) (hH : H=t+k) (ha : a=u/ell)
    (hF : 0<F) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hcoeff : a*F ≤ H)
    (hheight : ∀ i,0 ≤ inner ℝ Y (D.z i) ∧ max (inner ℝ Y (D.z i)-Z*‖Y‖^2) 0/F ≤ D.d i)
    (hslope : ∀ i,0 ≤ inner ℝ (D.g i) Y ∧ inner ℝ (D.g i) Y ≤ L)
    (hnorm : a^2*(t*(H+u)/(k*u))*‖Y‖^2+(H^2/k)*(a*‖Y‖^2*Z/H) ≤ B)
    (hnormheight : (7/4)*((t/k)*a^2*‖Y‖^2+(H^2/k)*(a*‖Y‖^2*Z/H)) ≤ B)
    (hroom : (ε/H)*a*L ≤ B/H-a*‖Y‖^2*Z/H) :
    Setup (D.isometry embedding) (freshSource B) (embedding Y) where
  t := t
  k := k
  u := u
  ell := ell
  a := a
  H := H
  F := F
  Z := Z
  ε := ε
  L := L
  t_pos := ht
  k_pos := hk
  u_pos := hu
  ell_pos := hell
  H_eq := hH
  a_eq := ha
  F_pos := hF
  Z_nonneg := hZ
  coefficient := hcoeff
  orthogonal := freshSource_orthogonal B Y
  old_position i := freshSource_orthogonal B (D.z i)
  old_gradient i := by rw [real_inner_comm]; exact freshSource_orthogonal B (D.g i)
  old_height i := by
    change 0 ≤ inner ℝ (embedding Y) (embedding (D.z i)) ∧
      max (inner ℝ (embedding Y) (embedding (D.z i))-Z*‖embedding Y‖^2) 0/F ≤ D.d i
    simp only [(embedding (E:=E)).inner_map_map,(embedding (E:=E)).norm_map]
    exact hheight i
  old_slope i := by
    change 0 ≤ inner ℝ (embedding (D.g i)) (embedding Y) ∧ inner ℝ (embedding (D.g i)) (embedding Y) ≤ L
    simp only [(embedding (E:=E)).inner_map_map]
    exact hslope i
  norm_bound := by rw [embedding.norm_map,freshSource_norm_sq B hB]; exact hnorm
  height_bound := by rw [embedding.norm_map,freshSource_norm_sq B hB]; exact hnormheight
  overshoot_bound := by rw [embedding.norm_map,freshSource_norm_sq B hB]; exact hroom

end
end SilverAudit.Shallow
