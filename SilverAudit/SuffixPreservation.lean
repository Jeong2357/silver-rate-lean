-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryReindex
import SilverAudit.TrajectoryRealization

namespace SilverAudit.Trajectory
noncomputable section
set_option maxHeartbeats 4800000
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def suffixIndex {n m : ℕ} (offset : ℕ) (hlen : offset+n=m) (i : Fin (n+1)) : Fin (m+1) :=
  ⟨offset+i.val,by omega⟩

theorem suffixIndex_last {n m : ℕ} (offset : ℕ) (hlen : offset+n=m) :
    suffixIndex offset hlen (Fin.last n)=Fin.last m := by apply Fin.ext; exact hlen

/-- All retained original data are embedded isometrically at the actual
suffix indices, including proximal points and every value/gradient. -/
def PreservesSuffix {m n : ℕ} (Q : Data F m) (D : Data E n) : Prop :=
  ∃ U : E →ₗᵢ[ℝ] F,∃ offset : ℕ,∃ hlen : offset+n=m,
    ∀ i : Fin (n+1),let j := suffixIndex offset hlen i
      Q.x j=U (D.x i) ∧ Q.z j=U (D.z i) ∧ Q.g j=U (D.g i) ∧ Q.d j=D.d i

theorem PreservesSuffix.refl {n : ℕ} (D : Data E n) : PreservesSuffix D D := by
  refine ⟨(LinearIsometry.id : E →ₗᵢ[ℝ] E),0,by omega,?_⟩
  intro i
  have hi : suffixIndex 0 (show 0+n=n by omega) i=i := by apply Fin.ext; simp only [suffixIndex,zero_add]
  rw [hi]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem PreservesSuffix.castLength {n m : ℕ} (D : Data E n) (h : n=m) :
    PreservesSuffix (D.castLength h) D := by cases h; exact PreservesSuffix.refl D

theorem PreservesSuffix.trans {n m k : ℕ} {D : Data E n} {Q : Data F m} {R : Data G k}
    (hRQ : PreservesSuffix R Q) (hQD : PreservesSuffix Q D) : PreservesSuffix R D := by
  obtain ⟨U,a,ha,hU⟩ := hRQ
  obtain ⟨V,b,hb,hV⟩ := hQD
  have hlen : (a+b)+n=k := by omega
  refine ⟨U.comp V,a+b,hlen,?_⟩
  intro i
  have hu := hU (suffixIndex b hb i)
  have hv := hV i
  have hidx : suffixIndex a ha (suffixIndex b hb i)=suffixIndex (a+b) hlen i := by
    apply Fin.ext
    dsimp only [suffixIndex]
    omega
  rw [hidx] at hu
  exact ⟨hu.1.trans (congrArg U hv.1),hu.2.1.trans (congrArg U hv.2.1),
    hu.2.2.1.trans (congrArg U hv.2.2.1),hu.2.2.2.trans hv.2.2.2⟩

theorem PreservesSuffix.final_energy {n m : ℕ} {D : Data E n} {Q : Data F m}
    (h : PreservesSuffix Q D) :
    Q.d (Fin.last m)+‖Q.g (Fin.last m)‖^2/2=D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 := by
  obtain ⟨U,a,ha,hU⟩ := h
  have hv := hU (Fin.last n)
  rw [suffixIndex_last] at hv
  rw [hv.2.2.2,hv.2.2.1,U.norm_map]

theorem PreservesSuffix.old_queries [ProperSpace F] {n m : ℕ} {D : Data E n} {Q : Data F m}
    (h : PreservesSuffix Q D) :
    let P := Moreau.planeEpigraph Q.rows Q.rows_nonnegative
    ∃ U : E →ₗᵢ[ℝ] F,∀ i : Fin (n+1),
      Moreau.gradient P (U (D.x i))=U (D.g i) ∧
      Moreau.envelope P (U (D.x i))=D.d i+‖D.g i‖^2/2 ∧
      Moreau.proximal P (U (D.x i))=U (D.z i) := by
  dsimp only
  obtain ⟨U,a,ha,hU⟩ := h
  refine ⟨U,?_⟩
  intro i
  let j := suffixIndex a ha i
  obtain ⟨hx,hz,hg,hd⟩ := hU i
  obtain ⟨htrace,hgrad,hvalue⟩ := Q.realization j
  have hprox : Moreau.proximal (Moreau.planeEpigraph Q.rows Q.rows_nonnegative) (Q.x j)=Q.z j := by
    calc
      _ = Q.x j-Moreau.gradient (Moreau.planeEpigraph Q.rows Q.rows_nonnegative) (Q.x j) := by unfold Moreau.gradient; abel
      _ = Q.x j-Q.g j := by rw [hgrad]
      _ = _ := by rw [Q.split j]; abel
  rw [hx,hg] at hgrad
  rw [hx,hg,hd,U.norm_map] at hvalue
  rw [hx,hz] at hprox
  exact ⟨hgrad,hvalue,hprox⟩

end
end SilverAudit.Trajectory
