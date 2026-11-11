-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileGroupNeighbors

namespace SilverAudit.Tiles
open Bands Silver
noncomputable section
set_option maxHeartbeats 6000000

theorem rq_eq_inverse_rho : HighParameters.rq=rho⁻¹ := by
  rw [HighParameters.rq,HighVariation.real_q,ClockSplit.q,Shallow.inverse_rho_identity]
  unfold rho
  ring

theorem Neighbor.exterior (T : ScheduleTree) (v : List Bool) (d : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η)
    (g next : TileGroup) (hn : Neighbor T v d g next) :
    ∃ p : List Bool,p.length < d ∧ groupKe T g=T.virtualPivot (v++p) := by
  obtain ⟨p,j,hlen,hg,hn,he⟩ := hn
  refine ⟨p,by omega,?_⟩
  have hline : ∀ i : ℕ,i<j → T.IsGood (((v++p)++[false])++List.replicate i true) B Λ η := by
    intro i hi
    have hh := hgood (p++false::List.replicate i true) (by
      simp only [List.length_append,List.length_cons,List.length_replicate]
      omega)
    simpa only [List.append_assoc,List.singleton_append] using hh
  have hd := T.good_right_drawdown ((v++p)++[false]) j B Λ η hB hΛ hη hline
  unfold groupKe
  rw [hg,he]
  unfold ScheduleTree.virtualPivot ScheduleTree.leftDebt
  rw [← hd]

/-- The sharp beta upper bound and a uniform geometric positive lower
bound hold for every adjacent pair of actual complete groups, at every
depth. They follow from local shape bounds and mass contraction alone. -/
theorem interior_beta_bounds (ε : ℝ) (hε : 0<ε) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (d : ℕ) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ d+2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      ∀ (g next : TileGroup),Neighbor T v d g next →
        (rho⁻¹/2)^d/8 ≤ tileBeta T g.root (groupKe T g) (tileSourceHeight T next.root) ∧
        tileBeta T g.root (groupKe T g) (tileSourceHeight T next.root) ≤ HighParameters.rq+ε := by
  obtain ⟨ζ,hζ,hζ1,hqζ,hmargin⟩ := beta_margin ε hε
  obtain ⟨δs,hδs,hδsh,hshape⟩ := actual_shape_bounds ζ hζ
  obtain ⟨δm,hδm,hδmh,hmass⟩ := actual_mass_path_bounds ζ hζ
  let δ := min δs δm
  refine ⟨δ,lt_min hδs hδm,(min_le_left _ _).trans hδsh,?_⟩
  intro T v d B Λ η hB hΛ hη hηδ hv hgood hpad g next hneighbor
  have hηs := hηδ.trans (min_le_left _ _)
  have hηm := hηδ.trans (min_le_right _ _)
  have hη1 : η<1 := by linarith [hηs.trans hδsh]
  obtain ⟨p,j,hlen,hg,hn,he⟩ := hneighbor
  let ac := p++false::List.replicate j true
  let an := p++true::List.replicate j false
  have hac : ac.length=d := by dsimp only [ac]; simp only [List.length_append,List.length_cons,List.length_replicate]; omega
  have han : an.length=d := by dsimp only [an]; simp only [List.length_append,List.length_cons,List.length_replicate]; omega
  have hgc : g.root=v++ac := by simpa only [ac,List.append_assoc,List.singleton_append] using hg
  have hnn : next.root=v++an := by simpa only [an,List.append_assoc,List.singleton_append] using hn
  have hgeom (a : List Bool) (ha : a.length ≤ d) :
      (v++a).all id=false ∧ (∀ c : List Bool,c.length ≤ 2 → T.IsGood ((v++a)++c) B Λ η) ∧
        ∀ c : List Bool,c.length ≤ 2 → B/(T.vertexValue ((v++a)++c)-B) ≤ η := by
    refine ⟨by simp only [List.all_append,hv,Bool.false_and],?_,?_⟩
    · intro c hc
      simpa only [List.append_assoc] using hgood (a++c) (by simp only [List.length_append]; omega)
    · intro c hc
      simpa only [List.append_assoc] using hpad (a++c) (by simp only [List.length_append]; omega)
  obtain ⟨hvc,hgoodc,hpadc⟩ := hgeom ac hac.le
  obtain ⟨hvn,hgoodn,hpadn⟩ := hgeom an han.le
  obtain ⟨hvp,hgoodp,hpadp⟩ := hgeom p (by omega)
  have hc := hshape T (v++ac) B Λ η hB hΛ hη hηs hvc hgoodc hpadc
  have hns := hshape T (v++an) B Λ η hB hΛ hη hηs hvn hgoodn hpadn
  have hp := hshape T (v++p) B Λ η hB hΛ hη hηs hvp hgoodp hpadp
  rw [← hgc] at hc
  rw [← hnn] at hns
  have hcoeff := beta_shape_coefficient ζ (tilePhaseRatio T g.root)
    (tileSourceHeight T next.root/T.intervalMass next.root)
    (T.virtualPivot (v++p)/T.intervalMass (v++p)) hζ
    hc.1 hc.2.1 hns.2.2.1 hns.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  have hgoodpath : ∀ a : List Bool,a.length ≤ (j+1)+1 → T.IsGood ((v++p)++a) B Λ η := by
    intro a ha
    simpa only [List.append_assoc] using hgood (p++a) (by simp only [List.length_append]; omega)
  have hpadpath : ∀ a : List Bool,a.length ≤ (j+1)+1 → B/(T.vertexValue ((v++p)++a)-B) ≤ η := by
    intro a ha
    simpa only [List.append_assoc] using hpad (p++a) (by simp only [List.length_append]; omega)
  have hmp := hmass T (v++p) (j+1) B Λ η hB hΛ hη hηm hvp hgoodpath hpadpath
    (true::List.replicate j false) (by simp)
  have hnext : next.root=(v++p)++(true::List.replicate j false) := by
    simpa only [List.append_assoc,List.singleton_append] using hn
  rw [← hnext] at hmp
  simp only [List.length_cons,List.length_replicate] at hmp
  have hMa := Shallow.intervalMass_positive T (v++p)
  have hMn := Shallow.intervalMass_positive T next.root
  let A := rho⁻¹/2
  let C := rho⁻¹+ζ
  have hA : 0<A := div_pos (inv_pos.mpr rho_positive) (by norm_num)
  have hA1 : A ≤ 1 := by
    have hq1 : rho⁻¹ ≤ 1 := (inv_le_one₀ rho_positive).mpr (by linarith [rho_bounds.1])
    dsimp only [A]
    linarith
  have hC : 0<C := add_pos (inv_pos.mpr rho_positive) hζ
  have hpowlo : A^d ≤ A^(j+1) := by
    have heq : d=(j+1)+p.length := by omega
    rw [heq,pow_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hA.le hA1 : A^p.length ≤ 1) (pow_nonneg hA.le (j+1))
  have hpowhi : C^(j+1) ≤ C := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hC.le hqζ.le : C^j ≤ 1) hC.le
  have hml : A^d ≤ T.intervalMass next.root/T.intervalMass (v++p) :=
    hpowlo.trans ((le_div_iff₀ hMa).mpr hmp.1)
  have hmu : T.intervalMass next.root/T.intervalMass (v++p) ≤ C :=
    ((div_le_iff₀ hMa).mpr hmp.2).trans hpowhi
  have hMratio : 0 ≤ T.intervalMass next.root/T.intervalMass (v++p) := (div_pos hMn hMa).le
  have hK : 0<T.virtualPivot (v++p) := (T.record_virtual_split (v++p) B Λ η hB hΛ hη1 (hgood p (by omega))).1
  have hKe : groupKe T g=T.virtualPivot (v++p) := by
    have hline : ∀ i : ℕ,i<j → T.IsGood (((v++p)++[false])++List.replicate i true) B Λ η := by
      intro i hi
      have hh := hgood (p++false::List.replicate i true) (by simp only [List.length_append,List.length_cons,List.length_replicate]; omega)
      simpa only [List.append_assoc,List.singleton_append] using hh
    have hd := T.good_right_drawdown ((v++p)++[false]) j B Λ η hB hΛ hη1 hline
    unfold groupKe
    rw [hg,he]
    unfold ScheduleTree.virtualPivot ScheduleTree.leftDebt
    rw [← hd]
  rw [hKe,beta_interior_identity T g.root next.root (v++p) hK.ne',rq_eq_inverse_rho]
  constructor
  · have hm1 := mul_le_mul_of_nonneg_left hml (by norm_num : (0:ℝ) ≤ 1/8)
    have hm2 := mul_le_mul_of_nonneg_right hcoeff.1 hMratio
    change A^d/8 ≤ _
    have heq : A^d/8=(1/8:ℝ)*A^d := by ring
    rw [heq]
    exact hm1.trans hm2
  · exact (mul_le_mul hcoeff.2 hmu hMratio (pow_nonneg (by linarith : (0:ℝ) ≤ 1+ζ) 3)).trans hmargin

end
end SilverAudit.Tiles
