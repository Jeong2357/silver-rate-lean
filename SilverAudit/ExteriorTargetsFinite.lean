-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorDebtFamilies

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 5600000

/-- The finite exterior-target construction, including every conclusion
about actual signed intervals. Its budget premises are supplied by the
proved uniform band, cancellation, and effective-gain lemmas. -/
theorem exterior_targets_finite (a A : ℝ) (ha : 0<a) (ha2 : 2*a<1) (hA : 0<A) :
    ∃ γ β δ C : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<δ ∧ 0<C ∧
      ∀ (T : ScheduleTree) (B Λ u W l r : ℝ),T.Cartesian → 2 ≤ B → 0 ≤ Λ → 1 ≤ u → 0 ≤ W →
      u^(-a) ≤ δ →
      let η := u^(-a)
      let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
      (∀ v ∈ S,v.all id=false ∧ terminalPathPadding v Λ=0 ∧ B ≤ (T.vertexValue v-B)/4) →
      (∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p) ≤ A*W*u^(2*a) →
      (∑ p ∈ T.cancellationVertices B Λ η l r,T.effectiveWeight B p) ≤ A*W*u^(2*a) →
      (∑ p ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B p) ≤ A*W →
      (∑ p ∈ T.effectiveVertexBand B l r,T.effectiveWeight B p) ≤ A*W*u →
      (∑ p ∈ S,T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) ≤ A*W →
      ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ C*W*u^β ∧
        (∀ v ∈ S\M,let p := followingExterior v
          ∃ j : ℕ,v=exteriorLine p (j+1) ∧ p ∈ T.effectiveVertexBand B l r ∧
            (∀ i : ℕ,i ≤ j+1 → T.IsJointGood (exteriorLine p i) B Λ η) ∧
            T.vertexValue p/T.vertexValue v ≤ C*u^γ ∧
            negativeMass (T.descend v).schedule ≤ C*u^(-a+γ)*T.intervalMass v) ∧
        (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ C*W := by
  classical
  obtain ⟨γ,β,c,hγ,hγa,hβ,hc,haβ,hcut⟩ := exterior_cutoff_parameters a ha ha2
  obtain ⟨δe,hδe,hexception⟩ := exterior_exception_weight
  obtain ⟨δl,hδl,hlong⟩ := exterior_long_weight
  obtain ⟨δp,hδp,hpath⟩ := good_path_contraction
  obtain ⟨δn,hδn,hδnq,hnegative⟩ := exterior_negative_mass_small
  obtain ⟨δd,hδd,hdebt⟩ := exterior_debt_family_budget
  let δ := min δe (min δl (min δp (min δn δd)))
  have hδ : 0<δ := lt_min hδe (lt_min hδl (lt_min hδp (lt_min hδn hδd)))
  let Q := 4*rho
  let N := 2*(rho^2+2)*Q
  let C := 32*A+N+Q+1
  have hQ : 0<Q := by dsimp [Q]; exact mul_pos (by norm_num) rho_positive
  have hN : 0<N := by dsimp [N]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have h28AC : 28*A ≤ C := by dsimp [C]; linarith
  have h4AC : 4*A ≤ C := by dsimp [C]; linarith
  have hQC : Q ≤ C := by dsimp [C]; linarith
  have hNC : N ≤ C := by dsimp [C]; linarith
  refine ⟨γ,β,δ,C,hγ,hγa,hβ,hδ,hC,fun T B Λ u W l r hT hB hΛ hu hW hηδ => ?_⟩
  dsimp only
  intro hvertices hbad hcancel hroots hband hdebts
  let η := u^(-a)
  let S := T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η
  let k := Nat.ceil (c*Real.log u)
  let E := T.exteriorExceptions B Λ η l r
  let L := T.exteriorLongVertices B Λ η l r k
  let M := E∪L
  have hu0 : 0<u := by linarith
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hηe : η ≤ δe := hηδ.trans (min_le_left _ _)
  have hηl : η ≤ δl := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηp : η ≤ δp := hηδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηn : η ≤ δn := hηδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηd : η ≤ δd := hηδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hηq : η ≤ 1/4 := hηn.trans hδnq
  have hUβ : 0 ≤ u^β := Real.rpow_nonneg hu0.le _
  have hUγ : 0 ≤ u^γ := Real.rpow_nonneg hu0.le _
  have hWUβ : 0 ≤ W*u^β := mul_nonneg hW hUβ
  have hpow : u^(2*a) ≤ u^β := Real.rpow_le_rpow_of_exponent_le hu haβ
  have hβ0 : 0 ≤ β := (by positivity : (0:ℝ) ≤ 2*a).trans haβ
  have hWU : W ≤ W*u^β := by nlinarith only [Real.one_le_rpow hu hβ0,hW]
  have hAWpow := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.le hW)
  have hE := hexception T B Λ η l r hT hB hΛ hη hηe
  have hEbound : (∑ v ∈ E,T.effectiveWeight B v) ≤ 27*A*W*u^β := by
    nlinarith only [hE,hbad,hcancel,hroots,hAWpow,mul_le_mul_of_nonneg_left hWU hA.le]
  have hL := hlong T B Λ η l r k hT hB hΛ hη hηl
  have hLband := mul_le_mul_of_nonneg_left hband (by positivity : (0:ℝ) ≤ (3/4:ℝ)^k)
  have hLcut := mul_le_mul_of_nonneg_left (hcut u hu).1 (mul_nonneg hA.le hW)
  have hLbound : (∑ v ∈ L,T.effectiveWeight B v) ≤ A*W*u^β := by
    nlinarith only [hL,hLband,hLcut]
  have hMbound : (∑ v ∈ M,T.effectiveWeight B v) ≤ C*W*u^β := by
    have hs := sum_union_le_nonneg E L (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
    have hh := mul_le_mul_of_nonneg_right h28AC hWUβ
    nlinarith only [hs,hEbound,hLbound,hh]
  have hMsub : M ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hremaining : ∀ v ∈ S\M,∃ j : ℕ,v=exteriorLine (followingExterior v) (j+1) ∧
      followingExterior v ∈ T.effectiveVertexBand B l r ∧
      (∀ i : ℕ,i ≤ j+1 → T.IsJointGood (exteriorLine (followingExterior v) i) B Λ η) ∧
      ¬T.Cancels (followingExterior v) η ∧ j+1 ≤ k := by
    intro v hv
    obtain ⟨hvS,hvM⟩ := Finset.mem_sdiff.mp hv
    have hvfalse : v.all id ≠ true := by rw [(hvertices v hvS).1]; decide
    have hvE : v ∉ E := fun h => hvM (Finset.mem_union_left _ h)
    obtain ⟨j,heq,hp,hgood,hnoc⟩ := exterior_nonexception_properties T v B Λ η l r hvfalse hvS hvE
    have hf : followingExterior v=exteriorAddress v hvfalse := by rw [followingExterior,dif_neg hvfalse]
    rw [← hf] at heq hp hgood hnoc
    refine ⟨j,heq,hp,hgood,hnoc,?_⟩
    by_contra hn
    have hvL : v ∈ L := Finset.mem_filter.mpr ⟨hvS,hvE,followingExterior v,j,heq,by omega⟩
    exact hvM (Finset.mem_union_right _ hvL)
  refine ⟨M,hMsub,hMbound,?_,?_⟩
  · intro v hv
    obtain ⟨j,heq,hp,hgood,hnoc,hjk⟩ := hremaining v hv
    let p := followingExterior v
    have hpgood : T.IsJointGood p B Λ η := hgood 0 (Nat.zero_le _)
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp,hpgood⟩
    have hvS := (Finset.mem_sdiff.mp hv).1
    have hv0 : 0<T.vertexValue v := by linarith [(Finset.mem_filter.mp hvS).2.1.1]
    have hgp : T.GoodPath p (false::List.replicate j true) B Λ η :=
      exteriorLine_all_prefixes p j (fun q => T.IsGood q B Λ η) (fun i hi => (hgood i hi).1)
    have hh := (hpath T p (false::List.replicate j true) B Λ η hB hΛ hη hηp hgp).2
    have hheight : T.vertexValue p ≤ Q*u^γ*T.vertexValue v := by
      have hext : p++(false::List.replicate j true)=v := heq.symm
      rw [hext,List.length_cons,List.length_replicate] at hh
      have hpowers := pow_le_pow_right₀ (by dsimp [Q]; nlinarith [rho_bounds.1] : 1 ≤ Q) hjk
      have hgrowth := (hcut u hu).2
      have hmul := mul_le_mul_of_nonneg_right (hpowers.trans hgrowth) hv0.le
      exact hh.trans hmul
    have hratio : T.vertexValue p/T.vertexValue v ≤ C*u^γ := by
      apply (div_le_iff₀ hv0).mpr
      have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQC hUγ) hv0.le
      exact hheight.trans hc
    have hvMass : T.vertexValue v ≤ 2*T.intervalMass v := good_interval_height T v B Λ η hB hΛ hη hηq
      (Finset.mem_filter.mp hvS).2.1 (hvertices v hvS).2.1 (hvertices v hvS).2.2
    have hpMass : T.vertexValue p ≤ (2*Q*u^γ)*T.intervalMass v := by
      have hm := mul_le_mul_of_nonneg_left hvMass (mul_nonneg hQ.le hUγ)
      nlinarith only [hheight,hm]
    have hn := hnegative T p j B Λ η (2*Q*u^γ) hT hB hΛ hη hηn (by positivity) hpgood
      (hvertices p hpS).2.1 hnoc (by rwa [← heq])
    rw [← heq] at hn
    have hid : (rho^2+2)*η*(2*Q*u^γ)*T.intervalMass v=N*u^(-a+γ)*T.intervalMass v := by
      dsimp only [η,N]
      rw [Real.rpow_add hu0]
      ring
    rw [hid] at hn
    have hmass0 : 0 ≤ T.intervalMass v := by unfold ScheduleTree.intervalMass; linarith [prefixMax_nonneg (T.descend v).schedule]
    have hfinal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNC
      (Real.rpow_nonneg hu0.le (-a+γ))) hmass0
    exact ⟨j,heq,hp,hgood,hratio,hn.trans hfinal⟩
  · have hpaths : ∀ v ∈ S\M,∃ j : ℕ,v=exteriorLine (followingExterior v) (j+1) ∧ followingExterior v ∈ S ∧
        T.GoodPath (followingExterior v++[false]) (List.replicate j true) B Λ η := by
      intro v hv
      obtain ⟨j,heq,hp,hgood,hnoc,hjk⟩ := hremaining v hv
      have hparentgood := hgood 0 (Nat.zero_le _)
      refine ⟨j,heq,Finset.mem_filter.mpr ⟨hp,hparentgood⟩,?_⟩
      have hgp : T.GoodPath (followingExterior v) (false::List.replicate j true) B Λ η :=
        exteriorLine_all_prefixes _ j (fun q => T.IsGood q B Λ η) (fun i hi => (hgood i hi).1)
      exact hgp.tail
    have hd := hdebt T (S\M) S B Λ η hT hB hΛ hη hηd
      (fun p hp => (Finset.mem_filter.mp hp).2.1) hpaths
    have hs := mul_le_mul_of_nonneg_left hdebts (by norm_num : (0:ℝ) ≤ 4)
    have hc := mul_le_mul_of_nonneg_right h4AC hW
    nlinarith only [hd,hs,hc]

end
end SilverAudit.Bands
