-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileGainProducts

namespace SilverAudit.Tiles
noncomputable section
set_option maxHeartbeats 4800000

def targetPivot (K : List Bool → ℝ) (Ke : ℝ) : Option (List Bool) → ℝ
  | none => Ke
  | some v => K v

def pairFactor (M K : List Bool → ℝ) (Ke : ℝ) (v : List Bool) : ℝ :=
  (K v*targetPivot K Ke (followingTarget v)/(M (v++[false])*M (v++[true])))^2*
    Real.exp (-Real.log (gainFactor M K v))

/-- The complete product of actual pivot-pair factors has exactly the
source gain coefficients 2 at depths up to d and 1 at depth d+1. -/
theorem complete_pair_product (M K : List Bool → ℝ) (Ke : ℝ) (d : ℕ)
    (hM : ∀ v,0<M v) (hK : ∀ v,0<K v) :
    (∏ v ∈ levelWords (d+1),pairFactor M K Ke v)=
      (Ke/M [])^2*Real.exp (2*(∑ v ∈ prefixWords d,Real.log (gainFactor M K v))+
        ∑ v ∈ levelWords (d+1),Real.log (gainFactor M K v)) := by
  classical
  let L := ∏ v ∈ levelWords (d+2),M v
  let A := ∏ v ∈ prefixWords (d+1),K v
  let S := ∑ v ∈ prefixWords (d+1),Real.log (gainFactor M K v)
  let B := ∑ v ∈ levelWords (d+1),Real.log (gainFactor M K v)
  have hL : 0<L := Finset.prod_pos (fun v hv => hM v)
  have hA : 0<A := Finset.prod_pos (fun v hv => hK v)
  have htarget : (∏ v ∈ levelWords (d+1),targetPivot K Ke (followingTarget v))=
      Ke*(∏ v ∈ prefixWords d,K v) := by
    have hh := prod_followingTargets d (targetPivot K Ke)
    change (∏ v ∈ levelWords (d+1),targetPivot K Ke (followingTarget v))=
      Ke*(∏ i ∈ Finset.range (d+1),∏ v ∈ levelWords i,K v) at hh
    rwa [← prod_prefixWords] at hh
  have hpowers : (∏ v ∈ levelWords (d+1),
      (K v*targetPivot K Ke (followingTarget v)/(M (v++[false])*M (v++[true])))^2)=(Ke*A/L)^2 := by
    rw [Finset.prod_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,htarget,prod_level_children (d+1) M]
    have hprefix := prod_prefixWords_succ d K
    change A=(∏ v ∈ prefixWords d,K v)*(∏ v ∈ levelWords (d+1),K v) at hprefix
    rw [hprefix]
    change ((∏ v ∈ levelWords (d+1),K v)*(Ke*(∏ v ∈ prefixWords d,K v))/L)^2=_
    ring
  have hexps : (∏ v ∈ levelWords (d+1),Real.exp (-Real.log (gainFactor M K v)))=Real.exp (-B) := by
    rw [← Real.exp_sum,Finset.sum_neg_distrib]
  have hraw : (∏ v ∈ levelWords (d+1),pairFactor M K Ke v)=(Ke*A/L)^2*Real.exp (-B) := by
    unfold pairFactor
    rw [Finset.prod_mul_distrib,hpowers,hexps]
  have hExp : Real.exp S=M []*A/L := by
    dsimp only [S]
    rw [complete_log_gain M K (d+1) hM hK,Real.exp_log (div_pos (mul_pos (hM []) hA) hL)]
  have hnorm : (Ke*A/L)^2=(Ke/M [])^2*(Real.exp S)^2 := by
    rw [hExp]
    field_simp [(hM []).ne',hL.ne']
    <;> ring
  have htwo : (Real.exp S)^2=Real.exp (2*S) := by
    simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul S 2).symm
  have hsum : S=(∑ v ∈ prefixWords d,Real.log (gainFactor M K v))+B := sum_prefixWords_succ d _
  rw [hraw,hnorm]
  calc
    _ = (Ke/M [])^2*(Real.exp (2*S)*Real.exp (-B)) := by rw [htwo]; ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      rw [hsum]
      ring

end
end SilverAudit.Tiles
