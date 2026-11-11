-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AncestorPaths

namespace SilverAudit.Transport
open Bands Tiles Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 10000000

theorem good_edge_weight_precision : ∃ E δ : ℝ,0<E ∧ 0<δ ∧
    ∀ (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.IsGood p B Λ η → T.IsGood (p++[b]) B Λ η →
    |T.effectiveWeight B p-2*T.effectiveWeight B (p++[b])| ≤ E*η*T.effectiveWeight B (p++[b]) := by
  obtain ⟨C,hC,d,hd,hgood⟩ := cartesian_good_edges
  let δ := min d (1/(4*C))
  refine ⟨8*C,δ,by positivity,lt_min hd (by positivity),?_⟩
  intro T p b B Λ η hB hΛ hη hηδ hp hv
  have hηd : η ≤ d := hηδ.trans (min_le_left _ _)
  have hCη : C*η ≤ 1/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*C)).mp (hηδ.trans (min_le_right _ _))
    nlinarith only [hh]
  have hw := (hgood T p b B Λ η hB hΛ hη hηd hp hv).2.2
  have hwp : 0<T.effectiveWeight B p := by rw [← T.exp_effectiveWeight B p hp.1]; exact Real.exp_pos _
  have hlo : 1/2-C*η ≤ T.effectiveWeight B (p++[b])/T.effectiveWeight B p := by
    have hh := (abs_le.mp hw).1
    linarith only [hh]
  have hhi : T.effectiveWeight B (p++[b])/T.effectiveWeight B p ≤ 1/2+C*η := by
    have hh := (abs_le.mp hw).2
    linarith only [hh]
  have hlow := (le_div_iff₀ hwp).mp hlo
  have hhigh := (div_le_iff₀ hwp).mp hhi
  have hquarter : T.effectiveWeight B p ≤ 4*T.effectiveWeight B (p++[b]) := by
    have hh := mul_le_mul_of_nonneg_right hCη hwp.le
    nlinarith only [hlow,hh]
  have hscale := mul_le_mul_of_nonneg_left hquarter (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC.le) hη)
  apply abs_le.mpr
  constructor <;> nlinarith only [hlow,hhigh,hscale]

theorem good_path_weight_precision : ∃ E δ : ℝ,0<E ∧ 0<δ ∧
    ∀ (T : ScheduleTree) (v a : List Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.GoodPath v a B Λ η → E*a.length*η ≤ 1 →
    |T.effectiveWeight B v-(2:ℝ)^a.length*T.effectiveWeight B (v++a)| ≤
      E*a.length*η*(2:ℝ)^a.length*T.effectiveWeight B (v++a) := by
  obtain ⟨E,δ,hE,hδ,hstep⟩ := good_edge_weight_precision
  refine ⟨E,δ,hE,hδ,?_⟩
  intro T v a B Λ η hB hΛ hη hηδ hpath hsmall
  induction a generalizing v with
  | nil => simp only [List.length_nil,List.append_nil,Nat.cast_zero,pow_zero,one_mul,mul_zero,zero_mul,sub_self,abs_zero,le_refl]
  | cons b a ih =>
    have htail := hpath.tail
    have hlocal := hstep T v b B Λ η hB hΛ hη hηδ hpath.root htail.root
    have hlen : ((b::a).length:ℝ)=(a.length:ℝ)+1 := by simp
    have hEη : 0 ≤ E*η := mul_nonneg hE.le hη
    have hsmallTail : E*a.length*η ≤ 1 := by rw [hlen] at hsmall; nlinarith only [hsmall,hEη]
    have hprec := ih (v++[b]) htail hsmallTail
    have hwp := T.effectiveWeight_nonneg B ((v++[b])++a)
    have hpow : 0 ≤ (2:ℝ)^a.length := pow_nonneg (by norm_num) _
    have hupper : T.effectiveWeight B (v++[b]) ≤ 2*((2:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a)) := by
      have hh := (abs_le.mp hprec).2
      have hscale := mul_le_mul_of_nonneg_right hsmallTail (mul_nonneg hpow hwp)
      nlinarith only [hh,hscale]
    have hlocalScale := mul_le_mul_of_nonneg_left hupper hEη
    have htri : |T.effectiveWeight B v-2*((2:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a))| ≤
        |T.effectiveWeight B v-2*T.effectiveWeight B (v++[b])|+
          2*|T.effectiveWeight B (v++[b])-(2:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a)| := by
      have heq : T.effectiveWeight B v-2*((2:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a))=
          (T.effectiveWeight B v-2*T.effectiveWeight B (v++[b]))+
            2*(T.effectiveWeight B (v++[b])-(2:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)])
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ,
      show v++(b::a)=(v++[b])++a by simp only [List.append_assoc,List.singleton_append]]
    have heq : (2:ℝ)^a.length*2*T.effectiveWeight B ((v++[b])++a)=
        2*((2:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a)) := by ring
    rw [heq]
    nlinarith only [htri,hlocal,hlocalScale,hprec]

theorem tile_depth_tolerance_decay (a : ℝ) (ha : 0<a) :
    Tendsto (fun u : ℝ => ((tileDepth u:ℝ)+2)*u^(-a)) atTop (nhds 0) := by
  have hlim := (tileDepth_power_decay 2 a (by norm_num) ha).const_mul 2
  have hbound : ∀ᶠ u : ℝ in atTop,0 ≤ ((tileDepth u:ℝ)+2)*u^(-a) ∧
      ((tileDepth u:ℝ)+2)*u^(-a) ≤ 2*(u^(-a)*(2:ℝ)^tileDepth u) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hp : 0 ≤ u^(-a) := Real.rpow_nonneg (by linarith) _
    have hpow : 1 ≤ (2:ℝ)^tileDepth u := one_le_pow₀ (by norm_num)
    have hn := nat_linear_le_two_pow (tileDepth u)
    have hd : (tileDepth u:ℝ)+2 ≤ 2*(2:ℝ)^tileDepth u := by linarith only [hn,hpow]
    refine ⟨mul_nonneg (by positivity) hp,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hd hp]
  exact squeeze_zero' (hbound.mono (fun u h => h.1)) (hbound.mono (fun u h => h.2)) (by simpa only [mul_zero] using hlim)

end
end SilverAudit.Transport
