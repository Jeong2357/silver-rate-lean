-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodShallowClocks

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 4600000

/-- A fixed finite good binary subtree has uniform silver scale ratios;
the constants precede the actual tree and all of its physical scales. -/
theorem good_path_scale_ratios (depth : ℕ) : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      (∀ a : List Bool,a.length ≤ depth → T.IsGood (v++a) B Λ η) →
      ∀ a : List Bool,a.length ≤ depth →
        |(T.vertexValue (v++a)-B)/(T.vertexValue v-B)-(rho⁻¹)^a.length| ≤ C*η := by
  induction depth with
  | zero =>
    refine ⟨1,1/2,by norm_num,by norm_num,le_rfl,?_⟩
    intro T v B Λ η hB hΛ hη hηδ hg a ha
    have ha0 : a=[] := List.length_eq_zero_iff.mp (by omega)
    subst a
    have hp : B<T.vertexValue v := by simpa using (hg [] (by simp)).1
    simp only [List.append_nil,List.length_nil,pow_zero,div_self (sub_pos.mpr hp).ne',sub_self,abs_zero,one_mul]
    exact hη
  | succ d ih =>
    obtain ⟨A,δa,hA,hδa,hδah,hi⟩ := ih
    obtain ⟨E,hE,δe,hδe,he⟩ := cartesian_good_edges
    let q := rho⁻¹
    let C := A*(q+E)+E
    let δ := min δa δe
    have hq : 0<q := inv_pos.mpr rho_positive
    have hq1 : q ≤ 1 := (inv_le_one₀ rho_positive).mpr (by linarith [rho_bounds.1])
    have hC : 0<C := add_pos (mul_pos hA (add_pos hq hE)) hE
    refine ⟨C,δ,hC,lt_min hδa hδe,(min_le_left _ _).trans hδah,?_⟩
    intro T v B Λ η hB hΛ hη hηδ hg a ha
    have hηa : η ≤ δa := hηδ.trans (min_le_left _ _)
    have hηe : η ≤ δe := hηδ.trans (min_le_right _ _)
    have hη1 : η ≤ 1 := by linarith [hηa.trans hδah]
    have hroot : T.IsGood v B Λ η := by simpa using hg [] (by simp)
    have ht : 0<T.vertexValue v-B := sub_pos.mpr hroot.1
    cases a with
    | nil =>
      simp only [List.append_nil,List.length_nil,pow_zero,div_self ht.ne',sub_self,abs_zero]
      exact mul_nonneg hC.le hη
    | cons b a =>
      have hlen : a.length ≤ d := by simpa using ha
      have hchild : T.IsGood (v++[b]) B Λ η := hg [b] (by simp)
      have htchild : 0<T.vertexValue (v++[b])-B := sub_pos.mpr hchild.1
      have hgood : ∀ c : List Bool,c.length ≤ d → T.IsGood ((v++[b])++c) B Λ η := by
        intro c hc
        simpa only [List.append_assoc,List.singleton_append] using hg (b::c) (by simpa using Nat.succ_le_succ hc)
      have hx := hi T (v++[b]) B Λ η hB hΛ hη hηa hgood a hlen
      have hy := (he T v b B Λ η hB hΛ hη hηe hroot hchild).1
      have hpow : 0 ≤ q^a.length := pow_nonneg hq.le _
      have hpow1 : q^a.length ≤ 1 := pow_le_one₀ hq.le hq1
      have hh := Shallow.positive_product_perturbation
        ((T.vertexValue ((v++[b])++a)-B)/(T.vertexValue (v++[b])-B))
        ((T.vertexValue (v++[b])-B)/(T.vertexValue v-B))
        (q^a.length) q A E η (div_nonneg htchild.le ht.le) hpow hq.le hA.le hE.le hη hη1 hx hy
      have heq : ((T.vertexValue ((v++[b])++a)-B)/(T.vertexValue (v++[b])-B))*
          ((T.vertexValue (v++[b])-B)/(T.vertexValue v-B))=
          (T.vertexValue (v++(b::a))-B)/(T.vertexValue v-B) := by
        simp only [List.append_assoc,List.singleton_append]
        field_simp
      rw [heq,← pow_succ] at hh
      have hcoeff : A*(q+E)+q^a.length*E ≤ C := by
        dsimp only [C]
        nlinarith only [mul_le_mul_of_nonneg_right hpow1 hE.le]
      exact hh.trans (mul_le_mul_of_nonneg_right hcoeff hη)

end
end SilverAudit.Bands
