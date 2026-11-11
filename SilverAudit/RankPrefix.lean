-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PolynomialStepBound

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1600000

def rankAt (n : ℕ) (a : Fin n → ℝ) (k : ℕ) : ℝ := if hk : k<n then a ⟨k,hk⟩ else 0

theorem rank_stop_exists (n : ℕ) (a : Fin n → ℝ) (Λ ε : ℝ) :
    ∃ k : ℕ, n ≤ k ∨ rankAt n a k ≤ Λ*Real.exp (ε*((k : ℝ)+1)) := ⟨n,Or.inl le_rfl⟩

def rankPrefixLength (n : ℕ) (a : Fin n → ℝ) (Λ ε : ℝ) : ℕ :=
  Nat.find (rank_stop_exists n a Λ ε)

theorem rankPrefixLength_le (n : ℕ) (a : Fin n → ℝ) (Λ ε : ℝ) : rankPrefixLength n a Λ ε ≤ n :=
  Nat.find_min' (rank_stop_exists n a Λ ε) (Or.inl le_rfl)

theorem rankPrefix_before (n : ℕ) (a : Fin n → ℝ) (Λ ε : ℝ) (i : Fin n)
    (hi : i.val < rankPrefixLength n a Λ ε) :
    Λ*Real.exp (ε*((i.val : ℝ)+1)) < a i := by
  have hnot := Nat.find_min (rank_stop_exists n a Λ ε) hi
  have hf : ¬rankAt n a i.val ≤ Λ*Real.exp (ε*((i.val : ℝ)+1)) := fun h => hnot (Or.inr h)
  simpa only [rankAt,dif_pos i.isLt] using lt_of_not_ge hf

theorem rankPrefix_failure (n : ℕ) (a : Fin n → ℝ) (Λ ε : ℝ)
    (hK : rankPrefixLength n a Λ ε < n) :
    a ⟨rankPrefixLength n a Λ ε,hK⟩ ≤ Λ*Real.exp (ε*((rankPrefixLength n a Λ ε : ℕ)+1)) := by
  have hspec := Nat.find_spec (rank_stop_exists n a Λ ε)
  rcases hspec with hn | hf
  · exact False.elim (not_le_of_gt hK hn)
  · change rankAt n a (rankPrefixLength n a Λ ε) ≤ Λ*Real.exp (ε*((rankPrefixLength n a Λ ε : ℝ)+1)) at hf
    simpa only [rankAt,dif_pos hK] using hf

/-- The rank peak and its exponential cap are selected from the actual finite
remaining ranks, after the maximal initial exponential prefix. -/
theorem rank_peak (n : ℕ) (a : Fin n → ℝ) (Λ ε : ℝ)
    (ha : ∀ i, 0 ≤ a i) (horder : Antitone a) (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (hK : rankPrefixLength n a Λ ε < n) :
    ∃ r : Fin n, rankPrefixLength n a Λ ε ≤ r.val ∧
      (∀ j : Fin n, rankPrefixLength n a Λ ε ≤ j.val →
        ((j.val : ℝ)+1)*(a j)^Silver.nu ≤ ((r.val : ℝ)+1)*(a r)^Silver.nu) ∧
      Real.log (a r/Λ) ≤ ε*((r.val : ℝ)+1) := by
  classical
  let K := rankPrefixLength n a Λ ε
  let F : Finset (Fin n) := Finset.univ.filter (fun i => K ≤ i.val)
  have hF : F.Nonempty := ⟨⟨K,hK⟩,by simp [F]⟩
  obtain ⟨r,hr,hmax⟩ := Finset.exists_mem_eq_sup' hF (fun i : Fin n => ((i.val : ℝ)+1)*(a i)^Silver.nu)
  have hKr : K ≤ r.val := (Finset.mem_filter.mp hr).2
  refine ⟨r,hKr,?_,?_⟩
  · intro j hj
    rw [← hmax]
    exact Finset.le_sup' (fun i : Fin n => ((i.val : ℝ)+1)*(a i)^Silver.nu)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
  · have hfailure := rankPrefix_failure n a Λ ε hK
    have har : a r ≤ a ⟨K,hK⟩ := horder hKr
    have hεmul : ε*((K : ℝ)+1) ≤ ε*((r.val : ℝ)+1) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hKr 1) hε
    have hexp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hεmul) hΛ.le
    by_cases har0 : a r=0
    · rw [har0,zero_div,Real.log_zero]
      positivity
    · have harpos : 0 < a r := lt_of_le_of_ne (ha r) (Ne.symm har0)
      apply (Real.log_le_iff_le_exp (div_pos harpos hΛ)).mpr
      apply (div_le_iff₀ hΛ).mpr
      have hstep := har.trans hfailure
      nlinarith

end
end SilverAudit.Bands
