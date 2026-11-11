-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExponentialKernel

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2000000

theorem strict_rank_stop_exists (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) :
    ∃ K : ℕ,n ≤ K ∨ rankAt n (rankedValue n h) K ≤ θ := ⟨n,Or.inl le_rfl⟩

def strictRankCount (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) : ℕ :=
  Nat.find (strict_rank_stop_exists n h θ)

theorem strictRankCount_le (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) : strictRankCount n h θ ≤ n :=
  Nat.find_min' (strict_rank_stop_exists n h θ) (Or.inl le_rfl)

theorem strictRankCount_before (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) (i : Fin n)
    (hi : i.val<strictRankCount n h θ) : θ < rankedValue n h i := by
  have hh := Nat.find_min (strict_rank_stop_exists n h θ) hi
  have hn : ¬ rankAt n (rankedValue n h) i.val ≤ θ := fun hh' => hh (Or.inr hh')
  simpa only [rankAt,dif_pos i.isLt] using lt_of_not_ge hn

theorem strictRankCount_after (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) (i : Fin n)
    (hi : strictRankCount n h θ ≤ i.val) : rankedValue n h i ≤ θ := by
  have hK : strictRankCount n h θ<n := hi.trans_lt i.isLt
  have hh := Nat.find_spec (strict_rank_stop_exists n h θ)
  have hfail : rankAt n (rankedValue n h) (strictRankCount n h θ) ≤ θ :=
    hh.resolve_left (not_le_of_gt hK)
  rw [rankAt,dif_pos hK] at hfail
  exact (rankedValue_antitone n h (show (⟨strictRankCount n h θ,hK⟩ : Fin n) ≤ i from hi)).trans hfail

theorem strictRankCount_lt_iff (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) (i : Fin n) :
    i.val<strictRankCount n h θ ↔ θ < rankedValue n h i := by
  constructor
  · exact strictRankCount_before n h θ i
  · intro hh
    by_contra hn
    exact not_le_of_gt hh (strictRankCount_after n h θ i (le_of_not_gt hn))

theorem strictRankCount_prefix (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) :
    ThresholdPrefix n h θ (strictRankCount n h θ) :=
  ⟨strictRankCount_le n h θ,fun i hi => (strictRankCount_before n h θ i hi).le,
    strictRankCount_after n h θ⟩

theorem strictRankCount_antitone (n : ℕ) (h : Fin n → ℝ) : Antitone (strictRankCount n h) := by
  intro θ ψ hθψ
  by_contra hn
  have hlt : strictRankCount n h θ<strictRankCount n h ψ := lt_of_not_ge hn
  have hK : strictRankCount n h θ<n := hlt.trans_le (strictRankCount_le n h ψ)
  have hbefore := strictRankCount_before n h ψ ⟨strictRankCount n h θ,hK⟩ hlt
  have hafter := strictRankCount_after n h θ ⟨strictRankCount n h θ,hK⟩ le_rfl
  linarith

def effectiveRankCount (n : ℕ) (h : Fin n → ℝ) (B y : ℝ) : ℕ :=
  strictRankCount n h (B+Real.exp y)

def effectiveRankLog (n : ℕ) (h : Fin n → ℝ) (B Λ y : ℝ) : ℝ :=
  rankPaddedLog n h (effectiveRankCount n h B y) B Λ

theorem effectiveRankCount_antitone (n : ℕ) (h : Fin n → ℝ) (B : ℝ) :
    Antitone (effectiveRankCount n h B) := by
  intro y z hyz
  exact strictRankCount_antitone n h (add_le_add le_rfl (Real.exp_le_exp.mpr hyz))

theorem effectiveRankCount_lt_iff (n : ℕ) (h : Fin n → ℝ) (B y : ℝ) (i : Fin n) :
    i.val<effectiveRankCount n h B y ↔ B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B) := by
  rw [effectiveRankCount,strictRankCount_lt_iff]
  constructor
  · intro hh
    have hd : 0 < rankedValue n h i-B := by linarith [Real.exp_pos y]
    exact ⟨by linarith,(Real.lt_log_iff_exp_lt hd).mpr (by linarith)⟩
  · rintro ⟨hb,hy⟩
    have he := (Real.lt_log_iff_exp_lt (sub_pos.mpr hb)).mp hy
    linarith

end
end SilverAudit.Bands
