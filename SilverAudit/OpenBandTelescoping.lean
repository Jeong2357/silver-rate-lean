-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DyadicExponentialSum

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3800000

def thresholdPotential (xs : List ℝ) (x B Λ : ℝ) : ℝ :=
  rankPaddedPotential xs.length (fun j => xs[j.val])
    (strictRankCount xs.length (fun j => xs[j.val]) (Real.exp x)) B Λ

def openLogRankBand (n : ℕ) (h : Fin n → ℝ) (L H : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0<rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Ioc L H)

def ScheduleTree.vertexOpenBand (T : ScheduleTree) (L H : ℝ) : Finset (List Bool) :=
  T.vertexPaths.filter (fun p => Real.log (T.vertexValue p) ∈ Ioc L H)

theorem strictRankCount_log_iff (n : ℕ) (h : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    i.val<strictRankCount n h (Real.exp x) ↔
      0<rankedValue n h i ∧ x<Real.log (rankedValue n h i) := by
  rw [strictRankCount_lt_iff]
  constructor
  · intro hi
    have hpos := (Real.exp_pos x).trans hi
    exact ⟨hpos,(Real.lt_log_iff_exp_lt hpos).mpr hi⟩
  · rintro ⟨hpos,hi⟩
    exact (Real.lt_log_iff_exp_lt hpos).mp hi

theorem openRankBand_telescoping (n : ℕ) (h : Fin n → ℝ) (L H : ℝ) (hLH : L≤H) (F : ℕ → ℝ) :
    (∑ i ∈ openLogRankBand n h L H,(F i.val-F (i.val+1)))=
      F (strictRankCount n h (Real.exp H))-F (strictRankCount n h (Real.exp L)) := by
  classical
  have hab := strictRankCount_antitone n h (Real.exp_le_exp.mpr hLH)
  have hid := sum_rank_between_differences n (strictRankCount n h (Real.exp H))
    (strictRankCount n h (Real.exp L)) hab (strictRankCount_le n h _) F
  have hpred : ∀ i : Fin n,
      (strictRankCount n h (Real.exp H) ≤ i.val ∧ i.val<strictRankCount n h (Real.exp L)) ↔
      (0<rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Ioc L H) := by
    intro i
    have hl := strictRankCount_log_iff n h L i
    have hh := strictRankCount_log_iff n h H i
    constructor
    · rintro ⟨hiH,hiL⟩
      obtain ⟨hpos,hlow⟩ := hl.mp hiL
      refine ⟨hpos,hlow,?_⟩
      by_contra hn
      have hi := hh.mpr ⟨hpos,lt_of_not_ge hn⟩
      omega
    · rintro ⟨hpos,hlow,hhigh⟩
      refine ⟨?_,hl.mpr ⟨hpos,hlow⟩⟩
      by_contra hn
      have hi := (hh.mp (lt_of_not_ge hn)).2
      linarith
  simp_rw [hpred] at hid
  simpa only [openLogRankBand,Finset.sum_filter] using hid

theorem ScheduleTree.sum_vertexOpenBand_rank (T : ScheduleTree) (hT : T.Cartesian) (L H : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ T.vertexOpenBand L H,f (T.vertexRank p))=
      ∑ i ∈ openLogRankBand T.schedule.length (fun j => T.schedule[j.val]) L H,f i.val := by
  classical
  apply Finset.sum_bij (fun p hp => (⟨T.vertexRank p,T.vertexRank_lt p (Finset.mem_filter.mp hp).1⟩ : Fin T.schedule.length))
  · intro p hp
    obtain ⟨hpv,hplog⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [T.vertexRank_value hT p hpv]
    exact ⟨(T.vertexValue_positive_iff hT p).mpr hpv,hplog⟩
  · intro p hp q hq heq
    exact T.vertexRank_injective (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 (congrArg Fin.val heq)
  · intro i hi
    obtain ⟨hpos,hlog⟩ := (Finset.mem_filter.mp hi).2
    let j : Fin T.schedule.length := rankOrder T.schedule.length (fun k => T.schedule[k.val]) i
    have hjpos : 0<T.schedule[j.val] := by
      change 0<max (T.schedule[j.val]) 0 at hpos
      exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
    obtain ⟨p,hp,hpi⟩ := T.vertexIndex_surjective hT j.val j.isLt hjpos
    have hσ : rankOrder T.schedule.length (fun k => T.schedule[k.val]) ⟨T.vertexRank p,T.vertexRank_lt p hp⟩=
        rankOrder T.schedule.length (fun k => T.schedule[k.val]) i := by
      rw [T.vertexRank_original p hp]
      exact Fin.ext hpi
    have hrank := (rankOrder T.schedule.length (fun k => T.schedule[k.val])).injective hσ
    have hval : T.vertexValue p=rankedValue T.schedule.length (fun k => T.schedule[k.val]) i := by
      rw [← T.vertexRank_value hT p hp,hrank]
    refine ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩,hrank⟩
    rw [hval]
    exact hlog
  · intro p hp
    rfl

theorem ScheduleTree.openBand_drop (T : ScheduleTree) (hT : T.Cartesian) (L H B Λ : ℝ)
    (hLH : L≤H) (hB : 0<B) (hBL : B<Real.exp L) :
    (∑ p ∈ T.vertexOpenBand L H,T.splitDrop p B Λ)=
      thresholdPotential T.schedule H B Λ-thresholdPotential T.schedule L B Λ := by
  unfold thresholdPotential
  rw [← openRankBand_telescoping T.schedule.length (fun j => T.schedule[j.val]) L H hLH
    (fun K => rankPaddedPotential T.schedule.length (fun j => T.schedule[j.val]) K B Λ)]
  rw [← T.sum_vertexOpenBand_rank hT L H (fun K =>
    rankPaddedPotential T.schedule.length (fun j => T.schedule[j.val]) K B Λ-
      rankPaddedPotential T.schedule.length (fun j => T.schedule[j.val]) (K+1) B Λ)]
  apply Finset.sum_congr rfl
  intro p hp
  have hpv := (Finset.mem_filter.mp hp).1
  have hpL := (Finset.mem_filter.mp hp).2.1
  have hpos := (T.vertexValue_positive_iff hT p).mpr hpv
  have hstep := hBL.trans ((Real.lt_log_iff_exp_lt hpos).mp hpL)
  exact (T.rank_drop_eq hT p hpv B Λ hB hstep).symm

theorem ScheduleTree.openBand_card_count (T : ScheduleTree) (hT : T.Cartesian) (L H : ℝ) :
    (T.vertexOpenBand L H).card ≤ strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp L) := by
  classical
  have hcard := Finset.card_le_card_of_injOn T.vertexRank
    (s:=T.vertexOpenBand L H)
    (t:=Finset.range (strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp L))) ?_ ?_
  · simpa only [Finset.card_range] using hcard
  · intro p hp
    obtain ⟨hpv,hplog⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_range.mpr
    have hpos := (T.vertexValue_positive_iff hT p).mpr hpv
    have hv := (Real.lt_log_iff_exp_lt hpos).mp hplog.1
    have hr := (strictRankCount_lt_iff T.schedule.length (fun j => T.schedule[j.val]) (Real.exp L)
      ⟨T.vertexRank p,T.vertexRank_lt p hpv⟩).mpr (by rw [T.vertexRank_value hT p hpv]; exact hv)
    exact hr
  · intro p hp q hq heq
    exact T.vertexRank_injective (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 heq

end
end SilverAudit.Bands
