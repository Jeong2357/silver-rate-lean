-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileReferenceRatios

namespace SilverAudit.Tiles
open Silver Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

abbrev RawClocks := (Fin 15 → ℝ) × ((Fin 7 → ℝ) × ℝ)
def rawReference : RawClocks := (referenceMass,referencePivot,0)
def normalizedParameters (x : RawClocks) : HighParameters.Param :=
  let M := x.1
  let K := x.2.1
  let τ := x.2.2
  ![M 4/K 0,M 3/M 3,M 4/M 3,K 1/M 3,M 5/M 3,M 6/M 3,K 2/M 3,
    M 7/M 3,K 3/M 3,M 9/M 3,K 4/M 3,M 11/M 3,K 5/M 3,M 13/M 3,K 6/M 3,τ/M 3]

theorem normalizedParameters_reference : normalizedParameters rawReference=HighParameters.reference := by
  have hq : HighParameters.rq=rho⁻¹ := by
    rw [HighParameters.rq,HighVariation.real_q,ClockSplit.q,Shallow.inverse_rho_identity]
    unfold rho
    ring
  change ![(1:ℝ)/1,1/1,1/1,rho⁻¹/1,1/1,1/1,rho⁻¹/1,
    rho⁻¹/1,rho⁻¹^2/1,rho⁻¹/1,rho⁻¹^2/1,rho⁻¹/1,rho⁻¹^2/1,rho⁻¹/1,rho⁻¹^2/1,0/1]=
    ![1,1,1,HighParameters.rq,1,1,HighParameters.rq,HighParameters.rq,HighParameters.rq*HighParameters.rq,
      HighParameters.rq,HighParameters.rq*HighParameters.rq,HighParameters.rq,HighParameters.rq*HighParameters.rq,
      HighParameters.rq,HighParameters.rq*HighParameters.rq,0]
  simp only [div_one,hq,pow_two]

theorem normalizedParameters_continuousAt : ContinuousAt normalizedParameters rawReference := by
  have hM (i : Fin 15) : ContinuousAt (fun x : RawClocks => x.1 i) rawReference :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hK (i : Fin 7) : ContinuousAt (fun x : RawClocks => x.2.1 i) rawReference :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt
  have hτ : ContinuousAt (fun x : RawClocks => x.2.2) rawReference :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hnM : rawReference.1 3 ≠ 0 := by change (1:ℝ) ≠ 0; norm_num
  have hnK : rawReference.2.1 0 ≠ 0 := by norm_num [rawReference,referencePivot]
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (hM 4).div (hK 0) hnK
  all_goals first
    | exact (hM _).div (hM 3) hnM
    | exact (hK _).div (hM 3) hnM
    | exact hτ.div (hM 3) hnM

theorem normalizedParameters_scale (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (t : ℝ)
    (ht : t ≠ 0) (hM : M 3 ≠ 0) (hK : K 0 ≠ 0) :
    normalizedParameters ((fun i => M i/t),(fun i => K i/t),1/t)=parametersFromTree M K (M 3) := by
  ext i
  fin_cases i <;> dsimp [normalizedParameters,parametersFromTree] <;> field_simp <;> ring

theorem normalizedParameters_neighborhood (ε : ℝ) (hε : 0<ε) :
    ∃ r > 0,∀ (M : Fin 15 → ℝ) (K : Fin 7 → ℝ) (τ : ℝ),
      (∀ i,|M i-referenceMass i| ≤ r) → (∀ i,|K i-referencePivot i| ≤ r) → |τ| ≤ r →
      ∀ i,|normalizedParameters (M,K,τ) i-HighParameters.reference i| ≤ ε := by
  have hev := normalizedParameters_continuousAt.tendsto.eventually
    (Metric.ball_mem_nhds (normalizedParameters rawReference) hε)
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨s/2,by positivity,fun M K τ hM hK hτ => ?_⟩
  have hMd : dist M referenceMass<s := (dist_pi_lt_iff hs).mpr (fun i => by rw [Real.dist_eq]; exact (hM i).trans_lt (by linarith))
  have hKd : dist K referencePivot<s := (dist_pi_lt_iff hs).mpr (fun i => by rw [Real.dist_eq]; exact (hK i).trans_lt (by linarith))
  have hτd : dist τ 0<s := by rw [Real.dist_eq,sub_zero]; linarith only [hτ,hs]
  have hd : dist (M,K,τ) rawReference<s := by
    rw [Prod.dist_eq,Prod.dist_eq]
    exact max_lt hMd (max_lt hKd hτd)
  have hh := hball hd
  change dist (normalizedParameters (M,K,τ)) (normalizedParameters rawReference)<ε at hh
  rw [normalizedParameters_reference] at hh
  exact fun i => ((dist_pi_lt_iff hε).mp hh i).le

/-- Actual good signed tree clocks enter any prescribed high-lemma
neighborhood uniformly; no clock-nearness assumption is required. -/
theorem actual_high_clock_neighborhood (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
      ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
        2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
        (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
        (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
        ∀ i,|actualParameters T v (clockMass T v 3) i-HighParameters.reference i| ≤ ε := by
  obtain ⟨C,δ0,hC,hδ0,hδhalf,hratios⟩ := actual_reference_ratios
  obtain ⟨r,hr,hbox⟩ := normalizedParameters_neighborhood ε hε
  let δ := min δ0 (min (r/C) r)
  have hδ : 0<δ := lt_min hδ0 (lt_min (div_pos hr hC) hr)
  refine ⟨δ,hδ,(min_le_left _ _).trans hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hη0 : η ≤ δ0 := hηδ.trans (min_le_left _ _)
  have hηr : η ≤ r := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCη : C*η ≤ r := by
    have hh := (le_div_iff₀ hC).mp (hηδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [hh]
  have hh := hratios T v B Λ η hB hΛ hη hη0 hv hgood hpad
  have hroot : T.IsGood v B Λ η := by simpa using hgood [] (by simp)
  have ht : 0<T.vertexValue v-B := sub_pos.mpr hroot.1
  have hτ : |1/(T.vertexValue v-B)| ≤ r := by
    rw [abs_of_nonneg (div_nonneg (by norm_num) ht.le)]
    have hp : B/(T.vertexValue v-B) ≤ η := by simpa using hpad [] (by simp)
    exact ((div_le_div_of_nonneg_right (show (1:ℝ) ≤ B by linarith) ht.le).trans hp).trans hηr
  have hb := hbox (fun i => clockMass T v i/(T.vertexValue v-B))
    (fun i => clockPivot T v i/(T.vertexValue v-B)) (1/(T.vertexValue v-B))
    (fun i => (hh.1 i).trans hCη) (fun i => (hh.2 i).trans hCη) hτ
  have hK : clockPivot T v 0 ≠ 0 := (clockPivot_positive T v B Λ η hB hΛ
    (by linarith [hη0.trans hδhalf]) hgood 0).ne'
  rw [normalizedParameters_scale _ _ _ ht.ne' (clockMass_positive T v 3).ne' hK] at hb
  exact hb

end
end SilverAudit.Tiles
