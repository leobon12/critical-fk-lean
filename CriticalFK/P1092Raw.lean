import CriticalFK.P1092Outline

/-! Quantitative couplings of the original field marginals, before the
retained interior Markov property is imposed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1092
open S10 P801 P1022 P203 Lib.N25_2

theorem measurable_fieldAgreement {n R T : ℕ} (hnR : n ≤ R) (hnT : n ≤ T) :
    MeasurableSet (FieldAgreement n R T) := by
  letI := local_auxiliary_standardBorel (fieldBall n) (fieldBall_nonempty n)
  exact measurableSet_eq_fun
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp
      ((measurable_restrictField (fieldBall_mono hnR)).comp measurable_fst))
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp
      ((measurable_restrictField (fieldBall_mono hnT)).comp measurable_snd))

theorem aligned_of_agreement {n R T : ℕ} (hnR : n ≤ R) (hnT : n ≤ T)
    {x : DiskPair R T} (hx : x ∈ FieldAgreement n R T) :
    Nonempty (AlignedRealLift (fieldBall R) (fieldBall T) (fieldBall n) x.1 x.2) := by
  obtain ⟨s, hs⟩ := Lib.N21_2Fin.reduce_eq_iff.mp hx
  exact ⟨⟨fieldBall_mono hnR, fieldBall_mono hnT, s, hs⟩⟩

theorem rawCouplings : RawCouplings := by
  intro p n ε hε
  let μ (e : Bool) (R : ℕ) :=
    (gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map (fun h =>
      reduceField commonPeriod (restrictField (fieldBall n) h))
  let ρ := auxiliaryLaw.map (localField (fieldBall n))
  have (e : Bool) (R : ℕ) : IsProbabilityMeasure
      (gffLaw (fieldBall R) (fun _ => diskBoundary p e)) :=
    P201.gff_prob (fieldBall_boundedDisk R).2 _
  have (e : Bool) (R : ℕ) : IsFiniteMeasure (μ e R) := by
    dsimp [μ]; infer_instance
  letI := auxiliaryLaw_probability
  haveI : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hh (e : Bool) : ∀ᶠ R in atTop, tv (μ e R) ρ < ε / 2 :=
    (fieldBall_localField_tendsto (fun _ => diskBoundary p e) n).eventually_lt_const
      (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hh false).and (hh true))
  refine ⟨max (n + 1) N, (by omega), ?_⟩
  intro R T hR hT e f
  have hnR : n ≤ R := by omega
  have hnT : n ≤ T := by omega
  have hR' : tv (μ e R) ρ < ε / 2 := by
    cases e
    · exact (hN R (by omega)).1
    · exact (hN R (by omega)).2
  have hT' : tv (μ f T) ρ < ε / 2 := by
    cases f
    · exact (hN T (by omega)).1
    · exact (hN T (by omega)).2
  letI := LQGMetric.standardBorelSpace_distOn (fieldBall R)
  letI := LQGMetric.standardBorelSpace_distOn (fieldBall T)
  letI := local_auxiliary_standardBorel (fieldBall n) (fieldBall_nonempty n)
  obtain ⟨Q, hQ₁, hQ₂, hb⟩ := P38.exists_coupling_local_eq
    (gffLaw (fieldBall R) (fun _ => diskBoundary p e))
    (gffLaw (fieldBall T) (fun _ => diskBoundary p f))
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp
      (measurable_restrictField (fieldBall_mono hnR)))
    ((Lib.N21_2Fin.measurable_reduce commonPeriod).comp
      (measurable_restrictField (fieldBall_mono hnT)))
  refine ⟨Q, ⟨Q.prop, hQ₁, hQ₂⟩, hb.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  change tv (μ e R) (μ f T) ≤ ε
  have ht : tv (μ e R) (μ f T) ≤ tv (μ e R) ρ + tv ρ (μ f T) := tv_triangle
  rw [tv_comm ρ] at ht
  linarith

#print axioms rawCouplings
end CriticalFK.P1092
