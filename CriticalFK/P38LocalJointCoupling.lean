import CriticalFK.P38ApproximationCoupling
import CriticalFK.P38FilteredOccurrences

/-! A finite-window joint system can be coupled to arbitrarily large disk
fields while retaining its whole-plane field coordinate. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem eventually_localJoint_coupling (h : S43.U6_1a)
    {K : ℕ → LocalJointLaw} (hK : LocalJointSystem K)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      ∃ Q : ProbabilityMeasure
        (Fld (roundWindow ((j : ℝ) + 1)) × (WPField unsignedPeriod × LoopCollection)),
        (Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
          (WPField unsignedPeriod × LoopCollection))).map Prod.fst =
            gffLaw (roundWindow ((j : ℝ) + 1)) (fun _ => 0) ∧
        (Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
          (WPField unsignedPeriod × LoopCollection))).map Prod.snd =
            (K n : Measure (WPField unsignedPeriod × LoopCollection)) ∧
        (Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
          (WPField unsignedPeriod × LoopCollection))) {p | localCollection (S43.disk ((n : ℝ) + 1))
          (nestingCollectionReader (roundWindow ((j : ℝ) + 1)) 0 p.1) ≠ p.2.2} ≤
          ENNReal.ofReal ε := by
  obtain ⟨N, hN, hc⟩ := hK.comparison n (ε / 2) (by positivity)
  have hNp : 0 < N := lt_trans (by positivity) hN
  have hU (j : ℕ) : Greenian (roundWindow ((j : ℝ) + 1)) ∧
      Harmonic (points (roundWindow ((j : ℝ) + 1))) (fun _ => (0 : ℝ)) ∧
      Metric.ball (0 : ℂ) ((j : ℝ) + 1) ⊆
        points (roundWindow ((j : ℝ) + 1)) :=
    ⟨⟨⟨0, Metric.mem_ball_self (by positivity)⟩,
        LQGMetric.zbAdmissible_of_isBounded (roundWindow_boundedDisk (by positivity)).2⟩,
      (fun _ _ => InnerProductSpace.harmonicAt_const 0), Subset.rfl⟩
  have hR : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht := dirichlet_unsigned_local_tendsto 0 N hNp
    (fun j => roundWindow ((j : ℝ) + 1)) (fun _ _ => 0)
    (fun j => (j : ℝ) + 1) hU hR ⟨0, by intros; simp⟩
  rw [← roundWindow_eq_ballWin] at ht
  filter_upwards [ht.eventually_lt_const (show 0 < ε / 2 by positivity),
    hR.eventually_ge_atTop N] with j hj hNj
  let U := roundWindow ((j : ℝ) + 1)
  have hNU : roundWindow N ≤ U := Metric.ball_subset_ball hNj
  letI := LQGMetric.standardBorelSpace_distOn U
  letI := standardBorel_modField (V := ⊤) ⟨0, trivial⟩ unsignedPeriod_pos
  letI := standardBorel_modField (V := roundWindow N)
    ⟨0, Metric.mem_ball_self hNp⟩ unsignedPeriod_pos
  letI : PolishSpace LoopCollection := collection_polish
  letI : IsProbabilityMeasure (gffLaw U (fun _ => 0)) :=
    P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded
      (roundWindow_boundedDisk (by positivity)).2) 0
  have hf := (Lib.N21_2Fin.measurable_reduce unsignedPeriod).comp
    (Lib.N25_2.measurable_restrictField hNU)
  have hg : Measurable (fun p : WPField unsignedPeriod × LoopCollection =>
      localUnsignedField (roundWindow N) p.1) :=
    (measurable_localUnsignedField (roundWindow N)).comp measurable_fst
  obtain ⟨Q, h₁, h₂, hb⟩ := exists_coupling_local_eq
    (gffLaw U (fun _ => 0)) (K n : Measure _) hf hg
  have he : (K n : Measure (WPField unsignedPeriod × LoopCollection)).map
      (localUnsignedField (roundWindow N) ∘ Prod.fst) =
      (wpField unsignedPeriod).map (localUnsignedField (roundWindow N)) := by
    rw [← Measure.map_map (measurable_localUnsignedField _) measurable_fst, hK.field n]
  simp only [Function.comp_def] at he
  rw [he] at hb
  refine ⟨Q, h₁, h₂, ?_⟩
  calc
    _ ≤ _ + ENNReal.ofReal (ε / 2) :=
      hc U (roundWindow_boundedDisk (by positivity)) hNU Q h₁ h₂
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add (hb.trans (ENNReal.ofReal_le_ofReal hj.le)) le_rfl
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

#print axioms eventually_localJoint_coupling

end CriticalFK.P38
