import CriticalFK.P1100Outline
import CriticalFK.P38CauchyLaws

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1100
open ST3 P38

theorem fieldBall_eq (n : ℕ) : P203.fieldBall n = roundWindow ((n : ℝ) + 1) := by
  apply TopologicalSpace.Opens.ext
  exact P203.points_fieldBall n

theorem annular_bound (h : S43.U6_1a) (hd : P801.StableDiskCouplings)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ n N : ℕ, r < (n : ℝ) + 1 ∧ n < N ∧ ∀ R : ℕ, N ≤ R →
      (gffLaw (roundWindow ((R : ℝ) + 1)) (fun _ => 0))
        {k | ¬ AnnularCell (roundWindow ((R : ℝ) + 1)) 0
          k 0 r ((n : ℝ) + 1)} ≤ ENNReal.ofReal ε := by
  obtain ⟨n, N, hrn, hnN, hb⟩ :=
    P1023.integer_annular_bound h hd false r ε hr hε
  refine ⟨n, N, hrn, hnN, fun R hR => ?_⟩
  have hz : P203.diskBoundary false false = 0 := by
    simp [P203.diskBoundary, S10.integerHeight]
  have he := hb R hR false
  rw [hz] at he
  convert he using 1
  rw [fieldBall_eq]

theorem integer_truncation (h : S43.U6_1a) (hd : P801.StableDiskCouplings)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n N : ℕ, ∀ R : ℕ, N ≤ R →
      levyProkhorovDist (s43ExhaustionLaw h R : Measure LoopCollection)
        ((s43ExhaustionLaw h R).map
          (localCollection (S43.disk ((n : ℝ) + 1))) : Measure _) ≤ ε := by
  obtain ⟨r, hr, hfar⟩ := sphere_outside_disk_small (ε := ε / 2) (by positivity)
  obtain ⟨n, N, _, _, hb⟩ := annular_bound h hd r ε hr hε
  refine ⟨n, N, fun R hR => ?_⟩
  have hU := roundWindow_boundedDisk (show 0 < (R : ℝ) + 1 by positivity)
  let := P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded hU.2) 0
  have hm := measurable_nestingCollectionReader_at h.1 hU.2 0
  have hl := measurable_localCollection (U := S43.disk ((n : ℝ) + 1))
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have he := levyProkhorov_map_le_of_error
    (gffLaw (roundWindow ((R : ℝ) + 1)) (fun _ => 0)) hm (hl.comp hm) hε.le
    ((annularCell_reader_distance_error_le h hU hε.le le_rfl hfar).trans (hb R hR))
  rw [← Measure.map_map hl hm] at he
  exact he

theorem exhaustion_cauchy (h : S43.U6_1a) (hd : P801.StableDiskCouplings) :
    CauchySeq (fun n => LevyProkhorov.ofMeasure (s43ExhaustionLaw h n)) := by
  let := collection_secondCountable
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := LoopCollection)
  apply Metric.cauchySeq_iff.2
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨n, N, ht⟩ := integer_truncation h hd hδ
  obtain ⟨K, hc⟩ := P1023.integer_local_coupling h hd ((n : ℝ) + 1)
    (ε / 4) (by positivity) hδ
  refine ⟨max N K, ?_⟩
  intro R hR T hT
  obtain ⟨P, h₁, h₂, hb⟩ := hc R T ((le_max_right _ _).trans hR)
    ((le_max_right _ _).trans hT)
  let f := localCollection (S43.disk ((n : ℝ) + 1))
  have htR : dist (e (s43ExhaustionLaw h R))
      (e ((s43ExhaustionLaw h R).map f)) ≤ ε / 4 := ht R ((le_max_left _ _).trans hR)
  have htT : dist (e (s43ExhaustionLaw h T))
      (e ((s43ExhaustionLaw h T).map f)) ≤ ε / 4 := ht T ((le_max_left _ _).trans hT)
  have hl : dist (e ((s43ExhaustionLaw h R).map f))
      (e ((s43ExhaustionLaw h T).map f)) ≤ ε / 4 :=
    local_law_distance_le ((n : ℝ) + 1) P h₁ h₂ hδ.le hb
  have htri := dist_triangle (e (s43ExhaustionLaw h R))
    (e ((s43ExhaustionLaw h R).map f)) (e (s43ExhaustionLaw h T))
  have htri' := dist_triangle (e ((s43ExhaustionLaw h R).map f))
    (e ((s43ExhaustionLaw h T).map f)) (e (s43ExhaustionLaw h T))
  rw [dist_comm (e ((s43ExhaustionLaw h T).map f)) (e (s43ExhaustionLaw h T))] at htri'
  change dist (e (s43ExhaustionLaw h R)) (e (s43ExhaustionLaw h T)) < ε
  linarith

theorem limitExists_of : LimitExists := by
  intro h hd
  let := collection_complete
  let := collection_secondCountable
  obtain ⟨ν, hν⟩ := exists_probability_limit_of_cauchy (s43ExhaustionLaw h)
    (exhaustion_cauchy h hd)
  exact ⟨ν, (s43_wholePlane_iff_exhaustion h ν).2 hν⟩

#print axioms limitExists_of
end CriticalFK.P1100
