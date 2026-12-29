import CriticalFK.P38OverlapCoupling

/-! Exact local coupling between any two sufficiently large disks. The only
geometric inputs are overlap recognition and uniform annular separation. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem exists_two_round_field_coupling {N R S ε : ℝ}
    (hN : 0 < N) (hNR : N ≤ R) (hNS : N ≤ S)
    (hR : tv ((gffLaw (roundWindow R) (fun _ => 0)).map
      (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k)))
      ((wpField unsignedPeriod).map (localUnsignedField (roundWindow N))) ≤ ε)
    (hS : tv ((gffLaw (roundWindow S) (fun _ => 0)).map
      (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k)))
      ((wpField unsignedPeriod).map (localUnsignedField (roundWindow N))) ≤ ε) :
    ∃ Q : ProbabilityMeasure (Fld (roundWindow R) × Fld (roundWindow S)),
      (Q : Measure (Fld (roundWindow R) × Fld (roundWindow S))).map Prod.fst =
        gffLaw (roundWindow R) (fun _ => 0) ∧
      (Q : Measure (Fld (roundWindow R) × Fld (roundWindow S))).map Prod.snd =
        gffLaw (roundWindow S) (fun _ => 0) ∧
      (Q : Measure (Fld (roundWindow R) × Fld (roundWindow S))) {p |
        reduceField unsignedPeriod (restrictField (roundWindow N) p.1) ≠
          reduceField unsignedPeriod (restrictField (roundWindow N) p.2)} ≤
        ENNReal.ofReal (ε + ε) := by
  letI := LQGMetric.standardBorelSpace_distOn (roundWindow R)
  letI := LQGMetric.standardBorelSpace_distOn (roundWindow S)
  letI := standardBorel_modField (V := roundWindow N)
    ⟨0, Metric.mem_ball_self hN⟩ unsignedPeriod_pos
  letI := P202.isProbability_gff
    (LQGMetric.zbAdmissible_of_isBounded (roundWindow_boundedDisk (hN.trans_le hNR)).2) 0
  letI := P202.isProbability_gff
    (LQGMetric.zbAdmissible_of_isBounded (roundWindow_boundedDisk (hN.trans_le hNS)).2) 0
  letI : IsProbabilityMeasure (wpField unsignedPeriod) := unsignedFieldLaw.property
  have hmR := (Lib.N21_2Fin.measurable_reduce unsignedPeriod).comp
    (Lib.N25_2.measurable_restrictField
      (show roundWindow N ≤ roundWindow R from Metric.ball_subset_ball hNR))
  have hmS := (Lib.N21_2Fin.measurable_reduce unsignedPeriod).comp
    (Lib.N25_2.measurable_restrictField
      (show roundWindow N ≤ roundWindow S from Metric.ball_subset_ball hNS))
  haveI : IsProbabilityMeasure ((gffLaw (roundWindow R) (fun _ => 0)).map
      (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k))) :=
    (Measure.isProbabilityMeasure_map_iff hmR.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((gffLaw (roundWindow S) (fun _ => 0)).map
      (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k))) :=
    (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((wpField unsignedPeriod).map
      (localUnsignedField (roundWindow N))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_localUnsignedField (roundWindow N)).aemeasurable).2 inferInstance
  obtain ⟨Q, h₁, h₂, hb⟩ := exists_coupling_local_eq
    (gffLaw (roundWindow R) (fun _ => 0))
    (gffLaw (roundWindow S) (fun _ => 0)) hmR hmS
  refine ⟨Q, h₁, h₂, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have ht := Lib.N25_2.tv_triangle
    (μ := (gffLaw (roundWindow R) (fun _ => 0)).map
      (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k)))
    (ν := (wpField unsignedPeriod).map (localUnsignedField (roundWindow N)))
    (ρ := (gffLaw (roundWindow S) (fun _ => 0)).map
      (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k)))
  rw [Lib.N25_2.tv_comm ((wpField unsignedPeriod).map _)] at ht
  exact ht.trans (add_le_add hR hS)

theorem large_disk_local_coupling (h : S43.U6_1a)
    (ho : OverlapRecognition) (hs : UniformAnnularSeparation)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ S ≥ R₀,
      ∀ νR νS : ProbabilityMeasure LoopCollection,
        S43.IsNestedCLE4In (S43.disk R) νR →
        S43.IsNestedCLE4In (S43.disk S) νS →
        ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
          (P : Measure (LoopCollection × LoopCollection)).map Prod.fst = νR ∧
          (P : Measure (LoopCollection × LoopCollection)).map Prod.snd = νS ∧
          (P : Measure (LoopCollection × LoopCollection))
            {p | ∃ a : NonconstantLoop, a.val.trace ⊆ S43.disk r ∧
              p.1.multiplicity a ≠ p.2.multiplicity a} ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hNr, Rsep, hsepN, hsep⟩ := hs r (ε / 6) hr (by positivity)
  have hN : 0 < N := hr.trans hNr
  obtain ⟨Rtv, htv0, htv⟩ := uniform_round_field_tv hN (by positivity : 0 < ε / 6)
  refine ⟨max Rsep Rtv, htv0.trans_le (le_max_right _ _), ?_⟩
  intro R hR S hS νR νS hνR hνS
  have hRsep : Rsep ≤ R := (le_max_left _ _).trans hR
  have hSsep : Rsep ≤ S := (le_max_left _ _).trans hS
  have hNR : N ≤ R := hsepN.le.trans hRsep
  have hNS : N ≤ S := hsepN.le.trans hSsep
  have hRd := roundWindow_boundedDisk (hN.trans_le hNR)
  have hSd := roundWindow_boundedDisk (hN.trans_le hNS)
  obtain ⟨Q, h₁, h₂, hb⟩ := exists_two_round_field_coupling hN hNR hNS
    (htv R ((le_max_right _ _).trans hR)) (htv S ((le_max_right _ _).trans hS))
  obtain ⟨P, hP₁, hP₂, hP⟩ := exists_loop_coupling_of_overlap h ho hRd hSd
    hr hNr (Metric.ball_subset_ball hNR) (Metric.ball_subset_ball hNS) Q h₁ h₂
  have heR := s43_disk_law_unique (s43DiskLaw_spec h hRd) hνR
  have heS := s43_disk_law_unique (s43DiskLaw_spec h hSd) hνS
  rw [heR] at hP₁
  rw [heS] at hP₂
  refine ⟨P, hP₁, hP₂, hP.trans ?_⟩
  calc
    _ ≤ 2 * ENNReal.ofReal (ε / 6 + ε / 6) +
        ENNReal.ofReal (ε / 6) + ENNReal.ofReal (ε / 6) :=
      add_le_add (add_le_add (mul_le_mul' le_rfl hb)
        (hsep _ hRd (Metric.ball_subset_ball hRsep)))
        (hsep _ hSd (Metric.ball_subset_ball hSsep))
    _ = ENNReal.ofReal ε := by
      rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

#print axioms large_disk_local_coupling

end CriticalFK.P38
