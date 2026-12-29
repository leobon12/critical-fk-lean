import CriticalFK.P923Laws

/-! P923: Fubini over the heights. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P923
open MoT.S03F1 MoT.S11ZG MoT.Anc S10 P555

variable {x : ℂ} {L : Set FieldPair}

theorem psi_eq (x : ℂ) (c d : ℝ) (p : PlaneField × PlaneField) :
    psi x c d p = (shift (mv x p.1) c, reduceField commonPeriod (shift (mv x p.2) d)) := rfl

attribute [local irreducible] psi mv

theorem null_of (hLm : MeasurableSet L) (h : ∀ c d, two (psi x c d ⁻¹' L) = 0) : ordinaryReference L = 0 := by
  have hW : IsProbabilityMeasure S01.wholePlaneLaw := P53.wholePlane_probability
  have hH : SFinite (S15.ordinaryHeightLaw ⊤ (unitTest ⊤)) := by
    unfold S15.ordinaryHeightLaw S01.pinnedReference; infer_instance
  have hA : SFinite (auxiliaryLaw.map (localField ⊤)) := inferInstance
  have mr : Measurable fun q : (PlaneField × ℝ) × (PlaneField × ℝ) =>
      psi x q.2.2 (commonPeriod * q.1.2) (q.2.1, q.1.1) :=
    Measurable.comp (g := fun q : (PlaneField × PlaneField) × (ℝ × ℝ) => psi x q.2.1 q.2.2 q.1)
      (f := fun q : (PlaneField × ℝ) × (PlaneField × ℝ) => ((q.2.1, q.1.1), (q.2.2, commonPeriod * q.1.2)))
      (measurable_psi x) ((measurable_snd.fst.prodMk measurable_fst.fst).prodMk
      (measurable_snd.snd.prodMk (measurable_fst.snd.const_mul _)))
  -- the field and its height, for almost every field and phase of the second kind
  have key : ∀ᵐ q ∂S01.wholePlaneLaw.prod phaseLaw, ∀ᵐ r ∂S01.wholePlaneLaw.prod (volume : Measure ℝ),
      psi x r.2 (commonPeriod * q.2) (r.1, q.1) ∉ L := by
    have hm := P35.measurableSet_fibre (S01.wholePlaneLaw.prod (volume : Measure ℝ)) mr hLm
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    refine (Measure.ae_ae_comm hm).2 (ae_of_all _ fun u => ?_)
    refine (Measure.ae_ae_comm (p := fun (g : PlaneField) (r : PlaneField × ℝ) =>
      psi x r.2 (commonPeriod * u) (r.1, g) ∉ L) ?_).2 ?_
    · exact (mr.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) hLm.compl
    have m3 : Measurable fun s : (PlaneField × ℝ) × PlaneField => psi x s.1.2 (commonPeriod * u) (s.1.1, s.2) :=
      mr.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
    have h3 := P35.measurableSet_fibre S01.wholePlaneLaw m3 hLm
    refine (Measure.ae_prod_iff_ae_ae h3).2 ?_
    refine (Measure.ae_ae_comm h3).2 (ae_of_all _ fun c => ?_)
    have h4 : ∀ᵐ p ∂S01.wholePlaneLaw.prod S01.wholePlaneLaw, psi x c (commonPeriod * u) p ∉ L :=
      measure_eq_zero_iff_ae_notMem.1 (h c (commonPeriod * u))
    exact Measure.ae_ae_of_ae_prod h4
  change ((S15.ordinaryHeightLaw ⊤ (unitTest ⊤)).prod (auxiliaryLaw.map (localField ⊤))) L = 0
  rw [Measure.prod_apply_symm hLm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hLm), aux_eq x]
  have mR : Measurable fun p : PlaneField × ℝ =>
      reduceField commonPeriod (shift (mv x p.1) (commonPeriod * p.2)) :=
    (Lib.N21_2Fin.measurable_reduce _).comp ((Lib.N25_2.measurable_shiftMap (V := ⊤)).comp
      (((measurable_mv x).comp measurable_fst).prodMk (measurable_snd.const_mul _)))
  refine (ae_map_iff mR.aemeasurable
    (measurable_measure_prodMk_right hLm (measurableSet_singleton 0))).2 ?_
  refine key.mono fun q hq => ?_
  simp only [psi_eq] at hq
  exact height_null x (measurable_prodMk_right hLm) (Measure.ae_ae_of_ae_prod hq)

end CriticalFK.P923
