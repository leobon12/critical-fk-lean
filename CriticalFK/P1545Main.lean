import CriticalFK.P1545

/-! P1545: the gap of the plan of P922, by Fubini over the gauge and the extra height. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1545

theorem reference_restrict (x : ℂ) (n : ℕ) :
    P555.ordinaryReference.map (P555.pairRestriction x n) =
      ((S15.ordinaryHeightLaw ⊤ (unitTest ⊤)).map (restrictField (S15.germWindow x n))).prod
        (S10.auxiliaryLaw.map (S10.localField (S15.germWindow x n))) := by
  have e1 : S10.auxiliaryLaw.map (S10.localField ⊤) = S10.auxiliaryLaw := by
    have e : (S10.localField ⊤ : S10.AuxiliaryField → S10.LocalAuxiliaryField ⊤) = id := funext localField_top
    rw [e]; exact Measure.map_id
  have hf : SFinite (S15.ordinaryHeightLaw ⊤ (unitTest ⊤)) := by
    unfold S15.ordinaryHeightLaw S01.pinnedReference S01.wholePlaneLaw; infer_instance
  have e2 : P555.ordinaryReference = (S15.ordinaryHeightLaw ⊤ (unitTest ⊤)).prod S10.auxiliaryLaw := by
    rw [P555.ordinaryReference, S15.ordinaryPairLaw]
    exact congrArg _ e1
  rw [e2]
  exact (Measure.map_prod_map _ _ (Lib.N2_3R.measurable_restrictField le_top) (P200.Aux.measurable_part _)).symm

/-- One safe gauge: the pair with the auxiliary field in observation coordinates. -/
theorem fixed_pair {x : ℂ} {n : ℕ} {g : I01.AffineGauge} (hg : P922.chartSafe x n g) (s : ℝ) :
    S14.arbitraryPairFieldLaw.map (fun q => P922.chartRead x n ((q, g), s)) ≪
      P555.ordinaryReference.map (P555.pairRestriction x n) := by
  have hr : 0 < P922.radius n := by unfold P922.radius; positivity
  have hcl : closure (points (S15.germWindow x n)) ⊆ Metric.closedBall x (P922.radius n) :=
    Metric.closure_ball_subset_closedBall
  have hK : IsCompact (closure (points (S15.germWindow x n))) :=
    (isCompact_closedBall x _).of_isClosed_subset isClosed_closure hcl
  have hne : (points (S15.germWindow x n)).Nonempty := ⟨x, Metric.mem_ball_self hr⟩
  have hb : g.2 ∉ closure (points (S15.germWindow x n)) := fun h => by
    have h1 := Metric.mem_closedBall'.1 (hcl h)
    exact absurd hg.2 (not_lt.2 h1)
  have hρ := Lib.N25_2Pin.mass_unitTest hne
  have hread : Measurable fun q : S14.FieldPair => P922.chartRead x n ((q, g), s) :=
    (P922.measurable_chartRead x n).comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  obtain ⟨J₀⟩ : Nonempty S10.AuxiliaryField := nonempty_of_isProbabilityMeasure S10.auxiliaryLaw
  have e : (fun q : S14.FieldPair => P922.chartRead x n ((q, g), s)) =
      Prod.map (affineRead (S15.germWindow x n) g.1 g.2 s) (S10.localField (S15.germWindow x n)) := by
    funext q
    simp only [P922.chartRead, ite_eq_left hg]
    rfl
  have mA : Measurable (affineRead (S15.germWindow x n) g.1 g.2 s) := by
    have h := (hread.comp (measurable_id.prodMk (measurable_const (a := J₀)))).fst
    rw [e] at h; exact h
  have hac : S14.arbitraryCylinderLaw.map (affineRead (S15.germWindow x n) g.1 g.2 s) ≪
      S15.ordinaryHeightLaw (S15.germWindow x n) (unitTest _) := by
    refine Measure.AbsolutelyContinuous.mk fun F hF h => ?_
    rw [measure_eq_zero_iff_ae_notMem]
    exact (ae_map_iff mA.aemeasurable hF.compl).2 (fixed_gauge hg.1 hK hb hne _ hρ s hF h)
  have hf1 : SFinite S14.arbitraryCylinderLaw := by unfold S14.arbitraryCylinderLaw; infer_instance
  have hf2 : SFinite (S15.ordinaryHeightLaw ⊤ (unitTest ⊤)) := by
    unfold S15.ordinaryHeightLaw S01.pinnedReference S01.wholePlaneLaw; infer_instance
  rw [e, reference_restrict, S14.arbitraryPairFieldLaw, ← Measure.map_prod_map _ _ mA (P200.Aux.measurable_part _)]
  exact (hac.trans (ordinary_restrict _ _)).prod Measure.AbsolutelyContinuous.rfl

theorem cylinder_ac (x : ℂ) (n : ℕ) :
    P922.cylinderLocal S14.arbitraryPairFieldLaw x n ≪
      P555.ordinaryReference.map (P555.pairRestriction x n) := by
  have hf1 : SFinite S14.arbitraryPairFieldLaw := by
    unfold S14.arbitraryPairFieldLaw S14.arbitraryCylinderLaw; infer_instance
  have hf2 : SFinite P922.heightMix := by unfold P922.heightMix; infer_instance
  have mR := P922.measurable_chartRead x n
  have mS : MeasurableSet {p : P922.ChartSample | P922.chartSafe x n p.1.2} :=
    (P922.measurableSet_chartSafe x n).preimage measurable_fst.snd
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  rw [P922.cylinderLocal, Measure.map_apply mR hA, Measure.restrict_apply (mR hA)]
  have mB := (mR hA).inter mS
  have hf3 : SFinite (S14.arbitraryPairFieldLaw.prod I01.affineGaugeLaw) := inferInstance
  rw [Measure.prod_apply_symm mB]
  refine (lintegral_congr fun s => ?_).trans lintegral_zero
  have mBs := (measurable_prodMk_right (y := s)) mB
  rw [Measure.prod_apply_symm mBs]
  refine (lintegral_congr fun g => ?_).trans lintegral_zero
  by_cases hg : P922.chartSafe x n g
  · have hread : Measurable fun q : S14.FieldPair => P922.chartRead x n ((q, g), s) :=
      mR.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    have h1 := fixed_pair hg s h
    rw [Measure.map_apply hread hA] at h1
    exact measure_mono_null (fun q hq => hq.1) h1
  · exact measure_mono_null (fun q hq => hg hq.2) measure_empty

theorem Gap4_of : P922.Gap4 := fun _ x n => cylinder_ac x n

end CriticalFK.P1545

#print axioms CriticalFK.P1545.Gap4_of
