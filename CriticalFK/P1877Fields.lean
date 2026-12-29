import CriticalFK.P567Shift
import CriticalFK.P1465Metric
import CriticalFK.P1877Tools

/-! P1877: the facts about the reference metric which hold for almost all fields, stated under the law of the two fields itself. The
law of the field is locally absolutely continuous, so the clauses of `P02.L2_10` apply on the space of fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}

theorem fields_measurable (hx : IsOrdinaryExtraction x) : Measurable (ordinaryFields x) :=
  P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1

/-- A probability measure; the other case is the junk value of the companion kernel. -/
theorem law_cases (hx : IsOrdinaryExtraction x) : fieldLaw x = 0 ∨ IsProbabilityMeasure (fieldLaw x) := by
  have : IsProbabilityMeasure x.law := hx.2.1
  have hl : Measurable x.limit := hx.2.2.2.1
  rcases P513.companion_cases with h | h
  · right
    have : IsProbabilityMeasure (ordinaryFieldLaw x) := by rw [P513.fieldLaw_eq x hl]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (fields_measurable hx).aemeasurable).2 this
  · left
    have : IsFiniteKernel fieldCompanionKernel := by rw [h]; infer_instance
    have h0 : ordinaryFieldLaw x = 0 := by
      rw [P513.fieldLaw_eq x hl, P705.paintedKernel_zero _ h]
      ext s hs
      simp
    rw [fieldLaw, h0, Measure.map_zero]

/-- It is enough to work with a probability measure. -/
theorem of_prob (hx : IsOrdinaryExtraction x) {p : FieldPair → Prop} (h : IsProbabilityMeasure (fieldLaw x) → ∀ᵐ F ∂fieldLaw x, p F) :
    ∀ᵐ F ∂fieldLaw x, p F := by
  rcases law_cases hx with h0 | h1
  · rw [h0]; simp
  · exact h h1

theorem fieldLaw_ac (hx : IsOrdinaryExtraction x) :
    P02.LocallyAC prototypeChart.1 (fieldLaw x) (fun F => restrictField prototypeChart.1 F.1) := by
  have h := P46.sampledPlane_locallyAC P02.L2_10_of P1437.sphere_area_input
  have hm : Measurable fun F : FieldPair => restrictField prototypeChart.1 F.1 :=
    (Lib.N25_2.measurable_restrictField le_top).comp measurable_fst
  refine ⟨hm, fun z hz => ?_⟩
  obtain ⟨r, hr, hs, μ, h1, h2, h3⟩ := h.2 z hz
  refine ⟨r, hr, hs, μ, h1, h2, fun N hN => ?_⟩
  obtain ⟨N', hNN, hN', h0⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null hNN ?_
  have hsub : P02.disk z r ≤ prototypeChart.1 := Metric.ball_subset_closedBall.trans hs
  have hq (U : Window) (hU : P02.disk z r ≤ U) :
      Measurable fun f : Fld U => P02.moduloConstants (P02.disk z r) (restrictField (P02.disk z r) f) :=
    P02.measurable_moduloConstants.comp (Lib.N25_2.measurable_restrictField hU)
  have h4 := h3 h0
  have h4 : (ST2.Pcrit : Measure ST2.State) ((fun s => P02.moduloConstants (P02.disk z r) (restrictField (P02.disk z r)
      (restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1)))) ⁻¹' N') = 0 := by
    have hm1 : Measurable fun s : ST2.State => P02.moduloConstants (P02.disk z r) (restrictField (P02.disk z r)
        (restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1))) := (hq S01.sampledPlaneWindow hsub).comp h.1
    exact (Measure.map_apply hm1 hN').symm.trans h4
  have h5 : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), P02.moduloConstants (P02.disk z r) (restrictField (P02.disk z r)
      (restrictField S01.sampledPlaneWindow (ST2.localField 2 s.1))) ∉ N' := by
    rw [ae_iff]; simpa [preimage] using h4
  have hm2 : Measurable fun F : FieldPair => P02.moduloConstants (P02.disk z r) (restrictField (P02.disk z r)
      (restrictField prototypeChart.1 F.1)) := (hq prototypeChart.1 hsub).comp hm
  refine (Measure.map_apply hm2 hN').trans ?_
  rw [fieldLaw, Measure.map_apply (fields_measurable hx) (hm2 hN')]
  have h6 := P1465.field_ae hx (P546.state_ae hx h5)
  rw [ae_iff] at h6
  refine measure_mono_null (fun ω hω => ?_) h6
  change ¬ ¬ _
  rw [not_not]
  have hω' : P02.moduloConstants (P02.disk z r) (restrictField (P02.disk z r) (restrictField prototypeChart.1 (x.field ω.1))) ∈ N' := hω
  have e : restrictField prototypeChart.1 (x.field ω.1) =
      shift (restrictField prototypeChart.1 (ST2.localField 2 (x.state ω.1).1)) (x.height ω.1) := by
    rw [OrdinaryData.field, P02.restrictField_shift_general le_top]
  rw [e, P02.restrictField_shift_general hsub, P02.moduloConstants_shift] at hω'
  exact hω'

variable {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}

/-- The reference metric of almost every field is a length metric. -/
theorem length_ae (hD : ST2.IsCriticalDG ξ D) (hx : IsOrdinaryExtraction x) :
    ∀ᵐ F ∂fieldLaw x, P02.IsLocalLengthMetric (P569.fieldMetric ξ D F.1) :=
  of_prob hx fun _ => (P02.L2_10_of.2 ξ D hD).1.local_length (fieldLaw x) prototypeChart.1 _ (fieldLaw_ac hx)

/-- Internal distances in an open set are measurable functions of the field, for almost every field. -/
theorem local_ae (hD : ST2.IsCriticalDG ξ D) (hx : IsOrdinaryExtraction x) {S : Set Chart} (hS : IsOpen S) :
    ∀ᵐ F ∂fieldLaw x, ∀ a b : Chart, P02.internalDistance (P569.fieldMetric ξ D F.1) S a b = P1465.localDist ξ D S hS F.1 (a, b) := by
  refine of_prob hx fun _ => ?_
  have hO : (P1465.win S hS : Set ℂ) ⊆ prototypeChart.1 := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hset : {z : Chart | z.1 ∈ (P1465.win S hS : Set ℂ)} = S := by
    ext z
    exact ⟨fun ⟨u, hu, he⟩ => Subtype.ext he ▸ hu, P1465.mem_win hS⟩
  filter_upwards [(P02.L2_10_of.2 ξ D hD).1.restriction (fieldLaw x) prototypeChart.1 (P1465.win S hS) hO _ (fieldLaw_ac hx)] with F h a b
  by_cases hab : a ∈ S ∧ b ∈ S
  · rw [P1465.localDist, dite_eq_left hab]
    have h1 := h ⟨a.1, P1465.mem_win hS hab.1⟩ ⟨b.1, P1465.mem_win hS hab.2⟩
    rw [hset, P02.restrictField_restrict hO le_top] at h1
    exact h1
  · rw [P1465.localDist, dite_eq_right hab]
    refine le_antisymm le_top (le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_)
    exact absurd ⟨h0 ▸ hp 0, h1 ▸ hp 1⟩ hab

/-- A smooth function added to the field changes the metric by its weight. -/
theorem weighted_ae (hD : ST2.IsCriticalDG ξ D) (hx : IsOrdinaryExtraction x) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ᵐ F ∂fieldLaw x, P569.Weighted ξ.val f (P569.fieldMetric ξ D F.1) (P569.fieldMetric ξ D (F.1 + regular ⊤ f)) := by
  refine of_prob hx fun _ => ?_
  filter_upwards [(P02.L2_10_of.2 ξ D hD).1.weyl (fieldLaw x) prototypeChart.1 _ (fieldLaw_ac hx) f hf] with F h a b
  have e : restrictField prototypeChart.1 (F.1 + regular ⊤ f) =
      restrictField prototypeChart.1 F.1 + regular prototypeChart.1 f := P569.restrict_add hf.continuous _
  change S02.localMetric ξ D prototypeChart.1 (restrictField prototypeChart.1 (F.1 + regular ⊤ f)) (a, b) = _
  rw [e]; exact h a b

/-- A constant added to the field multiplies the metric. -/
theorem shift_metric (hD : ST2.IsCriticalDG ξ D) (h : PlaneField) (b : ℝ) (S : Set Chart) (y z : Chart) :
    P02.internalDistance (P569.fieldMetric ξ D (shift h b)) S y z =
      ENNReal.ofReal (Real.exp (ξ.val * b)) * P02.internalDistance (P569.fieldMetric ξ D h) S y z := by
  have e : P569.fieldMetric ξ D (shift h b) = P02.mulDistance (ENNReal.ofReal (Real.exp (ξ.val * b))) ENNReal.ofReal_ne_top
      (P569.fieldMetric ξ D h) := by
    unfold P569.fieldMetric
    rw [P02.restrictField_shift_general le_top, P548.localMetric_shift hD]
  rw [e, P02.internalDistance_mulDistance]
  · exact (by simp [Real.exp_pos])

end CriticalFK.P1877
