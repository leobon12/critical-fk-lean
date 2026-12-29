import CriticalFK.P368Length
import CriticalFK.P363Measurable
import CriticalFK.I01StatementsOrdinaryVersions
import CriticalFK.I01DefsActualVisits

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P569

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {O : Window} (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Membership of a compact curve in an open window is Borel. -/
theorem curve_range_measurable {U : Set O} (hU : IsOpen U) :
    MeasurableSet {γ : C(unitInterval, O) | ∀ t, γ t ∈ U} := by
  simpa only [Set.MapsTo, mem_univ, true_implies] using
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := unitInterval)) hU).measurableSet

/-- Internal-distance infima are completed-measurable, including on junk metrics.
The strict sublevels are projections of Borel sets of curves. -/
theorem internal_aemeasurable {d : Ω → P02.Distance O} (hd : Measurable d)
    {U : Set O} (hU : IsOpen U) {p q : Ω → O} (hp : Measurable p) (hq : Measurable q) :
    AEMeasurable (fun ω => P02.internalDistance (d ω) U (p ω) (q ω)) μ := by
  apply NullMeasurable.aemeasurable
  apply measurable_of_Iio
  intro r
  let B : Set (Ω × C(unitInterval, O)) := {z | z.2 0 = p z.1 ∧ z.2 1 = q z.1 ∧
    (∀ t, z.2 t ∈ U) ∧ P02.curveLength (d z.1) z.2 < r}
  have hB : MeasurableSet B := by
    refine (measurableSet_eq_fun ?_ (hp.comp measurable_fst)).inter
      ((measurableSet_eq_fun ?_ (hq.comp measurable_fst)).inter
      ((measurable_snd (curve_range_measurable hU)).inter ?_))
    · exact (continuous_eval_const (0 : unitInterval)).measurable.comp measurable_snd
    · exact (continuous_eval_const (1 : unitInterval)).measurable.comp measurable_snd
    · exact measurableSet_lt (P368.measurable_insert P368.length_measurable hd) measurable_const
  have he : (fun ω => P02.internalDistance (d ω) U (p ω) (q ω)) ⁻¹' Iio r = Prod.fst '' B := by
    ext ω
    simp only [mem_preimage, mem_Iio, P02.internalDistance, iInf_lt_iff]
    constructor
    · rintro ⟨γ, h0, h1, hU, hlt⟩
      exact ⟨(ω, γ), ⟨h0, h1, hU, hlt⟩, rfl⟩
    · rintro ⟨⟨ω', γ⟩, ⟨h0, h1, hU, hlt⟩, rfl⟩
      exact ⟨γ, h0, h1, hU, hlt⟩
  exact he ▸ P368.null_projection μ hB

/-- Distance to an arbitrary Borel target is completed-measurable. -/
theorem exit_aemeasurable {d : Ω → P02.Distance O} (hd : Measurable d)
    {U A : Set O} (hU : IsOpen U) (hA : MeasurableSet A)
    {p : Ω → O} (hp : Measurable p) :
    AEMeasurable (fun ω => ⨅ q ∈ A, P02.internalDistance (d ω) U (p ω) q) μ := by
  apply NullMeasurable.aemeasurable
  apply measurable_of_Iio
  intro r
  let B : Set (Ω × C(unitInterval, O)) := {z | z.2 0 = p z.1 ∧ z.2 1 ∈ A ∧
    (∀ t, z.2 t ∈ U) ∧ P02.curveLength (d z.1) z.2 < r}
  have hB : MeasurableSet B := by
    refine (measurableSet_eq_fun ?_ (hp.comp measurable_fst)).inter
      ((?_ : MeasurableSet {z : Ω × C(unitInterval, O) | z.2 1 ∈ A}).inter
      ((measurable_snd (curve_range_measurable hU)).inter ?_))
    · exact (continuous_eval_const (0 : unitInterval)).measurable.comp measurable_snd
    · exact ((continuous_eval_const (1 : unitInterval)).measurable.comp measurable_snd) hA
    · exact measurableSet_lt (P368.measurable_insert P368.length_measurable hd) measurable_const
  have he : (fun ω => ⨅ q ∈ A, P02.internalDistance (d ω) U (p ω) q) ⁻¹' Iio r = Prod.fst '' B := by
    ext ω
    simp only [mem_preimage, mem_Iio, P02.internalDistance, iInf_lt_iff, mem_image, B, mem_ofPred_eq,
      Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨q, hq, γ, hγ0, hγ1, hγU, hlen⟩
      exact ⟨γ, hγ0, hγ1 ▸ hq, hγU, hlen⟩
    · rintro ⟨γ, hγ0, hγA, hγU, hlen⟩
      exact ⟨γ 1, hγA, γ, hγ0, rfl, hγU, hlen⟩
  exact he ▸ P368.null_projection μ hB

/-- The continuous draw reader also supplies its vertex evaluations. -/
theorem ordinary_reader_of (hv : I01.Comparison_versions)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω) (i : ℤ) :
    S17.MeasurableReader (x.val.passage ξ.val i) := by
  have : Countable I01.WalkCode := Function.Injective.countable
    (f := fun w : I01.WalkCode => (w.start, w.steps)) (by
      rintro ⟨s, a⟩ ⟨t, b⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl)
  have hv' := (hv ξ D hD Ω x.val x.property.1 x.property.2).2.1 i
  refine ⟨fun _ => inferInstance, fun j w => (hv' j w).1,
    fun j w => (hv' j w).2.1, ?_, ?_⟩
  · intro j w t
    exact (continuous_eval_const t).measurable.comp (hv' j w).2.2
  · intro j w a
    exact (continuous_eval_const _).measurable.comp (hv' j w).2.2

/-- Certificates in any open witness window, rather than only basis windows. -/
theorem certificate_measurable {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Type*}
    {E : S17.PassageData Ω O W} (hE : S17.MeasurableReader E)
    {U : Set O} (hU : IsOpen U) (p q : O) :
    Measurable (fun ω => S17.F_U E ω U p q) := by
  apply measurable_of_Iio
  intro r
  exact (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    (P363.measurableSet_F_U_lt hE hU r)

#print axioms internal_aemeasurable
#print axioms exit_aemeasurable
#print axioms ordinary_reader_of
#print axioms certificate_measurable
end CriticalFK.P569
