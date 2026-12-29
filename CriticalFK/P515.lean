import CriticalFK.P515Ring
import CriticalFK.I01StatementsRawFlows
import CriticalFK.I01StatementsChartReadouts
import CriticalFK.I01StatementsDiagonal

/-! P515: the calculus of the ring drawn in the uniformized random map (pp. 138, 142, 143):
positive finite extremal length, its measurability, measurable near-optimal flows, the prototype
measurement, and quantiles which depend on the finite stage only. No hypotheses. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P515
open CriticalFK.S15 CriticalFK.I01

section Actual
variable {Ω : Type} [MeasurableSpace Ω]

theorem prototype_injective : Function.Injective prototypeAnnulus := fun z w h =>
  Subtype.ext (add_left_cancel (OnePoint.coe_injective (h :
    (pt (10 + z.val) : ST1.Sphere) = pt (10 + w.val))))

theorem rawAnnulus_jordan (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : (rawAnnulus x j ω).Jordan :=
  (primaryCoordinate x.primary ω j).injective.comp prototype_injective

/-- The ring of a chart. -/
def ringOf (f : SphereContinuous) : JordanRing ST1.Sphere := ⟨f.comp prototypeAnnulus⟩

theorem measurable_ringOf : @Measurable _ _ (borel SphereContinuous) _ ringOf := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have _ : BorelSpace SphereContinuous := ⟨rfl⟩
  let _ : MeasurableSpace C(ClosedRing, ST1.Sphere) := borel _
  have _ : BorelSpace C(ClosedRing, ST1.Sphere) := ⟨rfl⟩
  have h : Measurable fun f : SphereContinuous => f.comp prototypeAnnulus :=
    (ContinuousMap.continuous_precomp prototypeAnnulus).measurable
  exact measurable_comap_iff.2 h

theorem measurable_rawAnnulus {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) (j : ℕ) :
    Measurable (rawAnnulus x j) :=
  @Measurable.comp _ _ _ _ (borel SphereContinuous) _ _ _ measurable_ringOf (hx.2.1 j).1

theorem raw_probability {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) :
    IsProbabilityMeasure x.primary.law := hx.1.1.1.2.2.1.1

theorem rawPrototype_measurement (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) :
    (rawPrototype x).measurement j ω = extremalLength roundArea (rawAnnulus x j ω).through := by
  have h : ∃ k : ℕ, k = 0 := ⟨0, rfl⟩
  have e : firstCandidate (fun k : ℕ => k = 0) = some 0 := by
    obtain ⟨k, hk⟩ : ∃ k, firstCandidate (fun k : ℕ => k = 0) = some k := by
      unfold firstCandidate
      exact ⟨_, dite_eq_left h⟩
    have hk0 : k = 0 := firstCandidate_spec (valid := fun k : ℕ => k = 0) hk
    rw [hk, hk0]
  change prototypeMeasurement (fun k : ℕ => k = 0) _ = _
  unfold prototypeMeasurement
  rw [e]
  rfl

theorem rawPrototype_law {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) :
    (rawPrototype x).law = x.primary.law := by
  have := raw_probability hx
  change weightedPrototype x.primary.law (fun _ => 1) = _
  simp [weightedPrototype]

end Actual

/-- Spherical Jordan-annulus API, p. 138. -/
theorem SphereAnnulusAPI_of : CriticalFK.I01.SphereAnnulusAPI := by
  refine ⟨EL_pos_fin, (sphere_ring_flow (fun a : {a : JordanRing ST1.Sphere // a.Jordan} => a.1)
    measurable_subtype_coe fun a => a.2).1, fun Ω _ x hx => ?_⟩
  choose F hF h using fun j =>
    (sphere_ring_flow (rawAnnulus x j) (measurable_rawAnnulus hx j) (rawAnnulus_jordan x j)).2
  refine ⟨F, hF, fun j ω => ⟨(h j ω).1, (h j ω).2.1, ?_⟩⟩
  obtain ⟨σ, h1, h2⟩ := (h j ω).2.2
  exact ⟨σ, h1, h2.le.trans (le_mul_of_one_le_left zero_le one_le_two)⟩

/-- The selected finite flows are flows, p. 138. -/
theorem RawFlowRealization_of : CriticalFK.I01.RawFlowRealization :=
  CriticalFK.I01.RawFlowRealization_of SphereAnnulusAPI_of

/-- D8.3-prototype, pp. 142, 143. -/
theorem D8_3_prototype_realized_of : CriticalFK.I01.D8_3_prototype_realized := by
  intro Ω _ x hx
  refine ⟨by rw [rawPrototype_law hx]; exact raw_probability hx, fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [show (rawPrototype x).measurement j = _ from funext (rawPrototype_measurement x j)]
    exact (sphere_ring_flow (rawAnnulus x j) (measurable_rawAnnulus hx j)
      (rawAnnulus_jordan x j)).1
  · refine Eventually.of_forall fun ω => ?_
    rw [rawPrototype_measurement]
    exact EL_pos_fin _ (rawAnnulus_jordan x j ω)
  · have h : ∀ j, {ω | ¬ ∃ k, (rawPrototype x).comparison j ω k} = ∅ := fun j => by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact ⟨0, rfl⟩
    simp only [h, measure_empty]
    exact tendsto_const_nhds

/-- Raw quantile transport, p. 143. -/
theorem RawQuantileTransport_of : CriticalFK.I01.RawQuantileTransport := by
  classical
  intro Ω Ω' _ _ x y r hx hy hxy ε
  -- the measurement is one Borel function of the finite stage
  let _ : MeasurableSpace SphereContinuous := borel _
  have _ : BorelSpace SphereContinuous := ⟨rfl⟩
  let J : Set SphereContinuous := {f | (ringOf f).Jordan}
  let m : SphereContinuous → ℝ≥0∞ := fun f => extremalLength roundArea (ringOf f).through
  have hc : ∀ {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω),
      (rawPrototype x).measurement j ω = m (rawStage x j ω).2.1.1 := fun x j ω =>
    rawPrototype_measurement x j ω
  have hJ : MeasurableSet J := by
    let _ : MeasurableSpace C(ClosedRing, ST1.Sphere) := borel _
    have _ : BorelSpace C(ClosedRing, ST1.Sphere) := ⟨rfl⟩
    have h1 : Measurable fun f : SphereContinuous => f.comp prototypeAnnulus :=
      (ContinuousMap.continuous_precomp prototypeAnnulus).measurable
    exact h1 measurableSet_injective_sphere
  have hm : Measurable fun f : J => m f.1 :=
    (sphere_ring_flow (fun f : J => ringOf f.1) (measurable_ringOf.comp measurable_subtype_coe)
      fun f => f.2).1
  have hmJ : ∀ B : Set ℝ≥0∞, MeasurableSet B → MeasurableSet {f | f ∈ J ∧ m f ∈ B} := by
    intro B hB
    have : {f | f ∈ J ∧ m f ∈ B} = Subtype.val '' ((fun f : J => m f.1) ⁻¹' B) := by
      ext f; simp [and_comm]
    rw [this]; exact hJ.subtype_image (hm hB)
  have hp : Measurable fun s : RawStage => s.2.1.1 := measurable_snd.fst.fst
  -- the law of the measurement
  have hlaw : ∀ {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (j : ℕ),
      Measurable (rawStage x j) → ∀ t : ℝ≥0∞,
      x.primary.law {ω | (rawPrototype x).measurement j ω ≤ t} =
        x.primary.law.map (rawStage x j) {s | s.2.1.1 ∈ J ∧ m s.2.1.1 ∈ Iic t} := by
    intro Ω _ x j hs t
    refine Eq.trans ?_ (Measure.map_apply (μ := x.primary.law) hs
      (hp (hmJ (Iic t) measurableSet_Iic))).symm
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, hc]
    exact ⟨fun h => ⟨rawAnnulus_jordan x j ω, h⟩, fun h => h.2⟩
  funext j
  obtain ⟨h1, h2, h3⟩ := hxy.2 j
  simp only [Function.comp, Prototype.quantile, lowerQuantile, rawPrototype_law hx,
    rawPrototype_law hy, hlaw y j h2, hlaw x (r j) h1, h3]

end CriticalFK.P515

#print axioms CriticalFK.P515.SphereAnnulusAPI_of
#print axioms CriticalFK.P515.RawFlowRealization_of
#print axioms CriticalFK.P515.D8_3_prototype_realized_of
#print axioms CriticalFK.P515.RawQuantileTransport_of
