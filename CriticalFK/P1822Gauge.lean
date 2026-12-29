import CriticalFK.P1822Defs

/-! P1822: the sides of loops of a given area, in the chart `marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1822
open I01 P701
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- The chart `marks` moves the sides of area A to the sides of area A. -/
theorem sides_gauge {y : S09.SphereSample} (hy : P705.GoodSample y) (h : ℝ) (A : ℝ≥0∞) :
    sidesOf (gaugeTarget .marks y) h A = gaugeMap .marks y '' sidesOf y.1 h A := by
  let g : ST1.Sphere ≃ₜ ST1.Sphere := S16.prescribedNormalization y.2
  have hg : gaugeMap .marks y = g := ite_eq_left rfl
  have ht : gaugeTarget .marks y = (ST2.resampledState y.1.1 y.2,ST3.mapCollection g y.1.2) := ite_eq_left rfl
  rw [hg, ht]
  have mass (S : Set ST1.Sphere) : ((ST2.resampledState y.1.1 y.2).2 : Measure ST1.Sphere) (g '' S) =
      (y.1.1.2 : Measure ST1.Sphere) S := by
    rw [P49.resampledState_area]
    change Measure.map g _ _ = _
    rw [show (g : ST1.Sphere → ST1.Sphere) = g.toMeasurableEquiv from rfl, g.toMeasurableEquiv.map_apply]
    exact congrArg _ (preimage_image_eq S g.injective)
  -- the sides of one loop
  have sides (i : Occurrence y.1.2) : ∃ f : Bool → Bool, (∀ b, f (f b) = b) ∧
      ∀ b, S08.sideDomain ((occurrenceLoop i).map g) b = g '' S08.sideDomain (occurrenceLoop i) (f b) := by
    obtain ⟨h1,h2,-,h4⟩ := hy.2 i
    have hinf : g.symm OnePoint.infty = y.2 2 := (ST2.normalizingMap_spec hy.1).2 2
    have hu : y.2 2 ∈ S08.sideDomain (occurrenceLoop i) false ∪ S08.sideDomain (occurrenceLoop i) true :=
      (P495.sideDomains_twoSides h1 h2).union ▸ h4
    rcases hu with hu | hu
    · obtain ⟨a,b⟩ := P783.moved_sides h1 h2 g (hinf ▸ hu)
      exact ⟨fun b => !b,fun b => Bool.not_not b,fun c => by cases c; exacts [b,a]⟩
    · obtain ⟨a,b⟩ := P783.moved_sides h1 h2 g (hinf ▸ hu)
      exact ⟨fun b => b,fun b => rfl,fun c => by cases c; exacts [b,a]⟩
  obtain ⟨e,he⟩ := ST3.mapCollection_spec g y.1.2
  ext z
  constructor
  · rintro ⟨i,b,hz,ha⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨f,-,hf⟩ := sides i
    change z ∈ S08.sideDomain (occurrenceLoop (e i)) b at hz
    change _ * ((ST2.resampledState y.1.1 y.2).2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop (e i)) b) = A at ha
    rw [he, hf] at hz ha
    rw [mass] at ha
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,⟨i,f b,hw,ha⟩,rfl⟩
  · rintro ⟨w,⟨i,b,hw,ha⟩,rfl⟩
    obtain ⟨f,hff,hf⟩ := sides i
    have h1 : S08.sideDomain (occurrenceLoop (e i)) (f b) = g '' S08.sideDomain (occurrenceLoop i) b := by rw [he, hf, hff]
    refine ⟨e i,f b,?_,?_⟩
    · change g w ∈ S08.sideDomain (occurrenceLoop (e i)) (f b)
      rw [h1]; exact mem_image_of_mem g hw
    · change _ * ((ST2.resampledState y.1.1 y.2).2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop (e i)) (f b)) = A
      rw [h1, mass]; exact ha

/-- What holds for almost every sphere with marks holds for the limit sphere of a surface. -/
theorem surface_ae {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {p : S09.SphereSample → Prop} (h : ∀ᵐ y ∂S09.sphereSamplingLaw, p y) : ∀ᵐ ω ∂x.primary.law, p (x.sphere ω).1 := by
  cases κ with
  | free => exact P1672.sphere_ae hx h
  | unit n => exact ae_of_ae_map hx.2.2.1.aemeasurable (hx.2.2.2.2.2.1.ae_le (ae_restrict_of_ae (P192.marked_of_sample h)))

theorem good_surface (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, P705.GoodSample (x.sphere ω).1 :=
  surface_ae hx (P705.good_sample hC h9)

end CriticalFK.P1822
