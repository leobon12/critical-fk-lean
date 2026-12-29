import CriticalFK.P703Conf
import CriticalFK.P703Orient
import CriticalFK.I01StatementsActualFamilies
import CriticalFK.P192Limit
import CriticalFK.P49ThreeMarks

/-! P703: facts on every surface with a central loop, of random size or with n edges, and the
convergence of its comparison charts, from budgets, orientation and rotation (p. 150). -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P703
open CriticalFK.S15 CriticalFK.I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem surface_basic {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    IsProbabilityMeasure x.primary.law ∧ Measurable x.sphere ∧ HasMeasurableCharts x.primary ∧
      x.primary.law.map x.sphere ≪ S09.sphereMarkedLaw ∧
      ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
  cases κ with
  | free =>
    refine ⟨hx.1.1.1.2.2.1.1, hx.1.2.1, hx.2.1, ?_, hx.1.2.2.2.2.2⟩
    have h := hx.1.2.2.2.1.map measurable_fst
    rw [Measure.map_map measurable_fst (hx.1.2.1.prodMk hx.1.2.2.1)] at h
    have e : pairContinuumClass.map Prod.fst =
        S09.sphereMarkedLaw.restrict {z | z.2.2 = false} := by
      unfold pairContinuumClass; simp
    rw [e] at h
    exact h.trans Measure.restrict_le_self.absolutelyContinuous
  | unit n =>
    exact ⟨hx.1.2.2.2.1.1, hx.2.2.1, hx.2.2.2.2.2.2.2.2.1,
      hx.2.2.2.2.2.1.trans Measure.restrict_le_self.absolutelyContinuous, hx.2.2.2.2.2.2.2.1⟩

theorem sampling_distinct : ∀ᵐ y ∂S09.sphereSamplingLaw, Function.Injective y.2 := by
  have hc : ST2.CriticalSphereLaw ST2.Pcrit := by
    rw [P266.pcrit_eq]; exact P266.theorem_1_1.1.1.1
  obtain ⟨A, hA⟩ := hc.area
  have hno : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ z, (s.2 : Measure ST2.Sphere) {z} = 0 := by
    filter_upwards [hA.no_atoms, hA.equals_nu] with s hn he
    simpa only [he] using hn
  apply P49.ae_bind_of_measurable P189.sampling_measurable.aemeasurable
    (measurable_snd P49.measurableSet_distinct)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hno] with s hs
  exact (ae_map_iff measurable_prodMk_left.aemeasurable
    (measurable_snd P49.measurableSet_distinct)).2 (P49.threeAreaMarks_distinct _ hs)

theorem surface_marks {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Function.Injective (x.sphere ω).1.2 :=
  ae_of_ae_map (surface_basic hx).2.1.aemeasurable
    ((surface_basic hx).2.2.2.1.ae_le (P192.marked_of_sample sampling_distinct))

theorem raw_tests {x : RawSurfaceData Ω} (h : HasRawELLimits x (fun _ => 1)) :
    ∀ᵐ ω ∂x.primary.law, ∀ q k, ∃ c, Tendsto (fun j => extremalLength (X := ST2.Sphere) roundArea
      (testFamily (primaryCoordinate x.primary ω j) q k)) atTop (𝓝 c) := by
  filter_upwards [h.2] with ω hω q k
  refine ⟨_, (hω q k).congr fun j => ?_⟩
  rw [ENNReal.ofReal_one, div_one]
  rfl

/-- **The comparison charts converge** to the Möbius map which puts the marks at 0, 1, ∞. -/
theorem charts_converge {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (hl : HasRawELLimits x (fun _ => 1))
    (hd : ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω))
    (hr : ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z)
          (S16.quarterAxis i))
    (ho : ∀ F : ST1.Sphere ≃ₜ ST1.Sphere, ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨F, F.continuous⟩ → S16.PositiveOrientation F) :
    ∀ᵐ ω ∂x.primary.law,
      TendstoUniformly (fun j z => primaryCoordinate x.primary ω j z)
        (S16.prescribedNormalization (x.sphere ω).1.2) atTop ∧
      TendstoUniformly (fun j z => (primaryCoordinate x.primary ω j).symm z)
        (S16.prescribedNormalization (x.sphere ω).1.2).symm atTop := by
  filter_upwards [surface_marks hx, raw_tests hl, hd, hr, (surface_basic hx).2.2.2.2]
    with ω h1 h2 h3 h4 h5
  have h := coordinates_converge h3 (fun j => ho _ (primary_homotopic x ω j (h5.1 j))) h1
    (a := fun j i => x.primary.placement ω j ((x.primary.finite j ω).2.1.1.2.val i))
    h5.2.2.2.2.1 (fun j i => primary_marks x.primary ω j i) h2 h4
  exact ⟨h, inverses_converge h⟩

end CriticalFK.P703
