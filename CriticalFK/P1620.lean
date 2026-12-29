import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P542Volume
import CriticalFK.P599Cut
import CriticalFK.P967Disks
import CriticalFK.P701Plan

/-! P1620: `P701.Gap1`. A block extraction stays one along a subsequence (`blocks_restrict`): the stable chart event can only
grow along a subsequence, and its mass is the limit of the masses of the finite events, so it grows by a null set only.
Then: extract blocks for x along r, restrict y to r, extract blocks for y along s, restrict the blocks of x to s. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1620
open I01

/-- Weak limits of images have convergent masses. -/
theorem mass_tendsto {α β : Type*} [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    {ν : ℕ → Measure α} {μ : Measure α} {f : ℕ → α → β} {g : α → β} (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (h : S03.WeakLimit (fun j => (ν j).map (f j)) (μ.map g)) :
    Tendsto (fun j => ν j univ) atTop (𝓝 (μ univ)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : ∀ j, ((ν j).map (f j)) univ = ν j univ := fun j => by rw [Measure.map_apply (hf j) .univ, preimage_univ]
  have e2 : (μ.map g) univ = μ univ := by rw [Measure.map_apply hg .univ, preimage_univ]
  have h4 := h3 (BoundedContinuousFunction.const β 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one, Measure.real, e1, e2] at h4
  refine (ENNReal.tendsto_toReal_iff (fun j => ?_) ?_).1 h4
  · rw [← e1]; have := h1 j; exact measure_ne_top _ _
  · rw [← e2]; exact measure_ne_top _ _

/-- An eventual event whose mass is the limit of the masses is the same along every subsequence, up to a null set. -/
theorem eventual_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α}
    (hS : NullMeasurableSet {z | ∀ᶠ j in atTop, z ∈ E j} μ) (hf : μ {z | ∀ᶠ j in atTop, z ∈ E j} ≠ ∞)
    (hm : Tendsto (fun j => μ (E j)) atTop (𝓝 (μ {z | ∀ᶠ j in atTop, z ∈ E j}))) {r : ℕ → ℕ} (hr : StrictMono r) :
    ({z | ∀ᶠ j in atTop, z ∈ E (r j)} : Set α) =ᵐ[μ] {z | ∀ᶠ j in atTop, z ∈ E j} := by
  have hsub : {z | ∀ᶠ j in atTop, z ∈ E j} ⊆ {z | ∀ᶠ j in atTop, z ∈ E (r j)} :=
    fun z hz => hr.tendsto_atTop.eventually hz
  have hle : μ {z | ∀ᶠ j in atTop, z ∈ E (r j)} ≤ μ {z | ∀ᶠ j in atTop, z ∈ E j} := by
    have e : {z | ∀ᶠ j in atTop, z ∈ E (r j)} = ⋃ n : ℕ, {z | ∀ j ≥ n, z ∈ E (r j)} := by
      ext z; simp [eventually_atTop]
    have hmono : Monotone fun n : ℕ => {z | ∀ j ≥ n, z ∈ E (r j)} :=
      fun a b hab z hz j hj => hz j (hab.trans hj)
    rw [e, hmono.measure_iUnion]
    refine iSup_le fun n => ge_of_tendsto (hm.comp hr.tendsto_atTop) ?_
    filter_upwards [eventually_ge_atTop n] with j hj using measure_mono fun z hz => hz j hj
  exact (ae_eq_of_subset_of_measure_ge hsub hle hS (hle.trans_lt hf.lt_top).ne).symm

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem settled (t : S48.TreeExists) (f : S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    P542.Settled x.primary :=
  P548.surfacesSettle_of (P1513.Gap1_of t f) (P1514.Gap2_of t f) κ Ω x hx

/-- The stable chart event along a subsequence. -/
theorem stable_restrict {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (h : IsSurfaceBlocks κ x T F L) {r : ℕ → ℕ} (hr : StrictMono r) (c : FiniteChartCode) (bound : ℕ) :
    (stableChartEvent (x.restrict r).primary c bound : Set (Ω × MosaicMarks)) =ᵐ[x.primary.law.prod mosaicMarkLaw]
      stableChartEvent x.primary c bound := by
  obtain ⟨hx, -, -, hF, -, ⟨ha, hc, hA⟩, -⟩ := h
  obtain ⟨h1, h2, -, h4, -⟩ := hA c bound
  have hm := mass_tendsto (P599.Cut.finiteJoint_measurable P967.cut_borel P967.readout_borel κ x hx F hF c)
    (P599.Cut.limitJoint_measurable κ x hx L ha hc c) h4
  simp only [finiteChartMeasure, limitChartMeasure, Measure.restrict_apply_univ] at hm
  have hfin : (x.primary.law.prod mosaicMarkLaw) (stableChartEvent x.primary c bound) ≠ ∞ := by
    have := measure_ne_top (limitChartMeasure x.primary c bound) univ
    rwa [limitChartMeasure, Measure.restrict_apply_univ] at this
  exact eventual_ae h1 hfin hm hr

theorem limitMeasure_restrict {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
    {L : BlockLimits Ω} (h : IsSurfaceBlocks κ x T F L) {r : ℕ → ℕ} (hr : StrictMono r) (c : FiniteChartCode)
    (bound : ℕ) : limitChartMeasure (x.restrict r).primary c bound = limitChartMeasure x.primary c bound :=
  Measure.restrict_congr_set (stable_restrict h hr c bound)

/-- Input and all profiles do not change along a subsequence. -/
theorem profiles_ae {x : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits x T) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∀ᵐ ω ∂x.primary.law, (fun g => surfaceProfiles g (x.restrict r) (T.restrict r) ω) =
      fun g => surfaceProfiles g x T ω := by
  have h : ∀ᵐ ω ∂x.primary.law, ∀ g, surfaceProfiles g (x.restrict r) (T.restrict r) ω = surfaceProfiles g x T ω :=
    ae_all_iff.2 fun g => P548.profiles_restrict hl hr g
  filter_upwards [h] with ω hω using funext hω

theorem inputProfiles_restrict {x : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits x T) {r : ℕ → ℕ}
    (hr : StrictMono r) :
    (x.restrict r).primary.law.map (fun ω => (surfaceInput (x.restrict r) ω,
      fun g => surfaceProfiles g (x.restrict r) (T.restrict r) ω)) =
    x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) :=
  Measure.map_congr ((profiles_ae hl hr).mono fun _ hω => Prod.ext rfl hω)

/-- The events read by input, marks and profiles do not change either. -/
theorem reading_ae {x : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits x T) {r : ℕ → ℕ}
    (hr : StrictMono r) (A : Set MarkedReading) :
    (markedReading (x.restrict r) (T.restrict r) ⁻¹' A : Set (Ω × MosaicMarks))
      =ᵐ[x.primary.law.prod mosaicMarkLaw] markedReading x T ⁻¹' A := by
  have h : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw,
      markedReading (x.restrict r) (T.restrict r) z = markedReading x T z :=
    (Measure.quasiMeasurePreserving_fst.ae (profiles_ae hl hr)).mono fun _ hz => Prod.ext rfl hz
  exact h.mono fun z hz => congrArg A hz

/-- **A block extraction stays a block extraction along a subsequence.** -/
theorem blocks_restrict (t : S48.TreeExists) (f : S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits}
    {F : LocalReaders} {L : BlockLimits Ω} (h : IsSurfaceBlocks κ x T F L) {r : ℕ → ℕ} (hr : StrictMono r) :
    IsSurfaceBlocks (κ.restrict r) (x.restrict r) (T.restrict r) (fun j => F (r j)) L := by
  have hlim := limitMeasure_restrict h hr
  have hst := stable_restrict h hr
  obtain ⟨hx, hT, hl, hF, hR, ⟨ha, hc, hA⟩, hB⟩ := h
  refine ⟨P542.surface_restrict hx (settled t f hx) hr, fun a j => hT a (r j), P542.surfaceLimits_restrict hl hr,
    fun j => hF (r j), fun c b => ⟨(hR c b).1, P551.weakLimit_subseq (hR c b).2 hr⟩, ⟨ha, hc, fun c bound => ?_⟩,
    fun c bound A hAm => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hA c bound
    refine ⟨h1.congr (hst c bound).symm, by rw [hlim]; exact h2, fun j => h3 (r j), ?_, fun A hAm => ?_⟩
    · unfold limitChartJoint
      rw [hlim]
      exact P551.weakLimit_subseq h4 hr
    · rw [hlim]
      exact P551.weakLimit_subseq (h5 A hAm) hr
  · have he := reading_ae hl hr A
    have h1 : ∀ j, (finiteChartMeasure (x.restrict r).primary c bound j).restrict
        (markedReading (x.restrict r) (T.restrict r) ⁻¹' A) =
        (finiteChartMeasure x.primary c bound (r j)).restrict (markedReading x T ⁻¹' A) := fun j =>
      Measure.restrict_congr_set (ae_restrict_of_ae he)
    have h2 : (limitChartMeasure x.primary c bound).restrict (markedReading (x.restrict r) (T.restrict r) ⁻¹' A) =
        (limitChartMeasure x.primary c bound).restrict (markedReading x T ⁻¹' A) :=
      Measure.restrict_congr_set (ae_restrict_of_ae he)
    rw [hlim, h2]
    simp only [h1]
    exact P551.weakLimit_subseq (hB c bound A hAm) hr

end

theorem kind_restrict (κ : SurfaceKind) (r s : ℕ → ℕ) : (κ.restrict r).restrict s = κ.restrict (r ∘ s) := by
  cases κ <;> rfl

/-- **`P701.Gap1`.** -/
theorem Gap1_of (hb : CriticalFK.I01.SurfaceBlockExtractionExists) (t : CriticalFK.S48.TreeExists)
    (f : CriticalFK.S48.FanTheorem) : CriticalFK.P701.Gap1 := by
  intro κ κ' Ω Ω' _ _ x y T Φ hx hy hT hlx hly hΦ
  obtain ⟨r, Ω₁, _, x₁, L, hr, hs₁, e₁, hb₁⟩ :=
    hb κ Ω x T (stageReaders Φ T) hx hT hlx fun j c b => hΦ.1 _ c b
  obtain ⟨s, Ω₂, _, y₁, N, hs, hs₂, e₂, hb₂⟩ :=
    hb (κ'.restrict r) Ω' (y.restrict r) (T.restrict r) (stageReaders Φ (T.restrict r))
      (P542.surface_restrict hy (settled t f hy) hr) (fun a j => hT a (r j)) (P542.surfaceLimits_restrict hly hr)
      fun j c b => hΦ.1 _ c b
  refine ⟨r ∘ s, Ω₁, Ω₂, inferInstance, inferInstance, x₁.restrict s, y₁, L, N, hr.comp hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (· ∘ s) hs₁.1
  · exact hs₂.1
  · exact (inputProfiles_restrict hb₁.2.2.1 hs).trans e₁
  · exact e₂.trans (inputProfiles_restrict hly hr)
  · rw [← kind_restrict]
    exact blocks_restrict t f hb₁ hs
  · rw [← kind_restrict]
    exact hb₂

end CriticalFK.P1620

#print axioms CriticalFK.P1620.Gap1_of
