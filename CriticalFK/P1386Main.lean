import CriticalFK.P1386Transfer
import CriticalFK.P1385
import CriticalFK.P589Profiles

/-! P1386: `P703.Gap5` for one surface with n edges, from a recoupling y with all readings and a surface of random size on
the same scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P542

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The places of the three marks at stage j. -/
def places (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (i : Fin 3) : ST2.Sphere :=
  x.primary.placement ω j ((x.primary.finite j ω).2.1.1.2.val i)

theorem places_spec (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (i : Fin 3) :
    primaryCoordinate x.primary ω j (places x ω j i) = ST2.standardMarks i := P703.primary_marks x.primary ω j i

theorem places_tendsto {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ i, Tendsto (fun j => places x ω j i) atTop (𝓝 ((x.sphere ω).1.2 i)) :=
  (P703.surface_basic hx).2.2.2.2.mono fun _ h => h.2.2.2.2.1

/-- Random size: the tests have the values of the round sphere. -/
theorem free_round (h84 : C8_4b) (h82 : L8_2_similarity_actual) (hc : FieldCompanionExtension) {x : RawSurfaceData Ω}
    {T : CostUnits} (hx : IsSurface .free x) (hs : IsSharedInput (inputLaw x)) (hTp : T.Positive)
    (hT : ∀ j, T.length 0 j = 1) (hl : HasSurfaceLimits x T) : ∀ᵐ ω ∂x.primary.law, IsRound (marksChart x ω) := by
  have hr := rawLimits_of hT hl
  filter_upwards [marks_conv hT hl, P1383.plane_budgets h84 hx hs hr, P1385.readers_agree h82 hc Ω x hx hs hTp hT hl,
    P703.raw_tests hr, P703.surface_marks hx, places_tendsto hx] with ω h1 h2 h3 h4 h5 h6
  exact fun q _ => P1600.round_of_near h1 (near_comp (near_of h2 h5 h6 (places_spec x ω) h4
    (h3.mono fun _ h i => h i _))) q

/-- n edges: the charts converge up to conjugation. -/
theorem unit_gap2 {n : ℕ → ℕ} {y : RawSurfaceData Ω} {T : CostUnits} (hy : IsSurface (.unit n) y)
    (hT : ∀ j, T.length 0 j = 1) (hl : HasSurfaceLimits y T) (h : ∀ᵐ ω ∂y.primary.law, IsRound (marksChart y ω)) :
    ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => gap2 (inv (primaryCoordinate y.primary ω) j)) atTop (𝓝 0) := by
  filter_upwards [marks_conv hT hl, h, P703.surface_marks hy, places_tendsto hy] with ω h1 h2 h5 h6
  refine near_gap2 h5 h6 (places_spec y ω) (P1600.near_of_round
    (a := fun j i => S16.prescribedNormalization (y.sphere ω).1.2 (places y ω j i)) (fun i => ?_) (fun j i => ?_) h1 h2)
  · have := ((S16.prescribedNormalization (y.sphere ω).1.2).continuous.tendsto _).comp (h6 i)
    rwa [prescribed_marks h5 i] at this
  · change primaryCoordinate y.primary ω j ((S16.prescribedNormalization _).symm (S16.prescribedNormalization _ _)) = _
    rw [Homeomorph.symm_apply_apply]; exact places_spec y ω j i

theorem scale_spec {n : ℕ → ℕ} {y : RawSurfaceData Ω} (hy : IsUnitChartExtraction n y) :
    (∀ j, 0 < y.primary.scale j) ∧ Tendsto y.primary.scale atTop atTop := by
  have hs : y.primary.scale = unitScale ∘ n := hy.1.2.1
  have h : Tendsto unitScale atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  rw [hs]
  exact ⟨fun j => unitScale_pos _, h.comp hy.1.1⟩

theorem restrict_inv (y : RawSurfaceData Ω) (s : ℕ → ℕ) (ω : Ω) (j : ℕ) :
    inv (primaryCoordinate (y.restrict s).primary ω) j = inv (primaryCoordinate y.primary ω) (s j) := rfl

/-- The recoupled surface with n edges, along a subsequence. -/
theorem coupled_gap2 (hfam : SurfaceFamilyExists) (h27 : L7_27_actual) (h84 : C8_4b) (h82 : L8_2_similarity_actual)
    (hc : FieldCompanionExtension) {n : ℕ → ℕ} {y : RawSurfaceData Ω} (hy : IsUnitChartExtraction n y)
    (hset : Settled y.primary) {T : CostUnits} (hTp : T.Positive) (hT : ∀ j, T.length 0 j = 1)
    (hyl : HasSurfaceLimits y T) : ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => gap2 (inv (primaryCoordinate y.primary ω) (s j))) atTop (𝓝 0) := by
  obtain ⟨Ω₁, m₁, -, w, s, hs, hw, hsc⟩ := hfam (fun _ => y.primary.scale) (fun _ => T)
    fun _ => ⟨(scale_spec hy).1, (scale_spec hy).2, hTp⟩
  obtain ⟨hw1, hwT, hwl, -, -⟩ := hw 0
  have hT' : ∀ j, (T.restrict s).length 0 j = 1 := fun j => hT (s j)
  have hy2 : IsSurface (.unit (n ∘ s)) (y.restrict s) := surface_restrict (κ := .unit n) hy hset hs
  have hyl2 := surfaceLimits_restrict hyl hs
  have h1 := round_transfer h27 (P589.FieldInputMeasurable_of hc) hw1 hy2 hwT hT' hwl hyl2 (hsc 0).1
    (free_round h84 h82 hc hw1 (hsc 0).2 hwT hT' hwl)
  have h2 := unit_gap2 hy2 hT' hyl2 h1
  simp only [restrict_inv] at h2
  exact ⟨s, hs, h2⟩

/-- **Gap5 for one surface** from one recoupling with all readings which stays an extraction along subsequences. -/
theorem quarter (hfam : SurfaceFamilyExists) (h27 : L7_27_actual) (h84 : C8_4b) (h82 : L8_2_similarity_actual)
    (hc : FieldCompanionExtension) {n : ℕ → ℕ} {x : RawSurfaceData Ω} (hx : IsUnitChartExtraction n x)
    (hl : HasRawELLimits x (fun _ => 1)) {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (hr : StrictMono r)
    (hy : IsUnitChartExtraction (n ∘ r) y) (hset : Settled y.primary) (hxy : P1384.SameCharts x y r) {T : CostUnits}
    (hTp : T.Positive) (hT : ∀ j, T.length 0 j = 1) (hyl : HasSurfaceLimits y T) :
    ∀ᵐ ω ∂x.primary.law, ∀ z i,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i = 1 := by
  obtain ⟨s, hs, h1⟩ := coupled_gap2 hfam h27 h84 h82 hc hy hset hTp hT hyl
  have hx' : IsSurface (.unit n) x := hx
  have hy' : IsSurface (.unit (n ∘ r)) y := hy
  have p1 : IsProbabilityMeasure x.primary.law := (P703.surface_basic hx').1
  have p2 : IsProbabilityMeasure y.primary.law := (P703.surface_basic hy').1
  obtain ⟨φ, hφ, h2⟩ := transfer hr hs hxy h1
  filter_upwards [h2, P703.raw_tests hl, P703.surface_marks hx', places_tendsto hx'] with ω h3 h4 h5 h6
  exact fun z i => readers_of_gap2 h5 h6 (places_spec x ω) h4 hφ h3 z i

end CriticalFK.P1386
