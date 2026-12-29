import CriticalFK.P1382Defs
import CriticalFK.P703Plan

/-! P1382: the repaired recoupling is enough for `I01.P8_5_surface`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1382
open I01 P703

/-- Countably many tests of the sphere which control the normalizing map uniformly. -/
theorem exists_normTests : ∃ B : ℕ → Set (S09.SphereMarked × ℝ), (∀ c, MeasurableSet (B c)) ∧
    ∀ (p : ℕ → S09.SphereMarked × ℝ) (q : S09.SphereMarked × ℝ),
      (∀ c, ∀ᶠ j in atTop, (p j ∈ B c ↔ q ∈ B c)) →
      TendstoUniformly (fun j z => S16.prescribedNormalization (p j).1.1.2 z)
        (S16.prescribedNormalization q.1.1.2) atTop := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  let F : S09.SphereMarked × ℝ → SphereContinuous := fun p =>
    ⟨S16.prescribedNormalization p.1.1.2, (S16.prescribedNormalization p.1.1.2).continuous⟩
  have hF : Measurable F := by
    refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
    have h : Measurable fun p : S09.SphereMarked × ℝ => p.1.1.2 := measurable_fst.fst.snd
    exact P49.measurable_normalizingMap_inverse.comp (h.prodMk measurable_const)
  obtain ⟨b, hbc, hb0, hb⟩ := TopologicalSpace.exists_countable_basis SphereContinuous
  have hne : b.Nonempty := by
    obtain ⟨t, ht, -⟩ := hb.exists_subset_of_mem_open
      (mem_univ (ContinuousMap.id _ : SphereContinuous)) isOpen_univ
    exact ⟨t, ht⟩
  obtain ⟨U, hU⟩ := hbc.exists_eq_range hne
  refine ⟨fun c => F ⁻¹' U c, fun c => hF (hb.isOpen (hU ▸ mem_range_self c)).measurableSet, ?_⟩
  intro p q h
  have ht : Tendsto (fun j => F (p j)) atTop (𝓝 (F q)) := by
    refine hb.nhds_hasBasis.tendsto_right_iff.2 fun V hV => ?_
    obtain ⟨c, rfl⟩ := hU ▸ hV.1
    filter_upwards [h c] with j hj using hj.2 hV.2
  exact ContinuousMap.tendsto_iff_tendstoUniformly.1 ht

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- As `P703.transfer`, with a copy of the sphere for each stage. -/
theorem transfer_near {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (hr : StrictMono r)
    [IsProbabilityMeasure x.primary.law] [IsProbabilityMeasure y.primary.law]
    {B : ℕ → Set (S09.SphereMarked × ℝ)}
    (hB : ∀ (p : ℕ → S09.SphereMarked × ℝ) (q : S09.SphereMarked × ℝ),
      (∀ c, ∀ᶠ j in atTop, (p j ∈ B c ↔ q ∈ B c)) →
      TendstoUniformly (fun j z => S16.prescribedNormalization (p j).1.1.2 z)
        (S16.prescribedNormalization q.1.1.2) atTop)
    (hs : NearRawStages x y r B)
    (h : ∀ᵐ ω ∂y.primary.law,
      TendstoUniformly (fun j z => (primaryCoordinate y.primary ω j).symm z)
        (S16.prescribedNormalization (y.sphere ω).1.2).symm atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law,
      Tendsto (fun j => gap (rawStage x (φ j) ω)) atTop (𝓝 0) := by
  obtain ⟨-, s, hs1, hs2⟩ := hs
  have hg : Measurable fun s => (gap s).toReal := measurable_gap.ennreal_toReal
  have h0 : ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => gap (s j ω)) atTop (𝓝 0) := by
    filter_upwards [h, hs2] with ω h1 ⟨h2, h3⟩
    set M := S16.prescribedNormalization (y.sphere ω).1.2 with hM
    have h4 := hB (fun j => (s j ω).2.2) (y.sphere ω, y.height ω) h3
    have hu : UniformContinuous M := CompactSpace.uniformContinuous_of_continuous M.continuous
    have h5 := hu.comp_tendstoUniformly h1
    rw [Metric.tendstoUniformly_iff] at h4 h5
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | he
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' he, (ENNReal.ofReal_toReal he).le⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h4 (δ / 2) (half_pos hδ)).and (h5 (δ / 2) (half_pos hδ)))
    refine ⟨N, fun j hj => iSup_le fun n => (ENNReal.ofReal_le_ofReal ?_).trans hδε⟩
    obtain ⟨a1, a2⟩ := hN j hj
    have e : (s j ω).2.1.2 (point n) = (primaryCoordinate y.primary ω j).symm (point n) := by
      rw [(h2 j).2]; rfl
    have b1 := a1 ((primaryCoordinate y.primary ω j).symm (point n))
    have b2 := a2 (point n)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at b2
    unfold off
    rw [e]
    rw [dist_comm] at b1 b2
    exact (dist_triangle _ _ _).trans (by linarith)
  have h1 : TendstoInMeasure y.primary.law (fun j ω => (gap (s j ω)).toReal) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun j => (hg.comp (hs1 j).2.1).aestronglyMeasurable) (h0.mono fun ω hω => ?_)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  have h2 : TendstoInMeasure x.primary.law (fun j ω => (gap (rawStage x (r j) ω)).toReal) atTop
      fun _ => (0 : ℝ) := by
    intro ε hε
    refine (h1 ε hε).congr fun j => ?_
    have hm : MeasurableSet {s : RawStage | ε ≤ edist (gap s).toReal 0} :=
      measurableSet_le measurable_const (hg.edist measurable_const)
    have e := congrArg (fun μ => μ {s : RawStage | ε ≤ edist (gap s).toReal 0}) (hs1 j).2.2
    rw [Measure.map_apply (hs1 j).2.1 hm, Measure.map_apply (hs1 j).1 hm] at e
    exact e
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  refine ⟨r ∘ ns, hr.comp hns, h3.mono fun ω hω => ?_⟩
  exact (ENNReal.tendsto_toReal_iff (fun j => gap_ne_top _) ENNReal.zero_ne_top).1 (by simpa using hω)

/-- **Proposition 8.5** for the maps with a central loop, from the REPAIRED recoupling and the other gaps of P703. -/
theorem P8_5_surface_of_near (h0 : FreeRecoupling) (h1 : UnitRecoupling)
    (h2 : P703.Gap2) (h3 : P703.Gap3) (h4 : P703.Gap4) (h5 : P703.Gap5) (h6 : P703.Gap6)
    (h7 : P703.Gap7) : I01.P8_5_surface := by
  obtain ⟨B, hBm, hB⟩ := exists_normTests
  have ho := isotopic_of_homotopic h6 h7
  have hd : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → κ.Shared x →
      HasRawELLimits x (fun _ => 1) →
        ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω) := by
    intro κ Ω _ x hx hsh hl
    cases κ with
    | free => exact h2 Ω x hx hsh hl
    | unit n => exact h3 n Ω x hx hl
  have hr : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → κ.Shared x →
      HasRawELLimits x (fun _ => 1) → ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i,
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
          S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z)
            (S16.quarterAxis i) := by
    intro κ Ω _ x hx hsh hl
    cases κ with
    | free => exact h4 Ω x hx hsh hl
    | unit n => exact h5 n Ω x hx hl
  have hrec : ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → κ.Shared x →
      ∃ (κ' : SurfaceKind) (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
        StrictMono r ∧ IsSurface κ' y ∧ κ'.Shared y ∧ P1382.NearRawStages x y r B ∧ HasRawELLimits y (fun _ => 1) := by
    intro κ Ω _ x hx hsh
    cases κ with
    | free =>
      obtain ⟨Ω', m, y, r, hr, hy, hs, hl, he⟩ := h0 Ω x hx (fun _ => 1) (fun _ => one_pos) B hBm
      exact ⟨.free, Ω', m, y, r, hr, hy, SurfaceKind.Shared.congr (κ := .free) hsh he, hs, hl⟩
    | unit n =>
      obtain ⟨Ω', m, y, r, hr, hy, hs, hl⟩ := h1 n Ω x hx B hBm
      exact ⟨.unit (n ∘ r), Ω', m, y, r, hr, hy, trivial, hs, hl⟩
  intro κ Ω _ x T hx hsh _ hT
  constructor
  · obtain ⟨κ', Ω', m, y, r, hrm, hy, hys, hs, hl⟩ := hrec κ Ω x hx hsh
    have := (surface_basic hx).1
    have := (surface_basic hy).1
    obtain ⟨φ, hφ, h⟩ := transfer_near hrm hB hs
      ((charts_converge hy hl (hd κ' Ω' y hy hys hl) (hr κ' Ω' y hy hys hl) ho).mono fun ω h => h.2)
    exact profiles_of_gap hT hφ h
  · rintro ⟨a, ha⟩
    have hl := raw_limits_of hT ha
    exact charts_converge hx hl (hd κ Ω x hx hsh hl) (hr κ Ω x hx hsh hl) ho

end CriticalFK.P1382
