import CriticalFK.P590Stable
import CriticalFK.P590Lift
import CriticalFK.P966Reference
import CriticalFK.P551Stabilizes
import CriticalFK.P1513
import CriticalFK.P1514

/-! P590: `I01.SurfaceBlockExtractionExists`, for random size and for exactly n+1 edges. First a subsequence for the
reference laws, then a second one with stable limits of the actual laws on the space with one more tape. The stable
limits hold on EVERY event of the sample, so the embedded input and the profiles are only passive readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P590
open I01 P968 P969

variable {Ω : Type} [MeasurableSpace Ω]

/-- Stable limits with the input, the marks and all profiles. -/
theorem stable_blocks {x : RawSurfaceData Ω} {F : LocalReaders} (hp : Hyp x.primary) (hF : F.Borel)
    (hcode : Settles x.primary) (ht : ∀ c bound, IsTightMeasureSet (range (finiteChartJoint x.primary F c bound))) :
    ∃ (r : ℕ → ℕ) (L : BlockLimits (Ω × Seeds)), StrictMono r ∧
      ActualBlockLimits (tape (x.restrict r)).primary (F ∘ r) L ∧
      ∀ T, SurfaceBlockLimits (tape (x.restrict r)) T (F ∘ r) L := by
  have : IsProbabilityMeasure x.primary.law := hp.prob
  obtain ⟨r, hr, h⟩ := local_limits ht hp hF
  choose K hK hst using h
  let L : BlockLimits (Ω × Seeds) := {
    reference := fun _ _ => 0
    actual := fun c b w => (fullLimit K c w).2.1 b
    cut := fun c w => (fullLimit K c w).2.2 }
  have hlim (c : FiniteChartCode) (bound : ℕ) (A : Set (Ω × MosaicMarks)) :=
    lifted_limit hcode hp hF hr hK hst c bound A
  refine ⟨r, L, hr, ⟨?_, ?_, ?_⟩, fun T c bound A _ => hlim c bound (markedReading (x.restrict r) T ⁻¹' A)⟩
  · exact fun c b => (measurable_pi_apply b).comp
      (measurable_fst.comp (measurable_snd.comp (fullLimit_measurable hK c)))
  · exact fun c => measurable_snd.comp (measurable_snd.comp (fullLimit_measurable hK c))
  · intro c bound
    have hsub {S : Set (Ω × MosaicMarks)} (hS : ∀ z ∈ S, z.2.2 ∈ box c bound) :
        IsFiniteMeasure (((x.primary.law.prod seedsLaw).prod mosaicMarkLaw).restrict
          (below ⁻¹' S)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (show below ⁻¹' S ⊆ {w | w.2.2 ∈ box c bound} from
        fun w hw => hS _ hw)) (P968.box_finite (x.primary.law.prod seedsLaw) (box c bound))
    refine ⟨(settled_null hp r c bound).preimage (below_quasi x.primary.law),
      hsub (settled_box r c bound), fun j => hsub (event_box c bound (r j)), ?_, ?_⟩
    · have h1 := hlim c bound univ
      simp only [preimage_univ, Measure.restrict_univ] at h1
      exact h1
    · exact fun A _ => hlim c bound (primaryReading x.primary ⁻¹' A)

theorem extraction_of {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    P965.Extraction x.primary ∧ HasMosaicLimits x.primary := by
  cases κ with
  | free => exact ⟨Or.inl hx.1.1.1, hx.1.1.2⟩
  | unit n => exact ⟨Or.inr ⟨n, hx.1⟩, hx.2.1⟩

/-- **Extraction of the blocks of a surface.** -/
theorem SurfaceBlockExtractionExists_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.SurfaceBlockExtractionExists := by
  intro κ Ω _ x T F hx hT hl hF
  have settle : P548.SurfacesSettle := P548.surfacesSettle_of (P1513.Gap1_of h1 h2) (P1514.Gap2_of h1 h2)
  have hy := hyp_of h1 h2 (extraction_of hx).1 (extraction_of hx).2
  obtain ⟨r₀, μ, hr₀, hμ⟩ := P551.reference_diagonal (P551.reference_probability_of_fan P962.Gap1_of)
    ((P967.Gap6_of h1 h2).1 (P966.Gap5_of h1 h2).1) x.primary.scale hy.pos hy.lim F hF
  have hx₀ : IsSurface (κ.restrict r₀) (x.restrict r₀) := P542.surface_restrict hx (settle κ Ω x hx) hr₀
  have hF₀ : LocalReaders.Borel (F ∘ r₀) := fun j => hF (r₀ j)
  obtain ⟨e₀, m₀⟩ := extraction_of hx₀
  obtain ⟨r₁, L, hr₁, hL, hS⟩ := stable_blocks (hyp_of h1 h2 e₀ m₀) hF₀
    (P551.ChartCodeStabilizes_of h1 h2 Ω _ e₀ m₀) (actual_tight h1 h2 e₀ m₀ _)
  have hr := hr₀.comp hr₁
  have hx₁ : IsSurface (κ.restrict (r₀ ∘ r₁)) (x.restrict (r₀ ∘ r₁)) := P542.surface_restrict hx (settle κ Ω x hx) hr
  have pp : IsProbabilityMeasure (x.restrict (r₀ ∘ r₁)).primary.law := hy.prob
  refine ⟨r₀ ∘ r₁, Ω × Seeds, inferInstance, tape (x.restrict (r₀ ∘ r₁)), { L with reference := μ }, hr,
    stages_tape hx _, profile_law hx hl hr, surface_tape hx₁, fun a j => hT a _,
    limits_tape (P542.surfaceLimits_restrict hl hr), fun j => hF _, fun c b => ⟨(hμ c b).1,
      P551.weakLimit_subseq (hμ c b).2 hr₁⟩, hL, hS _⟩

end CriticalFK.P590

#print axioms CriticalFK.P590.SurfaceBlockExtractionExists_of
