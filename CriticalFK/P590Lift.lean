import CriticalFK.P969Lift
import CriticalFK.P548Main

/-! P590: a surface of either kind with an independent tape added to its sample space (`P969Lift` for exactly n edges). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P590
open I01 P969

variable {Ω : Type} [MeasurableSpace Ω]

theorem fst_law (x : RawSurfaceData Ω) : (x.primary.law.prod seedsLaw).map Prod.fst = x.primary.law := by
  simp [Measure.map_fst_prod]

theorem neutral_tape {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : IsNeutralEmbedding (tape x) := by
  obtain ⟨hp, hm, -, q, hq, he⟩ := P589.surface_core κ x hx
  have hj := P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x)
    hm (P589.neutralPast_not_dirac κ x hx) (q.comap Prod.fst measurable_fst) he
  have hf := fst_law x
  refine ⟨q, hq, ?_⟩
  have e1 : (tape x).primary.law.map (fun ω => (neutralPast (tape x) ω, embeddedPart (tape x) ω)) =
      x.primary.law.map (fun ω => (neutralPast x ω, embeddedPart x ω)) := by
    change (x.primary.law.prod seedsLaw).map ((fun ω => (neutralPast x ω, embeddedPart x ω)) ∘ Prod.fst) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by rwa [hf]) measurable_fst.aemeasurable, hf]
  have e2 : (tape x).primary.law.map (neutralPast (tape x)) = x.primary.law.map (neutralPast x) := by
    change (x.primary.law.prod seedsLaw).map (neutralPast x ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst, hf]
  rw [e1, e2, he]

/-- `P534.primary_pullback` for exactly n+1 edges. -/
theorem unit_pullback {Ω' : Type} [MeasurableSpace Ω'] {n : ℕ → ℕ} (x : PrimaryData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hsurj : Function.Surjective f) (hν : ν.map f = x.law)
    (hout : ∀ A : Set Ω, ν (f ⁻¹' A) = x.law A)
    (h : IsUnitPrimaryExtraction n x) : IsUnitPrimaryExtraction n (P534.pullPrimary x ν f) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hcell : PrimaryCellComparison (P534.pullPrimary x ν f) := by
    unfold PrimaryCellComparison
    simp only [P534.finiteCell_pullback]
    exact P534.ae_pullback x.law ν f hf hν h7
  refine ⟨h0, h1, ?_, P534.primary_coding_pullback x ν f hf hsurj hν hout h3,
    P534.primary_encoding_pullback x ν f hf hν h4,
    P534.ae_pullback x.law ν f hf hν h5,
    P534.primary_joint_pullback x ν f hf hν h6, hcell,
    P534.ae_pullback x.law ν f hf hν h8, P534.ae_pullback x.law ν f hf hν h9,
    P534.ae_pullback x.law ν f hf hν h10, P534.ae_pullback x.law ν f hf hν h11,
    fun k => P534.ae_pullback x.law ν f hf hν (h12 k)⟩
  intro j
  refine ⟨(h2 j).1.comp hf, ?_⟩
  change ν.map (x.finite j ∘ f) = _
  rw [← Measure.map_map (h2 j).1 hf, hν, (h2 j).2]
  rfl

theorem surface_tape {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : IsSurface κ (tape x) := by
  cases κ with
  | free => exact raw_tape hx
  | unit n =>
    have hn := neutral_tape hx
    have hX := P589.surface_clause hx
    have hI := (P589.SurfaceInputMeasurable_of (.unit n) Ω x hx).2
    have : IsProbabilityMeasure x.primary.law := (P589.surface_core (.unit n) x hx).1
    have hf := fst_law x
    have hout (A : Set Ω) : (x.primary.law.prod seedsLaw) (Prod.fst ⁻¹' A) = x.primary.law A := by
      rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
    obtain ⟨hp, hl, h5, h6, h0, h7, h8, h9, h10, -⟩ := hx
    have hlaw : (tape x).primary.law.map (tape x).sphere = x.primary.law.map x.sphere := by
      change (x.primary.law.prod seedsLaw).map (x.sphere ∘ Prod.fst) = _
      rw [← Measure.map_map h5 measurable_fst, hf]
    exact ⟨unit_pullback x.primary _ Prod.fst measurable_fst Prod.fst_surjective hf hout hp,
      P534.mosaic_pullback x.primary _ Prod.fst measurable_fst hf hl,
      h5.comp measurable_fst, h6.comp measurable_fst, P534.ae_pullback _ _ Prod.fst measurable_fst hf h0,
      hlaw ▸ h7, hlaw ▸ h8, P534.ae_pullback _ _ Prod.fst measurable_fst hf h9,
      fun j => ⟨(h10 j).1.comp measurable_fst, (h10 j).2.comp measurable_fst⟩, hn,
      K15.explored_read hI measurable_fst hf rfl hX⟩

theorem stage_measurable' {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) :
    Measurable (rawStage x j) := by
  cases κ with
  | free => exact ((P551.sameRawStages_restrict x hx id).2 j).1
  | unit n =>
    obtain ⟨hp, hl, h5, h6, -, -, -, -, h10, -⟩ := hx
    exact (hp.2.2.1 j).1.prodMk (((h10 j).1.prodMk (h10 j).2).prodMk (h5.prodMk h6))

/-- Whole stages are kept along a subsequence and with an extra tape. -/
theorem stages_tape {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (r : ℕ → ℕ) :
    SameRawStages x (tape (x.restrict r)) r := by
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hf := fst_law x
  refine ⟨rfl, fun j => ⟨stage_measurable' hx (r j), (stage_measurable' hx (r j)).comp measurable_fst, ?_⟩⟩
  change (x.primary.law.prod seedsLaw).map (rawStage x (r j) ∘ Prod.fst) = _
  rw [← Measure.map_map (stage_measurable' hx (r j)) measurable_fst, hf]

theorem limits_tape {x : RawSurfaceData Ω} {T : CostUnits} [IsProbabilityMeasure x.primary.law]
    (h : HasSurfaceLimits x T) : HasSurfaceLimits (tape x) T := by
  have hf := fst_law x
  intro g
  obtain ⟨h1, h2, h3, h4⟩ := h g
  exact ⟨fun j => (h1 j).comp measurable_fst, h2.comp measurable_fst,
    fun hg => P534.ae_pullback _ _ Prod.fst measurable_fst hf (h3 hg),
    P534.ae_pullback _ _ Prod.fst measurable_fst hf h4⟩

/-- Input and profiles keep their joint law. -/
theorem profile_law {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} (hx : IsSurface κ x)
    (h : HasSurfaceLimits x T) {r : ℕ → ℕ} (hr : StrictMono r) :
    (tape (x.restrict r)).primary.law.map (fun ω => (surfaceInput (tape (x.restrict r)) ω,
      fun g => surfaceProfiles g (tape (x.restrict r)) (T.restrict r) ω)) =
      x.primary.law.map (fun ω => (surfaceInput x ω, fun g => surfaceProfiles g x T ω)) := by
  obtain ⟨hp, hi⟩ := P589.SurfaceInputMeasurable_of κ Ω x hx
  have hf := fst_law x
  have hm : AEMeasurable (fun ω => (surfaceInput x ω, fun g => surfaceProfiles g x T ω)) x.primary.law :=
    hi.prodMk (Measurable.of_eval fun g => (h g).2.1).aemeasurable
  have he : ∀ᵐ ω ∂x.primary.law, ∀ g, surfaceProfiles g (x.restrict r) (T.restrict r) ω = surfaceProfiles g x T ω := by
    filter_upwards [P548.profiles_restrict h hr .sphere, P548.profiles_restrict h hr .marks,
      P548.profiles_restrict h hr .finite] with ω a b c g
    cases g
    exacts [a, b, c]
  have e : (fun z : Ω × Seeds => (surfaceInput (tape (x.restrict r)) z,
      fun g => surfaceProfiles g (tape (x.restrict r)) (T.restrict r) z)) =ᵐ[x.primary.law.prod seedsLaw]
      (fun ω => (surfaceInput x ω, fun g => surfaceProfiles g x T ω)) ∘ Prod.fst := by
    filter_upwards [P534.ae_pullback _ _ Prod.fst measurable_fst hf he] with z hz
    exact Prod.ext rfl (funext hz)
  change (x.primary.law.prod seedsLaw).map _ = _
  rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable (by rwa [hf]) measurable_fst.aemeasurable, hf]

end CriticalFK.P590
