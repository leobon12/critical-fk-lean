import CriticalFK.P1386Main
import CriticalFK.P1631

/-! P556: the quarter turn and the budgets of p. 150 for ONE surface of random size with the shared input, of which only the
extremal lengths in unit one converge. L8.2 (text of K37) needs all readings: they come from a recoupling y with the same input law
(P1631). There the charts converge up to conjugation, and this passes back to x along a subsequence (`P1386.transfer`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P556
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P1382 CriticalFK.P1386

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- As `P1631.unit_of_follows`, random size. -/
theorem free_of_follows {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (hx : IsRawChartExtraction x) (h : Follows x e y r)
    (hm : S12.L7_2_joint_repaired (primaryExperiment y.primary) ∧
      PrimaryCellComparison y.primary ∧ PrimaryLabels y.primary ∧ ExplorationMesh y.primary ∧
      PrimaryRequests y.primary ∧ PrimaryObservationCauchy y.primary ∧ HasMosaicLimits y.primary ∧
      ∀ᵐ ω ∂y.primary.law, y.SpatialComparison ω)
    (hc : HasMeasurableCharts y.primary) (hn : IsNeutralEmbedding y) :
    IsRawChartExtraction y ∧ inputLaw y = inputLaw x := by
  obtain ⟨⟨⟨⟨t, fl, d, en, me, -, -, -, -, fi, -, -⟩, -⟩, ms, mh, ac1, ac2, -⟩, -, -⟩ := id hx
  have b1 := fun j => finite_law h j
  obtain ⟨b2, b3, b4⟩ := sphere_law h ms mh
  obtain ⟨c1, c2, c3, c4⟩ := limit_clauses h d en me fi
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hm
  have hsc : y.primary.scale = x.primary.scale ∘ r := h.2.2.1
  obtain ⟨hr1, -, -, π, -, p1, p2, p3, -⟩ := h
  refine ⟨⟨⟨⟨⟨?_, fun j => ⟨?_, (b1 j).1, ?_⟩, c1, c2, c3, d1, d2, d3, d4, c4, d5, d6⟩, d7⟩,
    b2, b3, b4 ▸ ac1, b4 ▸ ac2, d8⟩, hc, hn, P1599.input_of_read (κ := .free) hx p1.1 p2 p3⟩, P1599.inputLaw_of_read hx p1.1 p2 p3⟩
  · rw [hsc]; exact t.comp hr1.tendsto_atTop
  · rw [hsc]; exact (fl (r j)).1
  · rw [(b1 j).2, (fl (r j)).2.2, hsc]; rfl

/-- Every surface of random size has a recoupling with all readings and the same input law. The two hypotheses are named
statements of Section 4; all pieces of the plan of P1382 are finished. -/
theorem free_recoupling (t : S48.TreeExists) (f : S48.FanTheorem) {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x)
    {T : CostUnits} (hT : T.Positive) : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsRawChartExtraction y ∧ inputLaw y = inputLaw x ∧ P1384.SameCharts x y r ∧
        HasSurfaceLimits y (T.restrict r) := by
  have hx' : IsSurface .free x := hx
  obtain ⟨e, he, h⟩ := all_transfer P1650.Gap2_of P1651.Gap3_of P1652.Gap4_of P1653.Gap5_of P1654.Gap6_of
    P1655.Gap7_of P1656.Gap8_of .free Ω x hx' (Gap1_of_shared (P1513.Gap1_of t f) (P1514.Gap2_of t f) .free Ω x hx')
  obtain ⟨Ω', m, y, r, hf, hc, hn, hl⟩ := P1631.exists_reads hx' hT he
  obtain ⟨h1, h2⟩ := free_of_follows hx hf (h Ω' y r hf) hc hn
  exact ⟨Ω', m, y, r, hf.1, h1, h2, P1631.sameCharts_of_follows hx' hf hc, hl⟩

/-- Round values give convergence up to conjugation, for both kinds (`P1386.unit_gap2`). -/
theorem gap2_of_round {κ : SurfaceKind} {y : RawSurfaceData Ω} {T : CostUnits} (hy : IsSurface κ y)
    (hT : ∀ j, T.length 0 j = 1) (hl : HasSurfaceLimits y T) (h : ∀ᵐ ω ∂y.primary.law, IsRound (marksChart y ω)) :
    ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => gap2 (inv (primaryCoordinate y.primary ω) j)) atTop (𝓝 0) := by
  filter_upwards [marks_conv hT hl, h, P703.surface_marks hy, places_tendsto hy] with ω h1 h2 h5 h6
  refine near_gap2 h5 h6 (places_spec y ω) (P1600.near_of_round
    (a := fun j i => S16.prescribedNormalization (y.sphere ω).1.2 (places y ω j i)) (fun i => ?_) (fun j i => ?_) h1 h2)
  · have := ((S16.prescribedNormalization (y.sphere ω).1.2).continuous.tendsto _).comp (h6 i)
    rwa [prescribed_marks h5 i] at this
  · change primaryCoordinate y.primary ω j ((S16.prescribedNormalization _).symm (S16.prescribedNormalization _ _)) = _
    rw [Homeomorph.symm_apply_apply]; exact places_spec y ω j i

/-- **All directional readings are one**, random size, when only the extremal lengths in unit one converge. -/
theorem free_readers (t : S48.TreeExists) (f : S48.FanTheorem) (h84 : C8_4b) (h82 : L8_2_similarity_actual)
    (hc : FieldCompanionExtension) {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) (hs : IsSharedInput (inputLaw x))
    (hl : HasRawELLimits x (fun _ => 1)) : ∀ᵐ ω ∂x.primary.law, ∀ z i,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i = 1 := by
  let T : CostUnits := ⟨fun _ _ => 1, fun _ _ => 1⟩
  have hTp : T.Positive := fun _ _ => ⟨one_pos, one_pos⟩
  obtain ⟨Ω', m, y, r, hr, hy, he, hxy, hyl⟩ := free_recoupling t f hx hTp
  have hx' : IsSurface .free x := hx
  have hy' : IsSurface .free y := hy
  have p1 : IsProbabilityMeasure x.primary.law := (P703.surface_basic hx').1
  have p2 : IsProbabilityMeasure y.primary.law := (P703.surface_basic hy').1
  have h1 := gap2_of_round hy' (fun _ => rfl) hyl
    (free_round h84 h82 hc hy' (he ▸ hs) (fun _ _ => ⟨one_pos, one_pos⟩) (fun _ => rfl) hyl)
  obtain ⟨φ, hφ, h2⟩ := transfer hr strictMono_id hxy h1
  filter_upwards [h2, P703.raw_tests hl, P703.surface_marks hx', places_tendsto hx'] with ω h3 h4 h5 h6
  exact fun z i => readers_of_gap2 h5 h6 (places_spec x ω) h4 hφ h3 z i

end CriticalFK.P556
#print axioms CriticalFK.P556.free_readers
