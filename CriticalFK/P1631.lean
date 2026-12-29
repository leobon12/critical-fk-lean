import CriticalFK.P1599Input
import CriticalFK.P1631Couple
import CriticalFK.P1382Plan
import CriticalFK.P1382Shared
import CriticalFK.P1384Plan
import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P1650
import CriticalFK.P1651
import CriticalFK.P1652
import CriticalFK.P1653
import CriticalFK.P1654
import CriticalFK.P1655
import CriticalFK.P1656

/-! P1631: `P1384.Gap1` with the repaired limits (`P1600.HasReadingLimits`), from the pieces of `P1382Plan`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1631
open I01 P1382 P1600

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Repaired text of `P1384.Gap1`: in the chart `marks` only the profiles have limits. -/
def Gap1Repaired : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsUnitChartExtraction (n ∘ r) y ∧ P1384.SameCharts x y r ∧
        HasReadingLimits y (sizeUnits b (n ∘ r))

/-- A recoupling of the maps with exactly n edges which has the mixed clauses is an extraction again. -/
theorem unit_of_follows {n : ℕ → ℕ} {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (hx : IsUnitChartExtraction n x) (h : Follows x e y r)
    (hm : S12.L7_2_joint_repaired (primaryExperiment y.primary) ∧
      PrimaryCellComparison y.primary ∧ PrimaryLabels y.primary ∧ ExplorationMesh y.primary ∧
      PrimaryRequests y.primary ∧ PrimaryObservationCauchy y.primary ∧ HasMosaicLimits y.primary ∧
      ∀ᵐ ω ∂y.primary.law, y.SpatialComparison ω)
    (hc : HasMeasurableCharts y.primary) (hn : IsNeutralEmbedding y) : IsUnitChartExtraction (n ∘ r) y := by
  obtain ⟨⟨t, sc, fl, d, en, me, -, -, -, -, fi, -, -⟩, -, ms, mh, h0, ac1, ac2, -, -, -⟩ := id hx
  have b1 := fun j => finite_law h j
  obtain ⟨b2, b3, b4⟩ := sphere_law h ms mh
  obtain ⟨c1, c2, c3, c4⟩ := limit_clauses h d en me fi
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hm
  have hS : y.primary.law.map y.sphere = x.primary.law.map x.sphere := by
    have := congrArg (Measure.map Prod.fst) b4
    rwa [Measure.map_map measurable_fst (b2.prodMk b3), Measure.map_map measurable_fst (ms.prodMk mh)] at this
  have hH : y.primary.law.map y.height = x.primary.law.map x.height := by
    have := congrArg (Measure.map Prod.snd) b4
    rwa [Measure.map_map measurable_snd (b2.prodMk b3), Measure.map_map measurable_snd (ms.prodMk mh)] at this
  have hsc : y.primary.scale = x.primary.scale ∘ r := h.2.2.1
  have hX : UnitClause (y.primary.law.map (surfaceInput y)) := by
    obtain ⟨-, -, -, π, -, p1, p2, p3, -⟩ := id h
    exact P1599.input_of_read (κ := .unit n) hx p1.1 p2 p3
  refine ⟨⟨t.comp h.1.tendsto_atTop, ?_, fun j => ⟨(b1 j).1, ?_⟩, c1, c2, c3, d1, d2, d3, d4, c4, d5, d6⟩, d7, b2, b3,
    ?_, hS ▸ ac1, hS ▸ ac2, d8, hc, hn, hX⟩
  · rw [hsc, sc]; rfl
  · rw [(b1 j).2, (fl (r j)).2, hsc]; rfl
  · have h3 : ∀ᵐ z ∂x.primary.law.map x.height, z = 0 :=
      (ae_map_iff mh.aemeasurable (measurableSet_singleton 0)).2 h0
    rw [← hH] at h3
    exact ae_of_ae_map b3.aemeasurable h3

/-- **Repaired `P1384.Gap1`** from the pieces of the plan of P1382. -/
theorem Gap1Repaired_of (h1 : CriticalFK.P1382.Gap1) (h2 : CriticalFK.P1382.Gap2) (h3 : CriticalFK.P1382.Gap3)
    (h4 : CriticalFK.P1382.Gap4) (h5 : CriticalFK.P1382.Gap5) (h6 : CriticalFK.P1382.Gap6)
    (h7 : CriticalFK.P1382.Gap7) (h8 : CriticalFK.P1382.Gap8) : CriticalFK.P1631.Gap1Repaired := by
  intro n Ω _ x hx
  have hx' : IsSurface (.unit n) x := hx
  obtain ⟨e, he, h⟩ := all_transfer h2 h3 h4 h5 h6 h7 h8 (.unit n) Ω x hx' (h1 (.unit n) Ω x hx')
  obtain ⟨Ω', m, y, r, hf, hc, hn, hl⟩ := exists_reads hx' (T := sizeUnits b n)
    (fun _ j => ⟨b_pos _, one_pos⟩) he
  exact ⟨Ω', m, y, r, hf.1, unit_of_follows hx hf (h Ω' y r hf) hc hn, sameCharts_of_follows hx' hf hc, hl⟩

/-- **Repaired `P1384.Gap1`** from two named statements: all pieces of the plan of P1382 are finished
(P1513, P1514, P1650 to P1656). -/
theorem Gap1Repaired_of_named (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1631.Gap1Repaired :=
  Gap1Repaired_of (Gap1_of_shared (P1513.Gap1_of t f) (P1514.Gap2_of t f)) P1650.Gap2_of P1651.Gap3_of P1652.Gap4_of
    P1653.Gap5_of P1654.Gap6_of P1655.Gap7_of P1656.Gap8_of

/-- The old text implies the repaired one. -/
theorem repaired_of_old (h : CriticalFK.P1384.Gap1) : Gap1Repaired := fun n Ω _ x hx => by
  obtain ⟨Ω', m, y, r, a, b, c, d⟩ := h n Ω x hx
  exact ⟨Ω', m, y, r, a, b, c, readingLimits_of d⟩

end CriticalFK.P1631
#print axioms CriticalFK.P1631.Gap1Repaired_of
#print axioms CriticalFK.P1631.Gap1Repaired_of_named
