import CriticalFK.P1600Family
import CriticalFK.P1600Clauses
import CriticalFK.P1382Plan
import CriticalFK.P557Plan
import CriticalFK.P1599Input

/-! P1600: `P557.Gap2` from the pieces of `P1382Plan`, which are used as they are. The theorem with the proofs of these
pieces is `Gap2_of` in `P1600End`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01 hiding stageRead
open P1382

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The clauses which read finite stages and limit together. -/
def Mixed : Clause := fun _ _ y => S12.L7_2_joint_repaired (primaryExperiment y.primary) ∧
  PrimaryCellComparison y.primary ∧ PrimaryLabels y.primary ∧ ExplorationMesh y.primary ∧
  PrimaryRequests y.primary ∧ PrimaryObservationCauchy y.primary ∧ HasMosaicLimits y.primary ∧
  ∀ᵐ ω ∂y.primary.law, y.SpatialComparison ω

theorem mixed_splice {y : RawSurfaceData Ω} {N : ℕ} (h : ∀ j₀ ≤ N, Mixed Ω (y.restrict (splice N j₀))) :
    Mixed Ω y := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -⟩ := h 0 (Nat.zero_le N)
  refine ⟨joint_splice fun j hj => (h j hj).1, cells_splice h2, labels_splice h3, explorationMesh_splice h4,
    requests_splice h5, cauchy_splice h6, mosaicLimits_splice h7, ?_⟩
  have h8 : ∀ᵐ ω ∂y.primary.law, ∀ j₀ ≤ N, (y.restrict (splice N j₀)).SpatialComparison ω :=
    ae_all_iff.2 fun j => by
      by_cases hj : j ≤ N
      · exact (h j hj).2.2.2.2.2.2.2.mono fun ω hω _ => hω
      · exact Eventually.of_forall fun ω h => absurd h hj
  exact h8.mono fun ω hω => spatial_splice hω

/-- A late recoupling of a chart extraction which has the mixed clauses is a chart extraction. -/
theorem extraction_of_late {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (hx : IsRawChartExtraction x) (h : FollowsLate x e y r) (hm : Mixed Ω' y) (hc : HasMeasurableCharts y.primary)
    (hn : IsNeutralEmbedding y) : IsRawChartExtraction y := by
  obtain ⟨⟨⟨⟨t, fl, d, en, me, -, -, -, -, fi, -, -⟩, -⟩, ms, mh, ac1, ac2, -⟩, -, -⟩ := id hx
  have hp := h.plain
  have b1 := fun j => finite_law hp j
  obtain ⟨b2, b3, b4⟩ := sphere_law hp ms mh
  obtain ⟨c1, c2, c3, c4⟩ := limit_clauses hp d en me fi
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hm
  have hsc : y.primary.scale = x.primary.scale ∘ r := h.2.2.1
  have hX : K13.HasExploration (y.primary.law.map (surfaceInput y)) := by
    obtain ⟨-, -, -, π, -, p1, p2, p3, -⟩ := hp
    exact P1599.input_of_read (κ := .free) hx p1.1 p2 p3
  refine ⟨⟨⟨⟨?_, fun j => ⟨?_, (b1 j).1, ?_⟩, c1, c2, c3, d1, d2, d3, d4, c4, d5, d6⟩, d7⟩,
    b2, b3, b4 ▸ ac1, b4 ▸ ac2, d8⟩, hc, hn, hX⟩
  · rw [hsc]; exact t.comp h.1.tendsto_atTop
  · rw [hsc]; exact (fl (r j)).1
  · rw [(b1 j).2, (fl (r j)).2.2, hsc]; rfl

/-- **`P557.Gap2`** from the pieces of the plan of P1382. Added: the new sample space is standard Borel if the old one is. -/
theorem recoupling_standard (h1 : P1382.Gap1) (h2 : P1382.Gap2) (h3 : P1382.Gap3) (h4 : P1382.Gap4)
    (h5 : P1382.Gap5) (h6 : P1382.Gap6) (h7 : P1382.Gap7) (h8 : P1382.Gap8) (Ω : Type) [MeasurableSpace Ω]
    (y : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits) (hy : P557.OverOneInput y) (hT : ∀ e, (T e).Positive) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (z : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ),
      (StandardBorelSpace Ω → StandardBorelSpace Ω') ∧ StrictMono r ∧
      IsSurfaceFamily z (fun e => (T e).restrict r) ∧ (∀ e, inputLaw (z e) = inputLaw (y e)) ∧ ∀ e j,
        (z e).primary.scale j = (y e).primary.scale (r j) ∧
        (z e).primary.law.map (P557.chartStage (z e) j) = (y e).primary.law.map (P557.chartStage (y e) (r j)) := by
  choose ev hev hC using fun e => all_transfer h2 h3 h4 h5 h6 h7 h8 .free Ω (y e) (hy e).1 (h1 .free Ω (y e) (hy e).1)
  obtain ⟨Ω', m, z, r, hb, hr, hz⟩ := exists_family hy hT (ev := fun e => grow (ev e)) fun e => hev e
  refine ⟨Ω', m, z, r, hb, hr, fun e => ?_, fun e => ?_, fun e j =>
    ⟨congrFun (hz e).1.2.2.1 j, late_chart_law (hz e).1 j⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hz e
    obtain ⟨N, hN⟩ := a1.splice
    exact ⟨extraction_of_late (hy e).1 a1 (mixed_splice fun j hj => hC e Ω' _ _ (hN j hj)) a2 a3,
      fun a j => hT e a (r j), a4, a5, a6⟩
  · obtain ⟨-, -, -, π, Z, N, b1, b2, b3, -⟩ := (hz e).1
    exact P1599.inputLaw_of_read (hy e).1 b1.1 b2 b3

theorem Gap2_of_gaps (h1 : P1382.Gap1) (h2 : P1382.Gap2) (h3 : P1382.Gap3) (h4 : P1382.Gap4)
    (h5 : P1382.Gap5) (h6 : P1382.Gap6) (h7 : P1382.Gap7) (h8 : P1382.Gap8) : CriticalFK.P557.Gap2 := by
  intro Ω _ y T hy hT
  exact recoupling_standard h1 h2 h3 h4 h5 h6 h7 h8 Ω y T hy hT

end CriticalFK.P1600
