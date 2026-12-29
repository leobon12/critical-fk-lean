import CriticalFK.P2011Defs
import CriticalFK.P1382Own
import CriticalFK.P1383Final
import CriticalFK.P1385Final
import CriticalFK.P1387Main
import CriticalFK.P1388
import CriticalFK.P1382Use

/-! P2011: the uniformizing charts of an extraction converge uniformly in ITS OWN placements along a subsequence, on its own sample space
(`P1382.transfer_near`: the recoupled extraction converges almost surely, every stage keeps its law, so there is convergence in probability). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2011
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The coordinate is the chart with the area marks, read in the placement. -/
theorem coordinate_place (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (p) :
    primaryCoordinate x.primary ω j (x.primary.placement ω j p) = P579.zPlace (x.primary.finite j ω) p := by
  rw [P703.primary_spec, Homeomorph.symm_apply_apply]; rfl

/-- **The charts settle.** -/
theorem chart_settles (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (h : CriticalFK.I01.C8_4b)
    (hg : CriticalFK.I01.L8_2_similarity_actual) (hc : CriticalFK.I01.FieldCompanionExtension)
    {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) (hs : IsSharedInput (inputLaw x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law, ∃ m : ST1.Sphere ≃ₜ ST1.Sphere,
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (P579.zPlace (x.primary.finite (φ j) ω) p) (m (x.primary.placement ω (φ j) p)) < ε := by
  obtain ⟨B, hBm, hB⟩ := P1382.exists_normTests
  have ho := P703.isotopic_of_homotopic P1387.Gap6_of P1388.Gap7_of
  obtain ⟨Ω', _, y, r, hr, hy, hn, hl, he⟩ := P1382.RawDecoratedRecoupling_of t f Ω x hx (fun _ => 1) (fun _ => one_pos) B hBm
  have hys : IsSharedInput (inputLaw y) := by rw [he]; exact hs
  have := (P703.surface_basic (κ := .free) hx).1
  have := (P703.surface_basic (κ := .free) hy).1
  obtain ⟨φ, hφ, hgap⟩ := P1382.transfer_near hr hB hn
    ((P703.charts_converge (κ := .free) hy hl (P1383.Gap2_final t f h hg hc Ω' y hy hys hl)
      (P1385.Gap4_of t f h hg hc Ω' y hy hys hl) ho).mono fun ω h => h.2)
  refine ⟨φ, hφ, hgap.mono fun ω hω => ⟨S16.prescribedNormalization (x.sphere ω).1.2, fun ε hε => ?_⟩⟩
  filter_upwards [(tendsto_order.1 hω).2 _ (ENNReal.ofReal_pos.2 hε)] with j hj p
  have h1 := (P703.off_le_gap (rawStage x (φ j) ω) (primaryCoordinate x.primary ω (φ j) (x.primary.placement ω (φ j) p))).trans_lt hj
  have h2 := (ENNReal.ofReal_lt_ofReal_iff hε).1 h1
  have h3 : P703.off (rawStage x (φ j) ω) (primaryCoordinate x.primary ω (φ j) (x.primary.placement ω (φ j) p)) =
      dist (S16.prescribedNormalization (x.sphere ω).1.2 (x.primary.placement ω (φ j) p)) (P579.zPlace (x.primary.finite (φ j) ω) p) := by
    unfold P703.off
    rw [← coordinate_place]
    exact congrArg (fun z => dist (S16.prescribedNormalization (x.sphere ω).1.2 z) _) (Homeomorph.symm_apply_apply _ _)
  rw [h3, dist_comm] at h2
  exact h2

end CriticalFK.P2011
#print axioms CriticalFK.P2011.chart_settles
