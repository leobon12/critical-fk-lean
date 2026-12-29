import CriticalFK.P1600Family
import CriticalFK.P1384Stages

/-! P1631: ONE surface of either kind (random size or exactly n edges) is recoupled so that it follows a list of events and
all readings of L7.26 have limits: values in the charts `sphere` and `finite`, profiles in the chart `marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1631
open I01 P1382 P1600

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **The recoupling with all readings**, for all cost units and all lists of events. -/
theorem exists_reads {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {T : CostUnits} (hT : T.Positive)
    {e : Events Ω} (he : e.Valid x) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      Follows x e y r ∧ HasMeasurableCharts y.primary ∧ IsNeutralEmbedding y ∧ HasReadingLimits y (T.restrict r) := by
  obtain ⟨B, hBm, hB⟩ := exists_normTests
  have hP := (P589.surface_core κ x hx).1
  let f : Events Ω := e.join (nearEvents x B)
  have hf : f.Valid x := he.join (nearEvents_valid (P589.surface_core κ x hx).2.2.1 (height_measurable hx) hBm)
  obtain ⟨E, q, hE, hok⟩ := exists_member hx hT hf
  obtain ⟨t, ht, μ, hμ, hμ1, hZ⟩ := family_coupling (P := x.primary.law) (m := fun _ => memberOf x T f E q) fun _ => hok
  obtain ⟨Z, hZ⟩ := hZ 0
  -- a fast subsequence
  obtain ⟨s, hsm, hsb⟩ := extraction_forall_of_eventually fun k : ℕ =>
    ((bad_bits hok hZ (f.count k)).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k)).and
      ((bad_stage hx hf hok hZ ht (f.count k)).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k))
  have hC := hZ.sub hsm
  have hF : Follows x f (built x (t ∘ s) μ Prod.fst fun z j => Z z (s j)) (t ∘ s) :=
    ⟨ht.comp hsm, hμ, rfl, Prod.fst, fun j z => Z z (s j), ⟨hC.mπ, fun ω => ⟨(ω, fun _ => 0), rfl⟩, hμ1⟩, hC.base,
      fun _ => ⟨rfl, rfl, rfl⟩, fun j => ⟨(hC.stage j).fst.fst, hC.stage j, (stage_measurable hx _).prodMk hok.w, hC.law j⟩,
      built_stage hx hok hC, fun j => (hsb j).1, fun j => (hsb j).2⟩
  refine ⟨_, inferInstance, _, t ∘ s, hF.left, built_charts hC, built_neutral hE hok hC,
    built_reads hT hx hok hC hBm hB (φ := fun c => 2 * c + 1) fun c => ?_⟩
  have a1 : (2 * c + 1) % 2 = 1 := by omega
  have a2 : (2 * c + 1) / 2 = c := by omega
  simp [f, Events.join, nearEvents, a1, a2]

/-- The laws of the inverse charts are kept. -/
theorem sameCharts_of_follows {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {e : Events Ω}
    {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (h : Follows x e y r) (hc : HasMeasurableCharts y.primary) :
    P1384.SameCharts x y r := by
  obtain ⟨-, -, -, π, Z, -, -, -, a4, a5, -⟩ := h
  let _ : MeasurableSpace SphereContinuous := borel _
  intro j
  have hf : Measurable fun p : RawStage × Bits => p.1.2.1.2 := measurable_fst.snd.fst.snd
  refine ⟨(charts_measurable hx (r j)).2, (hc j).2, ?_⟩
  have h1 := congrArg (Measure.map fun p : RawStage × Bits => p.1.2.1.2) (a4 j).2.2.2
  rw [Measure.map_map hf (a4 j).2.1, Measure.map_map hf (a4 j).2.2.1] at h1
  refine (Measure.map_congr ?_).trans h1
  filter_upwards [a5] with ω hω
  exact congrArg Prod.snd (hω j).2.symm

end CriticalFK.P1631
