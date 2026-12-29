import CriticalFK.P534Primary
import CriticalFK.P1702Final
import CriticalFK.P1164Area

/-! P534: **the spatial comparison for exact sizes**, before the marks are placed (after `P1702.ready_ae`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P534
open S08 S48 I01 P1637 P1702

theorem unit_spatial (hM : CriticalFK.S48.FanMesh) {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (hΦ : IsFan Φ) (h0 : Φ.start = none)
    [MeasurableSpace Y] {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {n : ℕ → ℕ}
    (hx : IsUnitPrimaryExtraction n x.primary) (hq : Measurable q) (hμ : UnitCore Φ (x.primary.law.map q))
    (h : ∀ᵐ y ∂x.primary.law, 0 < (q y).2.1 ∧ Welded Φ (q y).2 (e y) ∧ Upright (e y) ∧ P661.Placed Φ (rawOf x q e) y ∧
        Fits Φ (q y).2 (e y) (embeddedPart x y)) : ∀ᵐ y ∂x.primary.law, BareSpatial x y := by
  obtain ⟨hn, hsc, hfin, -, -, -, -, -, hlab, hmesh, -, hreq, -⟩ := hx
  have hP : ∀ j, 0 < x.primary.scale j := fun j => by rw [hsc]; exact unitScale_pos _
  have hs : Tendsto x.primary.scale atTop atTop := by rw [hsc]; exact unitScale_tendsto.comp hn
  have core : ∀ {p : Core Z → Prop}, (∀ᵐ c ∂x.primary.law.map q, p c) → ∀ᵐ y ∂x.primary.law, p (q y) := fun h1 => ae_of_ae_map hq.aemeasurable h1
  have hgood : ∀ᵐ y ∂x.primary.law, ∀ j, FiniteGood (x.primary.finite j y) := ae_all_iff.2 fun j => by
    have h1 := (P1164.exact_ac_pair (n j) (hP j)).ae_le (finiteGood_ae (x.primary.scale j))
    rw [← (hfin j).2] at h1
    exact ae_of_ae_map (hfin j).1.aemeasurable h1
  filter_upwards [h, core (hμ.typical hM hΦ), core (hμ.fan hΦ (P1378.fine_ae hM hΦ)), hgood, hlab, hmesh, hreq,
    core (hμ.fan hΦ (P913.sampleGood_ae hΦ))] with y ⟨a1, a2, a3, a4, a5⟩ a6 a7 a8 a9 a10 a11 a12
  have hr : Ready Φ x q e y := by
    refine ⟨h0, a3, a4, a5, a6.tame, a7, a12, a8, ⟨hP, hs, a1, a2, fun ε hε => ⟨a4.flags ε hε, a4.callers ε hε⟩,
      fun a => (a9 a).2.2.2, fun side a => ?_⟩, ?_, ?_⟩
    · change gluedCell Φ (q y).2 (e y) (sideAddress side a) = _
      have h1 : P661.sideOf (sideAddress side a) = (side, a) := by cases side <;> cases a <;> rfl
      unfold gluedCell
      rw [h1]
    · change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _
      rw [ae_dirac_eq, eventually_pure]
      exact a10
    · change ∀ᵐ u ∂(Measure.dirac () : Measure Unit), _
      rw [ae_dirac_eq, eventually_pure]
      exact a11
  exact hr.bare P1728.Gap1_of P1729.Gap2_of P1730.Gap3_of P1731.Gap4_of P1732.Gap5_of

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_spatial
