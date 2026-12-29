import CriticalFK.P521Optima
import CriticalFK.P521Circuits
import CriticalFK.P521Follow

/-! P521: P9.7-optima, P9.7 and the localization step of (9.9) for the ordinary experiment. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P521

/-- E9.9-localization, p.167, repaired: P9.7 is about extractions with a finite upper optimum. -/
def E9_9_localization_repaired : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω),
      (x.val.comparison ξ D).C 0 < ∞ →
      ∀ᵐ ω ∂x.val.law, S18.E9_9_localization
        (x.val.passage ξ.val 0) ω (x.val.metric ξ D ω)

theorem E9_9_localization_repaired_of (h1 : CriticalFK.I01.OrdinaryShortcutInput) :
    E9_9_localization_repaired := by
  intro ξ D hD Ω _ x hfin
  obtain ⟨q, a, b, hq, hq8, ha, hb, hin⟩ := h1 ξ D hD
  have h := hin Ω x
  rw [I01.ordinary_upperOptimum] at hfin
  have hC := (P368.U9_optima_of Ω _ _ x.val.law (x.val.passage ξ.val 0) (x.val.metric ξ D)).1
    _ (ENNReal.coe_toNNReal hfin.ne).symm
  filter_upwards [circuits_of_upper ξ.property (by norm_num) (by norm_num) hq (by linarith) ha hb h hC,
    h.2.2.2.2.1] with ω hS hd
  exact localization_at (h.2.2.2.1 0).2.2 (h.2.2.2.1 0).1 hd.1 hS

/-- The statement of the list; its text is now the repaired one. -/
theorem E9_9_localization_of (h1 : CriticalFK.I01.OrdinaryShortcutInput) :
    CriticalFK.I01.E9_9_localization := E9_9_localization_repaired_of h1

/-- The input of L9.5 contains the structural input, so one hypothesis serves all three. -/
theorem extractionInput_of_shortcutInput (h : CriticalFK.I01.OrdinaryShortcutInput) :
    CriticalFK.I01.OrdinaryExtractionInput := by
  intro ξ D hD
  obtain ⟨q, a, b, hq, hq8, ha, hb, hin⟩ := h ξ D hD
  exact ⟨1 / 10, q, a, b, by norm_num, hq, by linarith, ha, hb, hin⟩

example : CriticalFK.I01.OrdinaryExtractionInput → CriticalFK.I01.P9_7_optima := P9_7_optima_of
example : CriticalFK.I01.P9_7_no_gap → CriticalFK.I01.OrdinaryExtractionInput → CriticalFK.I01.P9_7 :=
  P9_7_of
example : CriticalFK.I01.OrdinaryShortcutInput → CriticalFK.I01.E9_9_localization :=
  E9_9_localization_of

#print axioms P9_7_optima_of
#print axioms P9_7_of
#print axioms E9_9_localization_of
#print axioms circuits_of_upper
#print axioms localization_at
end CriticalFK.P521
