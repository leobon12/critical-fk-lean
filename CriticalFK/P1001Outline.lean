import CriticalFK.P888Plan
import CriticalFK.P607Marks

/-! P1001: reduction of the joint root law to marking and the field law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1001
open S49 ST3 P719

def fieldMean (F : ℝ × PField → ℝ≥0∞) (h : HField) : ℝ≥0∞ :=
  P607.halfTest (fun q => F (total h, q.1)) 0 h

def loopMean (Φ : ℝ × Core → ℝ≥0∞) (q : ℝ × PField) : ℝ≥0∞ :=
  ∫⁻ Γ, Φ (q.1, (q.2, Γ)) ∂nest

theorem measurable_loopMean {Φ : ℝ × Core → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (loopMean Φ) :=
  (hΦ.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'

def Marking : Prop := ∀ (R : Reader), Reads R →
  ∀ V : MDuo → Core, P888.ViewVersion R V →
  ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
    ∫⁻ p, Φ (total p.1.1, V p) ∂markedLaw =
      ∫⁻ h, fieldMean (loopMean Φ) h ∂S41.D2

def Fields : Prop := ∀ F : ℝ × PField → ℝ≥0∞, Measurable F →
  ∫⁻ h, fieldMean F h ∂S41.D2 =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ *
      ∫⁻ h, F (l, h) ∂discLaw 2 l

theorem outline (hm : Marking) (hf : Fields) : P888.Gap2 := by
  intro R hR V hV Φ hΦ
  rw [hm R hR V hV Φ hΦ, hf _ (measurable_loopMean hΦ)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l hl
  dsimp only
  congr 1
  exact (lintegral_prod (μ := discLaw 2 l) (ν := nest) _ ((hΦ.comp
    (measurable_const.prodMk measurable_id)).aemeasurable)).symm

end CriticalFK.P1001
#print axioms CriticalFK.P1001.outline
