import CriticalFK.P1911Nice
import CriticalFK.P1911Defs

/-! P1911: **the constant of the limit** (`total_loops`): the mass of the weighted marked law is the mean of the sum of s^5 exp(-s-1/s) over the loops. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)
open S08 S09 I01
open P1699 (Marks freeMarks)

variable {ℓ : ST2.State × Loop → ℝ}

theorem lengthWeight_measurable : Measurable lengthWeight := (P1758.weight_measurable P1816.shape).ennreal_ofReal

/-- The Palm measure as a sum over the loops. -/
theorem palm_loops (hℓ : Measurable ℓ) : ∫⁻ d, lengthWeight (ℓ (d.1, d.2.2.1)) ∂criticalDecoratedPalm =
    ∫⁻ T, ∫⁻ l, lengthWeight (ℓ (T.1, l)) ∂loopCounting T.2 ∂P701.sphereLoops := by
  have m : Measurable fun d : DecoratedPalmPoint => lengthWeight (ℓ (d.1, d.2.2.1)) :=
    lengthWeight_measurable.comp (hℓ.comp (by fun_prop : Measurable fun d : DecoratedPalmPoint => (d.1, d.2.2.1)))
  unfold criticalDecoratedPalm decoratedLoopPalm
  refine (Measure.lintegral_bind P170.decorated_measurable.aemeasurable m.aemeasurable).trans (lintegral_congr fun T => ?_)
  have mg : Measurable fun y : Loop × Bool => ((T.1, T.2, y.1, y.2) : DecoratedPalmPoint) := by fun_prop
  refine (lintegral_map m mg).trans ?_
  have := P170.counting_sfinite T.2
  have m2 : Measurable fun y : Loop × Bool => lengthWeight (ℓ (T.1, y.1)) :=
    lengthWeight_measurable.comp (hℓ.comp (by fun_prop : Measurable fun y : Loop × Bool => (T.1, y.1)))
  refine (lintegral_prod _ m2.aemeasurable).trans (lintegral_congr fun l => ?_)
  rw [P170.fairSide_lintegral, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **The constant.** -/
theorem total_loops (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) (hℓ : P1758.IsLength ℓ) :
    total ℓ = ∫⁻ T, ∫⁻ l, lengthWeight (ℓ (T.1, l)) ∂loopCounting T.2 ∂P701.sphereLoops := by
  obtain ⟨J, sJ, j₁, j₂, hgood, hJ, -⟩ := P1699.records h9 hL hC
  have hlen := P1919.moved_length h9 hL hC j₂ hgood hJ hℓ
  have mv : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 :=
    P782.measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)
  have mr : Measurable fun r : CutRecord => lengthWeight r.2.1.1.1 := lengthWeight_measurable.comp (by fun_prop)
  have m1 : Measurable fun d : DecoratedPalmPoint => lengthWeight (ℓ (d.1, d.2.2.1)) :=
    lengthWeight_measurable.comp (hℓ.borel.comp (by fun_prop : Measurable fun d : DecoratedPalmPoint => (d.1, d.2.2.1)))
  have mB := P1919.blueInt_measurable hℓ.borel (g := fun _ => 1) measurable_const
  have e0 : total ℓ = ∫⁻ d, P1919.blueInt ℓ (fun _ => 1) d ∂criticalDecoratedPalm := by
    rw [← P1919.exact_int hℓ.borel measurable_const, lintegral_one]; rfl
  have r1 : ∀ d, P1919.refr (fun _ => 1) d = 1 := fun d => by simp [P1919.refr, P1919.marked]
  have e1 : ∫⁻ d, P1919.blueInt ℓ (fun _ => 1) d ∂criticalDecoratedPalm = ∫⁻ r, lengthWeight r.2.1.1.1 ∂J := by
    rw [← hJ, lintegral_map mB mv]
    refine (Measure.lintegral_compProd (mB.comp mv)).trans (lintegral_congr_ae ?_)
    filter_upwards [Measure.ae_ae_of_ae_compProd hlen, hgood] with r h1 h2
    have := P1919.record_refr h2.1 (g := fun _ => 1) measurable_const h1
    rw [r1, mul_one] at this
    exact this.symm
  have e2 : ∫⁻ d, lengthWeight (ℓ (d.1, d.2.2.1)) ∂criticalDecoratedPalm = ∫⁻ r, lengthWeight r.2.1.1.1 ∂J := by
    rw [← hJ, lintegral_map m1 mv]
    have e3 : ∫⁻ x, lengthWeight (ℓ ((P623.movedPalm x.1.1 x.2).1, (P623.movedPalm x.1.1 x.2).2.2.1)) ∂(J ⊗ₘ freeMarks) =
        ∫⁻ x, lengthWeight x.1.2.1.1.1 ∂(J ⊗ₘ freeMarks) := lintegral_congr_ae (hlen.mono fun x hx => congrArg lengthWeight hx)
    refine e3.trans ?_
    rw [Measure.lintegral_compProd (f := fun x : CutRecord × Marks => lengthWeight x.1.2.1.1.1) (mr.comp measurable_fst)]
    refine lintegral_congr fun r => ?_
    change ∫⁻ _ : Marks, lengthWeight r.2.1.1.1 ∂freeMarks r = _
    rw [lintegral_const, measure_univ, mul_one]
  rw [e0, e1, ← e2, palm_loops hℓ.borel]

end CriticalFK.P1911
