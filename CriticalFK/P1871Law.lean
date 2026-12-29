import CriticalFK.P1871Defs
import CriticalFK.P1816Defs
import CriticalFK.P705Sides

/-! P1871: the measure `palmMeasure` as an integral over places, loops and colours. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1871
open I01 P701 P1758
open ST3 (Loop Occurrence occurrenceLoop)

theorem dens_measurable {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) (b p c κ : ℝ) : Measurable (dens ℓ b p c κ) := by
  have h1 : Measurable fun q : Place × Loop => ℓ (q.1.1.1,q.2) := hℓ.comp (measurable_fst.fst.fst.prodMk measurable_snd)
  have h2 : Measurable fun q : Place × Loop => Real.exp q.1.2 := Real.measurable_exp.comp measurable_fst.snd
  have h3 : Measurable fun q : Place × Loop => κ * ℓ (q.1.1.1,q.2) * Real.exp q.1.2 := (h1.const_mul κ).mul h2
  have h4 : Measurable fun q : Place × Loop => Real.exp (b * q.1.2) := Real.measurable_exp.comp (measurable_fst.snd.const_mul b)
  exact (((h4.const_mul c).mul (h3.pow_const p)).mul (Real.measurable_exp.comp (h3.neg.sub h3.inv))).ennreal_ofReal

theorem arrange_measurable : Measurable arrange := by unfold arrange; fun_prop

/-- The integral over all places, loops and colours. -/
def total (ℓ : ST2.State × Loop → ℝ) (B : Set MarkedTarget) : ℝ≥0∞ :=
  ∫⁻ X : Place, ENNReal.ofReal (Real.exp (-4 * X.2)) * ∫⁻ l, loopWeight P1816.shape ℓ X l *
    ∫⁻ β, B.indicator 1 (X.1,(l,β),X.2) ∂S08.fairSide ∂S08.loopCounting X.1.2 ∂sphereLoops.prod volume

/-- Mean over the colours. -/
def colour (B : Set MarkedTarget) (q : Place × Loop) : ℝ≥0∞ :=
  ∫⁻ β, B.indicator (1 : MarkedTarget → ℝ≥0∞) (q.1.1,(q.2,β),q.1.2) ∂S08.fairSide

theorem colour_measurable {B : Set MarkedTarget} (hB : MeasurableSet B) : Measurable (colour B) := by
  have m := fun β : Bool => (measurable_one.indicator hB : Measurable (B.indicator (1 : MarkedTarget → ℝ≥0∞))).comp
    (by fun_prop : Measurable fun q : Place × Loop => ((q.1.1,(q.2,β),q.1.2) : MarkedTarget))
  unfold colour
  simp only [P170.fairSide_lintegral]
  exact ((m false).const_mul _).add ((m true).const_mul _)

theorem total_same {ℓ ℓ' : ST2.State × Loop → ℝ} (h : IsLength ℓ) (h' : IsLength ℓ') {B : Set MarkedTarget} (hB : MeasurableSet B) :
    total ℓ B = total ℓ' B := by
  have h1 : ∀ᵐ X : Place ∂sphereLoops.prod volume, ∀ i : Occurrence X.1.2, ℓ (X.1.1,occurrenceLoop i) = ℓ' (X.1.1,occurrenceLoop i) :=
    Measure.quasiMeasurePreserving_fst.ae ((h.eq.and h'.eq).mono fun T hT i => (hT.1 i).trans (hT.2 i).symm)
  refine lintegral_congr_ae (h1.mono fun X hX => ?_)
  have m := fun {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) =>
    ((loopWeight_measurable P1816.shape hℓ).mul (colour_measurable hB)).comp (measurable_prodMk_left (x := X))
  dsimp only
  congr 1
  refine (counting_int (m h.borel)).trans (Eq.trans ?_ (counting_int (m h'.borel)).symm)
  refine tsum_congr fun i => ?_
  simp only [Function.comp_apply, Pi.mul_apply, loopWeight, hX i]

theorem dens_eq (ℓ : ST2.State × Loop → ℝ) {c : ℝ} (hc : 0 < c) (q : Place × Loop) :
    dens ℓ (-4) 5 c 1 q = ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (-4 * q.1.2)) * loopWeight P1816.shape ℓ q.1 q.2) := by
  have e : loopWeight P1816.shape ℓ q.1 q.2 =
      ENNReal.ofReal (P1816.shape.weight (Real.exp q.1.2 * ℓ (q.1.1.1,q.2))) := rfl
  rw [e, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc.le]
  unfold dens P1816.shape Shape.weight
  dsimp only
  rw [show (1:ℝ) * ℓ (q.1.1.1,q.2) * Real.exp q.1.2 = Real.exp q.1.2 * ℓ (q.1.1.1,q.2) by ring, one_mul, one_div]
  congr 1
  ring

theorem split_colour (B : Set MarkedTarget) (q : Place × Loop) :
    {q : Place × Loop | P705.Splits q.2}.indicator (colour B) q = colour (B ∩ {w | P705.Splits w.2.1.1}) q := by
  by_cases h : P705.Splits q.2
  · rw [indicator_of_mem (show q ∈ {q : Place × Loop | P705.Splits q.2} from h)]
    refine lintegral_congr fun β => ?_
    have : ((q.1.1,(q.2,β),q.1.2) : MarkedTarget) ∈ B ∩ {w : MarkedTarget | P705.Splits w.2.1.1} ↔
      (q.1.1,(q.2,β),q.1.2) ∈ B := and_iff_left h
    simp only [indicator, this]
  · rw [indicator_of_notMem (show q ∉ {q : Place × Loop | P705.Splits q.2} from h)]
    refine ((lintegral_congr fun β => ?_).trans lintegral_zero).symm
    exact indicator_of_notMem (fun k => h k.2) _

theorem palm_colour (ℓ : ST2.State × Loop → ℝ) (b p c κ : ℝ) {B : Set MarkedTarget} (hB : MeasurableSet B) :
    palmMeasure ℓ b p c κ B = ∫⁻ q, colour (B ∩ {w | P705.Splits w.2.1.1}) q
      ∂(sphereLoops.prod (volume : Measure ℝ) ⊗ₘ loopsOf).withDensity (dens ℓ b p c κ) := by
  have hS : MeasurableSet {q : Place × Loop | P705.Splits q.2} := measurable_snd P705.splits_measurable
  rw [palmMeasure, Measure.map_apply arrange_measurable hB, Measure.prod_apply (arrange_measurable hB), ← lintegral_indicator hS]
  refine lintegral_congr fun q => ?_
  rw [← split_colour]
  refine congrArg (fun F : Place × Loop → ℝ≥0∞ => {q : Place × Loop | P705.Splits q.2}.indicator F q) (funext fun q => ?_)
  exact (lintegral_indicator_one (Set.to_countable (Prod.mk q ⁻¹' (arrange ⁻¹' B))).measurableSet).symm

/-- The measure of the statement as an integral. -/
theorem palm_apply {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) {c : ℝ} (hc : 0 < c) {B : Set MarkedTarget} (hB : MeasurableSet B) :
    palmMeasure ℓ (-4) 5 c 1 B = ENNReal.ofReal c * total ℓ (B ∩ {w | P705.Splits w.2.1.1}) := by
  have hB' : MeasurableSet (B ∩ {w : MarkedTarget | P705.Splits w.2.1.1}) :=
    hB.inter (measurable_snd.fst.fst P705.splits_measurable)
  rw [palm_colour _ _ _ _ _ hB]
  have mG := colour_measurable hB'
  have mw : Measurable fun q : Place × Loop => loopWeight P1816.shape ℓ q.1 q.2 := loopWeight_measurable P1816.shape hℓ
  have md := dens_measurable hℓ (-4) 5 c 1
  have e : total ℓ (B ∩ {w | P705.Splits w.2.1.1}) = ∫⁻ X : Place, ENNReal.ofReal (Real.exp (-4 * X.2)) *
      ∫⁻ l, loopWeight P1816.shape ℓ X l * colour (B ∩ {w | P705.Splits w.2.1.1}) (X,l) ∂loopsOf X ∂sphereLoops.prod volume := rfl
  generalize colour (B ∩ {w | P705.Splits w.2.1.1}) = G at mG e ⊢
  rw [e, lintegral_withDensity_eq_lintegral_mul _ md mG, Measure.lintegral_compProd (md.mul mG),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun X => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun l => ?_
  rw [Pi.mul_apply, dens_eq ℓ hc]
  simp only [mul_assoc]

end CriticalFK.P1871
