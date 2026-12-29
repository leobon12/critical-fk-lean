import CriticalFK.P493FlowCompletion

/-! Measurability of the matching when the outside datum is a parameter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
variable {O X : Type*} [MeasurableSpace O] [MeasurableSpace X]

theorem measurable_matchingTake_parameter (μ : Measure X) [SFinite μ]
    {B : Set (O × X)} (hB : MeasurableSet B)
    {p : O → ℝ≥0∞} (hp : Measurable p)
    {r : O × X → ℝ≥0∞} (hr : Measurable r) :
    Measurable fun z : O × X =>
      matchingTake μ (Prod.mk z.1 ⁻¹' B) (p z.1) (fun x => r (z.1, x)) z.2 := by
  let I : O → ℝ≥0∞ := fun o => ∫⁻ x, B.indicator r (o, x) ∂μ
  have hI : Measurable I := (hr.indicator hB).lintegral_prod_right'
  have he (o : O) : (∫⁻ x in Prod.mk o ⁻¹' B, r (o, x) ∂μ) = I o := by
    dsimp [I]
    rw [← lintegral_indicator (hB.preimage measurable_prodMk_left)]
    rfl
  have hm : Measurable fun z : O × X =>
      if I z.1 ≤ p z.1 then B.indicator r z
      else (p z.1 / I z.1) * B.indicator r z :=
    Measurable.ite (measurableSet_le (hI.comp measurable_fst) (hp.comp measurable_fst))
      (hr.indicator hB)
      (((hp.comp measurable_fst).div (hI.comp measurable_fst)).mul (hr.indicator hB))
  convert hm using 1
  funext z
  simp only [matchingTake, he]
  split_ifs <;> simp [Set.indicator, Set.mem_preimage]

theorem measurable_matchingResidual_parameter (μ : Measure X) [SFinite μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) (n : ℕ) :
    Measurable fun z : O × X =>
      matchingResidual μ (fun i => Prod.mk z.1 ⁻¹' B i) (fun i => p i z.1) n z.2 := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.sub (measurable_matchingTake_parameter μ (hB n) (hp n) ih)

theorem measurable_matchingFlow_parameter (μ : Measure X) [SFinite μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) (n : ℕ) :
    Measurable fun z : O × X =>
      matchingFlow μ (fun i => Prod.mk z.1 ⁻¹' B i) (fun i => p i z.1) n z.2 :=
  measurable_matchingTake_parameter μ (hB n) (hp n)
    (measurable_matchingResidual_parameter μ hB hp n)

theorem measurable_completedFlow_parameter (μ : Measure X) [SFinite μ]
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n))
    {f : ℕ → O × X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    Measurable fun z : O × X =>
      completedFlow μ (fun i => p i z.1) (fun i x => f i (z.1, x)) n z.2 := by
  have hq (n : ℕ) : Measurable fun o => ∫⁻ x, f n (o, x) ∂μ :=
    (hf n).lintegral_prod_right'
  have hm : Measurable fun o => flowMass μ (fun i x => f i (o, x)) :=
    Measurable.ennreal_tsum hq
  have hr : Measurable fun o => flowReserve μ (fun i x => f i (o, x)) :=
    measurable_const.sub (measurable_const.mul hm)
  exact (measurable_const.mul (hf n)).add
    ((measurable_const.sub (measurable_const.mul (Measurable.ennreal_tsum hf))).mul
      (((hp n).comp measurable_fst |>.sub
        (measurable_const.mul ((hq n).comp measurable_fst))).div (hr.comp measurable_fst)))

def parameterRows (μ : Measure X) (B : ℕ → Set (O × X))
    (p : ℕ → O → ℝ≥0∞) : Set (O × X) :=
  {z | z.2 ∈ matchingRows μ (fun i => Prod.mk z.1 ⁻¹' B i) (fun i => p i z.1)}

def parameterColumns (μ : Measure X) (B : ℕ → Set (O × X))
    (p : ℕ → O → ℝ≥0∞) : Set (O × ℕ) :=
  {z | z.2 ∈ matchingColumns μ (fun i => Prod.mk z.1 ⁻¹' B i) (fun i => p i z.1)}

theorem measurableSet_parameterRows (μ : Measure X) [SFinite μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) :
    MeasurableSet (parameterRows μ B p) := by
  unfold parameterRows matchingRows
  simp only [mem_setOf_eq, setOf_exists, mem_iUnion]
  exact MeasurableSet.iUnion fun n => measurableSet_eq_fun
    (measurable_matchingResidual_parameter μ hB hp n) measurable_const

theorem measurable_matchingAvailable_parameter (μ : Measure X) [SFinite μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) (n : ℕ) :
    Measurable fun o => ∫⁻ x in Prod.mk o ⁻¹' B n,
      matchingResidual μ (fun i => Prod.mk o ⁻¹' B i) (fun i => p i o) n x ∂μ := by
  have hm := ((measurable_matchingResidual_parameter μ hB hp n).indicator (hB n)).lintegral_prod_right'
    (ν := μ)
  convert hm using 1
  funext o
  rw [← lintegral_indicator ((hB n).preimage measurable_prodMk_left)]
  rfl

theorem measurableSet_parameterColumns (μ : Measure X) [SFinite μ]
    {B : ℕ → Set (O × X)} (hB : ∀ n, MeasurableSet (B n))
    {p : ℕ → O → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) :
    MeasurableSet (parameterColumns μ B p) := by
  have he : parameterColumns μ B p = ⋃ n : ℕ,
      {o | p n o ≤ ∫⁻ x in Prod.mk o ⁻¹' B n,
        matchingResidual μ (fun i => Prod.mk o ⁻¹' B i) (fun i => p i o) n x ∂μ} ×ˢ {n} := by
    ext z
    simp [parameterColumns, matchingColumns]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_le (hp n) (measurable_matchingAvailable_parameter μ hB hp n)).prod
      (measurableSet_singleton n)

#print axioms measurable_completedFlow_parameter
#print axioms measurableSet_parameterColumns
end CriticalFK.P493
