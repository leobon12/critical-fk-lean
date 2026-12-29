import CriticalFK.P1872Law

/-! P1872: the law of the two fields of an ordinary extraction as an integral over height, critical sphere and auxiliary field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open ST2 I01 S10

/-- The integral over the walls, with both colours. -/
def mixed (φ : P567.FieldPair → ℝ≥0∞) (X : P1758.Place) : ℝ≥0∞ :=
  ∫⁻ w, 1/2 * (φ (realField X.1.1 X.2,w.1) + φ (realField X.1.1 X.2,half w.1)) ∂fieldCompanionKernel X.1

theorem fair_kernel [IsMarkovKernel fieldCompanionKernel] {φ : P567.FieldPair → ℝ≥0∞} (hφ : Measurable φ) (X : P1758.Place) (L : ST3.Loop) :
    ∫⁻ β, ∫⁻ w, φ (P705.targetFields ((X.1,(L,β),X.2),w)) ∂P705.targetKernel (X.1,(L,β),X.2) ∂S08.fairSide = mixed φ X := by
  have hφt : Measurable fun q => φ (P705.targetFields q) := hφ.comp P705.targetFields_measurable
  have hp (β : Bool) : Measurable (P705.paintTarget (X.1,(L,β),X.2)) :=
    P705.paintTarget_measurable.comp (measurable_const.prodMk measurable_id)
  have hv (β : Bool) : Measurable fun w => φ (P705.targetFields ((X.1,(L,β),X.2),w)) := hφt.comp (measurable_const.prodMk measurable_id)
  have hv2 (β : Bool) : Measurable fun w => φ (P705.targetFields ((X.1,(L,β),X.2),P705.paintTarget (X.1,(L,β),X.2) w)) :=
    (hv β).comp (hp β)
  have e (β : Bool) : ∫⁻ w, φ (P705.targetFields ((X.1,(L,β),X.2),w)) ∂P705.targetKernel (X.1,(L,β),X.2) =
      ∫⁻ w, φ (P705.targetFields ((X.1,(L,β),X.2),P705.paintTarget (X.1,(L,β),X.2) w)) ∂fieldCompanionKernel X.1 := by
    rw [P705.targetKernel_apply, lintegral_map (hv β) (hp β)]
  simp only [e]
  rw [P170.fairSide_lintegral, ← lintegral_const_mul _ (hv2 _), ← lintegral_const_mul _ (hv2 _), ← lintegral_add_left ((hv2 _).const_mul _)]
  refine lintegral_congr fun w => ?_
  rw [← fair_paint X.1 L X.2 φ w, P170.fairSide_lintegral]

/-- The two fields as a function of a place and a wall sample. -/
def pairOf (T : AuxiliaryField → AuxiliaryField) (q : P1758.Place × WallSample) : P567.FieldPair := (realField q.1.1.1 q.1.2,T q.2.1)

theorem measurable_pairOf {T : AuxiliaryField → AuxiliaryField} (hT : Measurable T) : Measurable (pairOf T) := by
  have h1 : Measurable fun q : P1758.Place × WallSample => ((q.1.1.1,q.1.2) : State × ℝ) :=
    measurable_fst.fst.fst.prodMk measurable_fst.snd
  exact (measurable_realField.comp h1).prodMk (hT.comp measurable_snd.fst)

theorem measurable_mixed [IsMarkovKernel fieldCompanionKernel] {φ : P567.FieldPair → ℝ≥0∞} (hφ : Measurable φ) : Measurable (mixed φ) := by
  let κ : Kernel P1758.Place WallSample := fieldCompanionKernel.comap Prod.fst measurable_fst
  have h : Measurable fun q => 1/2 * (φ (pairOf id q) + φ (pairOf half q)) :=
    ((hφ.comp (measurable_pairOf measurable_id)).add (hφ.comp (measurable_pairOf measurable_half))).const_mul _
  exact h.lintegral_kernel_prod_right' (κ := κ)

/-- The sum over the loops of one place. -/
theorem one_place [IsMarkovKernel fieldCompanionKernel] {W : ℝ → ℝ → ℝ≥0∞} (hW : Measurable fun q : ℝ × ℝ => W q.1 q.2)
    {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ) {φ : P567.FieldPair → ℝ≥0∞} (hφ : Measurable φ) (X : P1758.Place) :
    ∫⁻ L, (if P705.Splits L then W (ℓ (X.1.1,L)) X.2 else 0) *
      ∫⁻ β, ∫⁻ w, φ (P705.targetFields ((X.1,(L,β),X.2),w)) ∂P705.targetKernel (X.1,(L,β),X.2) ∂S08.fairSide ∂S08.loopCounting X.1.2 =
      loopSum W ℓ X * mixed φ X := by
  have h2 : Measurable fun L : ST3.Loop => ℓ (X.1.1,L) := hℓ.comp (measurable_const.prodMk measurable_id)
  have h3 : Measurable fun l : ℝ => W l X.2 := hW.comp (measurable_id.prodMk measurable_const)
  have h1 : Measurable fun L : ST3.Loop => if P705.Splits L then W (ℓ (X.1.1,L)) X.2 else 0 :=
    Measurable.ite P705.splits_measurable (h3.comp h2) measurable_const
  exact (lintegral_congr fun L => congrArg _ (fair_kernel hφ X L)).trans (lintegral_mul_const _ h1)

/-- **The law of the two fields.** -/
theorem fieldLaw_sum (H : P1761.WallInputs) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {b p c κ : ℝ} {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ)
    (h : x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) = P1871.palmMeasure ℓ b p c κ)
    {φ : P567.FieldPair → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ F, φ F ∂P567.fieldLaw x = ∫⁻ t, ∫⁻ s, ∫⁻ J, loopSum (weight b p c κ) ℓ ((s,loopsOf J),t) * φ (realField s t,J) ∂auxiliaryLaw
      ∂(Pcrit : Measure State) := by
  have hK := P513.FieldCompanionExtension_of H.cle H.six.1
  have := hK.1
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsProbabilityMeasure (P1871.palmMeasure ℓ b p c κ) := by
    rw [← h]
    exact (Measure.isProbabilityMeasure_map_iff (P705.markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)).aemeasurable).2
      inferInstance
  have hφt : Measurable fun q => φ (P705.targetFields q) := hφ.comp P705.targetFields_measurable
  have hG : Measurable fun v : MarkedTarget => ∫⁻ w, φ (P705.targetFields (v,w)) ∂P705.targetKernel v := hφt.lintegral_kernel_prod_right'
  rw [P1871.fieldLaw_eq hx h, lintegral_map hφ P705.targetFields_measurable, Measure.lintegral_compProd hφt, palm_lintegral hℓ b p c κ hG]
  -- the colour
  have hE := measurable_mixed hφ
  have hW := measurable_weight b p c κ
  have hSX := measurable_loopSum hW hℓ
  refine (lintegral_congr fun X => one_place (W := weight b p c κ) hW hℓ hφ X).trans ((lintegral_prod_symm _ (hSX.mul hE).aemeasurable).trans (lintegral_congr fun t => ?_))
  have hψ : Measurable fun q : State × AuxiliaryField => φ (realField q.1 t,q.2) := by
    have h1 : Measurable fun q : State × AuxiliaryField => ((q.1,t) : State × ℝ) := measurable_fst.prodMk measurable_const
    exact hφ.comp ((measurable_realField.comp h1).prodMk measurable_snd)
  have hSt : Measurable fun a : P701.Target => loopSum (weight b p c κ) ℓ (a,t) := hSX.comp (measurable_id.prodMk measurable_const)
  exact one_height H hSt hψ

end CriticalFK.P1872
