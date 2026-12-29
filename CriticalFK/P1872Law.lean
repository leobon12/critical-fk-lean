import CriticalFK.P1872Colour
import CriticalFK.P1871Use

/-! P1872: the law of the two fields of an ordinary extraction. Density over critical sphere, height and auxiliary field J: the
sum over the loops of J which split 0 from ∞ of the weight of their length. The fair colour of the first mark removes the colours. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open ST2 I01 S10
open P701 (Target)

/-- The weight of a loop of length l on the sphere with height t. -/
def weight (b p c κ l t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c * Real.exp (b * t) * (κ * l * Real.exp t) ^ p * Real.exp (-(κ * l * Real.exp t) - (κ * l * Real.exp t)⁻¹))

/-- The sum over the loops which split 0 from ∞. -/
def loopSum (W : ℝ → ℝ → ℝ≥0∞) (ℓ : State × ST3.Loop → ℝ) (X : P1758.Place) : ℝ≥0∞ :=
  ∫⁻ L, (if P705.Splits L then W (ℓ (X.1.1,L)) X.2 else 0) ∂S08.loopCounting X.1.2

theorem measurable_weight (b p c κ : ℝ) : Measurable fun q : ℝ × ℝ => weight b p c κ q.1 q.2 := by
  unfold weight; fun_prop

theorem measurable_split {W : ℝ → ℝ → ℝ≥0∞} (hW : Measurable fun q : ℝ × ℝ => W q.1 q.2) {ℓ : State × ST3.Loop → ℝ}
    (hℓ : Measurable ℓ) : Measurable fun q : P1758.Place × ST3.Loop => if P705.Splits q.2 then W (ℓ (q.1.1.1,q.2)) q.1.2 else 0 := by
  have h : Measurable fun q : P1758.Place × ST3.Loop => W (ℓ (q.1.1.1,q.2)) q.1.2 :=
    hW.comp ((hℓ.comp (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  exact Measurable.ite (measurable_snd P705.splits_measurable) h measurable_const

theorem measurable_loopSum {W : ℝ → ℝ → ℝ≥0∞} (hW : Measurable fun q : ℝ × ℝ => W q.1 q.2) {ℓ : State × ST3.Loop → ℝ}
    (hℓ : Measurable ℓ) : Measurable (loopSum W ℓ) :=
  (measurable_split hW hℓ).lintegral_kernel_prod_right' (κ := P1758.loopsOf)

/-- The real field with its height. -/
def realField (s : State) (t : ℝ) : PlaneField := shift (localField 2 s.1) t

theorem measurable_realField : Measurable fun q : State × ℝ => realField q.1 q.2 :=
  Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst)).prodMk
    measurable_snd)

/-- A fair colour: the painted field is J or J plus half a period, with equal chances. -/
theorem fair_paint (a : Target) (L : ST3.Loop) (t : ℝ) (φ : P567.FieldPair → ℝ≥0∞) (w : WallSample) :
    ∫⁻ β, φ (P705.targetFields ((a,(L,β),t),P705.paintTarget (a,(L,β),t) w)) ∂S08.fairSide =
      1/2 * (φ (realField a.1 t,w.1) + φ (realField a.1 t,half w.1)) := by
  rw [P170.fairSide_lintegral]
  have e (β : Bool) : φ (P705.targetFields ((a,(L,β),t),P705.paintTarget (a,(L,β),t) w)) =
      if (wallBlue L (pt 0) w ↔ β = true) then φ (realField a.1 t,w.1) else φ (realField a.1 t,half w.1) := by
    have e1 : φ (P705.targetFields ((a,(L,β),t),P705.paintTarget (a,(L,β),t) w)) =
      φ (realField a.1 t,(if wallBlue L (pt 0) w ↔ β = true then w else flipSample w).1) := rfl
    rw [e1]; split_ifs <;> rfl
  rw [e, e, one_div, mul_add]
  by_cases h : wallBlue L (pt 0) w
  · simp only [h, true_iff, reduceIte, Bool.false_eq_true]; exact add_comm _ _
  · simp only [h, false_iff, reduceIte, Bool.false_eq_true, not_true_eq_false]

/-- The companion kernel gives critical sphere times preliminary coupling. -/
theorem companion_law (hK : FieldCompanionExtension) (hu : Measurable fun w : WallSample => unmarked w.2)
    [IsProbabilityMeasure (preliminaryLaw false)] {F : Target × WallSample → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, ∫⁻ w, F (a,w) ∂fieldCompanionKernel a ∂P701.sphereLoops =
      ∫⁻ s, ∫⁻ w, F ((s,unmarked w.2),w) ∂preliminaryLaw false ∂(Pcrit : Measure State) := by
  have := hK.1
  have h := hK.2
  have hm : Measurable fun z : State × WallSample => ((z.1,unmarked z.2.2),z.2) :=
    (measurable_fst.prodMk (hu.comp measurable_snd)).prodMk measurable_snd
  have hF2 : Measurable fun z : State × WallSample => F ((z.1,unmarked z.2.2),z.2) := hF.comp hm
  rw [← Measure.lintegral_compProd hF]
  refine (congrArg (fun m => ∫⁻ q, F q ∂m) h).trans ?_
  rw [lintegral_map hF hm]
  exact lintegral_prod _ hF2.aemeasurable

/-- `palmMeasure` as an integral over places, loops and colours. -/
theorem palm_lintegral {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ) (b p c κ : ℝ) {G : MarkedTarget → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v, G v ∂P1871.palmMeasure ℓ b p c κ = ∫⁻ X : P1758.Place, ∫⁻ L, (if P705.Splits L then weight b p c κ (ℓ (X.1.1,L)) X.2 else 0) *
      ∫⁻ β, G (X.1,(L,β),X.2) ∂S08.fairSide ∂S08.loopCounting X.1.2 ∂P701.sphereLoops.prod volume := by
  have hS : MeasurableSet {q : P1758.Place × ST3.Loop | P705.Splits q.2} := measurable_snd P705.splits_measurable
  have ha : Measurable P1871.arrange := by unfold P1871.arrange; fun_prop
  have hGa : Measurable fun q => G (P1871.arrange q) := hG.comp ha
  have hC : Measurable fun q : P1758.Place × ST3.Loop => ∫⁻ β, G (P1871.arrange (q,β)) ∂S08.fairSide := hGa.lintegral_prod_right'
  have hd : Measurable (P1871.dens ℓ b p c κ) :=
    (measurable_weight b p c κ).comp ((hℓ.comp (measurable_fst.fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  rw [P1871.palmMeasure, lintegral_map hG ha, lintegral_prod _ hGa.aemeasurable, ← lintegral_indicator hS,
    lintegral_withDensity_eq_lintegral_mul _ hd (hC.indicator hS), Measure.lintegral_compProd (hd.mul (hC.indicator hS))]
  refine lintegral_congr fun X => lintegral_congr fun L => ?_
  rw [Pi.mul_apply]
  by_cases h : P705.Splits L
  · rw [indicator_of_mem (show (X,L) ∈ {q : P1758.Place × ST3.Loop | P705.Splits q.2} from h), ite_eq_left h]; rfl
  · rw [indicator_of_notMem (show (X,L) ∉ {q : P1758.Place × ST3.Loop | P705.Splits q.2} from h), ite_eq_right h, mul_zero, zero_mul]

/-- For one height: first the sphere with its loops, then the walls. -/
theorem one_height (H : P1761.WallInputs) {S : Target → ℝ≥0∞} (hS : Measurable S) {ψ : State × AuxiliaryField → ℝ≥0∞}
    (hψ : Measurable ψ) :
    ∫⁻ a, S a * ∫⁻ w, 1/2 * (ψ (a.1,w.1) + ψ (a.1,half w.1)) ∂fieldCompanionKernel a ∂P701.sphereLoops =
      ∫⁻ s, ∫⁻ J, S (s,loopsOf J) * ψ (s,J) ∂auxiliaryLaw ∂(Pcrit : Measure State) := by
  have hK := P513.FieldCompanionExtension_of H.cle H.six.1
  have hb := (H.six.1 false).1
  have := hb.1
  have hw : Measurable (walls false) := (H.six.2.1 false).1.1
  have hl : Measurable loopsOf := P203.measurable_unmarked.comp hw
  have h1 : Measurable fun q : Target × WallSample => 1/2 * (ψ (q.1.1,q.2.1) + ψ (q.1.1,half q.2.1)) :=
    ((hψ.comp (measurable_fst.fst.prodMk measurable_snd.fst)).add
      (hψ.comp (measurable_fst.fst.prodMk (measurable_half.comp measurable_snd.fst)))).const_mul _
  have h2 : Measurable fun q : Target × WallSample => S q.1 * (1/2 * (ψ (q.1.1,q.2.1) + ψ (q.1.1,half q.2.1))) :=
    (hS.comp measurable_fst).mul h1
  have e1 (a : Target) : S a * ∫⁻ w, 1/2 * (ψ (a.1,w.1) + ψ (a.1,half w.1)) ∂fieldCompanionKernel a =
      ∫⁻ w, S a * (1/2 * (ψ (a.1,w.1) + ψ (a.1,half w.1))) ∂fieldCompanionKernel a :=
    (lintegral_const_mul _ (h1.comp (measurable_const.prodMk measurable_id))).symm
  refine (lintegral_congr e1).trans ((companion_law hK hb.2.2.2.1 h2).trans (lintegral_congr fun s => ?_))
  have hD : Measurable fun J => S (s,loopsOf J) * ψ (s,J) :=
    (hS.comp (measurable_const.prodMk hl)).mul (hψ.comp (measurable_const.prodMk measurable_id))
  have hD1 : Measurable fun w : WallSample => S (s,loopsOf w.1) * ψ (s,w.1) := hD.comp measurable_fst
  have hD2 : Measurable fun w : WallSample => S (s,loopsOf (half w.1)) * ψ (s,half w.1) := hD.comp (measurable_half.comp measurable_fst)
  have hD3 : Measurable fun J => S (s,loopsOf (half J)) * ψ (s,half J) := hD.comp measurable_half
  have i1 : ∫⁻ w, S (s,loopsOf w.1) * ψ (s,w.1) ∂preliminaryLaw false = ∫⁻ J, S (s,loopsOf J) * ψ (s,J) ∂auxiliaryLaw := by
    rw [← hb.2.1, lintegral_map hD measurable_fst]
  have i2 : ∫⁻ w, S (s,loopsOf (half w.1)) * ψ (s,half w.1) ∂preliminaryLaw false = ∫⁻ J, S (s,loopsOf J) * ψ (s,J) ∂auxiliaryLaw := by
    conv_rhs => rw [← P705.auxiliary_raise, lintegral_map hD measurable_half]
    rw [← hb.2.1, lintegral_map hD3 measurable_fst]
  calc _ = ∫⁻ w, 1/2 * (S (s,loopsOf w.1) * ψ (s,w.1) + S (s,loopsOf (half w.1)) * ψ (s,half w.1)) ∂preliminaryLaw false := by
        refine lintegral_congr_ae ((twin_ae H).mono fun w h => ?_)
        dsimp only
        rw [h.loops, h.flip]; ring
    _ = 1/2 * (2 * ∫⁻ J, S (s,loopsOf J) * ψ (s,J) ∂auxiliaryLaw) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hD1, i1, i2, two_mul]
    _ = _ := by rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end CriticalFK.P1872
