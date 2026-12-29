import CriticalFK.P1966Loops
import CriticalFK.P513Sphere
import CriticalFK.P206Coding
import CriticalFK.P203WallMeasurable

/-! P1966: **the kernel Q is covariant under the frame of three marks**: J' drawn from the loops in the new frame has the law Q(moved loop, moved flag), given
state, marks and the OLD counted loop and flag (`moved_kernel`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1966
open ST3 S08 S48 P495 P1699 P1816 P1942
open S10 (AuxiliaryField)

theorem field_standard : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

theorem seen_markov (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : IsMarkovKernel P1853.seenKernel := by
  have : IsMarkovKernel I01.fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  exact Kernel.IsMarkovKernel.map _ measurable_fst

theorem loopsOf_measurable (h6 : S10.P6_1) : Measurable loopsOf := P203.measurable_unmarked.comp (h6.2.1 false).1.1

/-- J' for state, loops, counted loop, flag. -/
abbrev seenAt : Kernel DecoratedPalmPoint AuxiliaryField := P1853.seenKernel.comap tgt tgt_measurable

variable {Q : Kernel (Loop × Bool) AuxiliaryField}

/-- Given the state, `(L,flag,J')` has the law `sideLaw x Q`. -/
def drawAt [IsMarkovKernel P1853.seenKernel] (s : State) : Measure (Side × AuxiliaryField) :=
  (loopsLaw ⊗ₘ seenAt.comap (fun x => ((s,x) : DecoratedPalmPoint)) measurable_prodMk_left).map fun y => (y.1.2,y.2)

theorem drawAt_lintegral [IsMarkovKernel P1853.seenKernel] (s : State) {f : Side × AuxiliaryField → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂drawAt s = ∫⁻ x, ∫⁻ j, f (x.2,j) ∂seenAt (s,x) ∂loopsLaw := by
  have m : Measurable fun y : (LoopCollection × Side) × AuxiliaryField => (y.1.2,y.2) := by fun_prop
  rw [drawAt, lintegral_map hf m, Measure.lintegral_compProd (f := fun y : (LoopCollection × Side) × AuxiliaryField => f (y.1.2,y.2)) (hf.comp m)]
  rfl

theorem inner_measurable [IsMarkovKernel P1853.seenKernel] {f : (State × Side) × AuxiliaryField → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun d : DecoratedPalmPoint => ∫⁻ j, f (core d,j) ∂seenAt d :=
  Measurable.lintegral_kernel_prod_right' (κ := seenAt) (f := fun q : DecoratedPalmPoint × AuxiliaryField => f (core q.1,q.2))
    (hf.comp ((core_measurable.comp measurable_fst).prodMk measurable_snd))

theorem drawAt_measurable [IsMarkovKernel P1853.seenKernel] : Measurable (drawAt : State → Measure (Side × AuxiliaryField)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have mi : Measurable (B.indicator (1 : Side × AuxiliaryField → ℝ≥0∞)) := measurable_one.indicator hB
  have e : (fun s => drawAt s B) = fun s => ∫⁻ x, ∫⁻ j, B.indicator 1 (x.2,j) ∂seenAt (s,x) ∂loopsLaw := funext fun s => by
    rw [← drawAt_lintegral s mi, lintegral_indicator_one hB]
  rw [e]
  exact Measurable.lintegral_prod_right' (f := fun d : State × (LoopCollection × Side) => ∫⁻ j, B.indicator (1 : Side × AuxiliaryField → ℝ≥0∞) (d.2.2,j) ∂seenAt d)
    (inner_measurable (f := fun q => B.indicator 1 (q.1.2,q.2)) (mi.comp (by fun_prop)))

/-- **For almost every state the law of `(L,flag,J')` is `sideLaw x Q`.** -/
theorem draw_eq [IsMarkovKernel P1853.seenKernel] (hs : SigmaFinite sideLaw) (hQ : IsHalves Q) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure State), drawAt s = sideLaw ⊗ₘ Q := by
  have := hQ.markov
  have := side_standard
  have := field_standard
  have hσ : SigmaFinite (sideLaw ⊗ₘ Q) := SigmaFinite.of_map _ measurable_fst.aemeasurable (by change SigmaFinite (sideLaw ⊗ₘ Q).fst; rw [Measure.fst_compProd]; exact hs)
  refine ae_kernel drawAt_measurable measurable_const (spanningSets (sideLaw ⊗ₘ Q)) (measurableSet_spanningSets _) (iUnion_spanningSets _)
    (fun _ n => (measure_spanningSets_lt_top _ n).ne) fun A B hA hB => ?_
  have mi : Measurable (B.indicator (1 : Side × AuxiliaryField → ℝ≥0∞)) := measurable_one.indicator hB
  have mE : MeasurableSet {q : (State × Side) × AuxiliaryField | q.1.1 ∈ A ∧ (q.1.2,q.2) ∈ B} :=
    ((by fun_prop : Measurable fun q : (State × Side) × AuxiliaryField => q.1.1) hA).inter
      ((by fun_prop : Measurable fun q : (State × Side) × AuxiliaryField => (q.1.2,q.2)) hB)
  let f : (State × Side) × AuxiliaryField → ℝ≥0∞ := {q | q.1.1 ∈ A ∧ (q.1.2,q.2) ∈ B}.indicator 1
  have mf : Measurable f := measurable_one.indicator mE
  have fe : ∀ s l j, f ((s,l),j) = A.indicator 1 s * B.indicator 1 (l,j) := fun s l j => by
    by_cases h1 : s ∈ A <;> by_cases h2 : (l,j) ∈ B <;> simp [f, h1, h2]
  have sP : SFinite criticalDecoratedPalm := by rw [palm_eq]; infer_instance
  have mc : Measurable fun y : DecoratedPalmPoint × AuxiliaryField => (core y.1,y.2) := (core_measurable.comp measurable_fst).prodMk measurable_snd
  have e1 : ∫⁻ q, f q ∂signedPalm.map (fun y => (core y.1,y.2)) = ∫⁻ s in A, drawAt s B ∂(ST2.Pcrit : Measure State) := by
    rw [lintegral_map mf mc, signedPalm, Measure.lintegral_compProd (f := fun y : DecoratedPalmPoint × AuxiliaryField => f (core y.1,y.2)) (mf.comp mc), palm_eq, lintegral_prod _ (inner_measurable mf).aemeasurable,
      ← lintegral_indicator hA]
    refine lintegral_congr fun s => ?_
    by_cases h : s ∈ A
    · rw [indicator_of_mem h, ← lintegral_indicator_one hB (μ := drawAt s), drawAt_lintegral s mi]
      refine lintegral_congr fun x => lintegral_congr fun j => ?_
      change f ((s,x.2),j) = _
      rw [fe, indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun x => (lintegral_congr fun j => ?_).trans lintegral_zero).trans lintegral_zero
      change f ((s,x.2),j) = _
      rw [fe, indicator_of_notMem h, zero_mul]
  have e2 : ∫⁻ q, f q ∂((ST2.Pcrit : Measure State).prod sideLaw) ⊗ₘ Q.comap Prod.snd measurable_snd =
      ∫⁻ s in A, (sideLaw ⊗ₘ Q) B ∂(ST2.Pcrit : Measure State) := by
    have k : Measurable fun c : State × Side => ∫⁻ j, f (c,j) ∂Q.comap Prod.snd measurable_snd c := mf.lintegral_kernel_prod_right'
    rw [Measure.lintegral_compProd mf, lintegral_prod _ k.aemeasurable, ← lintegral_indicator hA]
    refine lintegral_congr fun s => ?_
    by_cases h : s ∈ A
    · rw [indicator_of_mem h, ← lintegral_indicator_one hB (μ := sideLaw ⊗ₘ Q), Measure.lintegral_compProd mi]
      refine lintegral_congr fun x => lintegral_congr fun j => ?_
      rw [fe, indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun x => (lintegral_congr fun j => ?_).trans lintegral_zero).trans lintegral_zero
      rw [fe, indicator_of_notMem h, zero_mul]
  rw [← e1, ← e2, ← palm_core]
  exact congrArg (fun μ => ∫⁻ q, f q ∂μ) hQ.given

/-- **Covariance** for almost every state and marks. -/
theorem moved_draw [IsMarkovKernel P1853.seenKernel] (hC : S02.CLE4SphereLaw) (hs : SigmaFinite sideLaw) (hQ : IsHalves Q)
    (hp : ∀ᵐ d ∂criticalDecoratedPalm, PalmGood d) : ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ᵐ m ∂P783.marksK s,
      ∀ h : Side × AuxiliaryField → ℝ≥0∞, Measurable h →
        ∫⁻ x, ∫⁻ j, h (x.2,j) ∂seenAt (P623.movedPalm (s,x) m) ∂loopsLaw = ∫⁻ x, ∫⁻ j, h (x.2,j) ∂Q (moveSide m x.2) ∂loopsLaw := by
  have := hQ.markov
  have h1 : ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ᵐ m ∂P783.marksK s, drawAt (ST2.resampledState s m) = sideLaw ⊗ₘ Q := by
    obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (draw_eq hs hQ))
    have mi : Measurable (N.indicator (1 : State → ℝ≥0∞)) := measurable_one.indicator mN
    have k := P783.stationary_lintegral P513.resampling mi
    rw [lintegral_indicator_one mN, hN0] at k
    have m2 : Measurable fun q : State × P1699.Marks => N.indicator (1 : State → ℝ≥0∞) (ST2.resampledState q.1 q.2) := mi.comp P46.measurable_resampledState
    filter_upwards [(lintegral_eq_zero_iff (P783.marks_measurable' m2)).1 k.symm] with s a
    filter_upwards [(lintegral_eq_zero_iff (m2.comp measurable_prodMk_left)).1 a] with m b
    by_contra hc
    have : ST2.resampledState s m ∈ N := hN hc
    simp [this] at b
  filter_upwards [h1, ae_fine hp] with s a1 a2
  filter_upwards [a1, a2] with m b1 ⟨b2, b3⟩ h mh
  let k : Side × AuxiliaryField → ℝ≥0∞ := fun q => h (back m q.1,q.2)
  have mk : Measurable k := mh.comp (((back_measurable m).comp measurable_fst).prodMk measurable_snd)
  have ma : Measurable (act m) := act_measurable.comp measurable_prodMk_left
  let s' := ST2.resampledState s m
  let K1 : LoopCollection × Side → ℝ≥0∞ := fun x => ∫⁻ j, k (x.2,j) ∂seenAt (s',x)
  have m1 : Measurable K1 := (inner_measurable (f := fun q => k (q.1.2,q.2)) (mk.comp (by fun_prop))).comp measurable_prodMk_left
  let K2 : LoopCollection × Side → ℝ≥0∞ := fun x => ∫⁻ j, k (x.2,j) ∂Q x.2
  have m2 : Measurable K2 := (mk.lintegral_kernel_prod_right' (κ := Q)).comp measurable_snd
  calc ∫⁻ x, ∫⁻ j, h (x.2,j) ∂seenAt (P623.movedPalm (s,x) m) ∂loopsLaw = ∫⁻ x, K1 (act m x) ∂loopsLaw := by
        refine lintegral_congr_ae (b3.mono fun x hx => lintegral_congr fun j => ?_)
        change _ = h (back m (moveSide m x.2),j)
        rw [back_move hx]
    _ = ∫⁻ x, K1 x ∂loopsLaw := by conv_rhs => rw [← act_law hC b2 b3, lintegral_map m1 ma]
    _ = ∫⁻ x, K2 x ∂loopsLaw := by
        refine (drawAt_lintegral s' mk).symm.trans ?_
        rw [b1, Measure.lintegral_compProd mk, sideLaw, lintegral_map (mk.lintegral_kernel_prod_right' (κ := Q)) measurable_snd]
    _ = ∫⁻ x, K2 (act m x) ∂loopsLaw := by conv_lhs => rw [← act_law hC b2 b3, lintegral_map m2 ma]
    _ = _ := by
        refine lintegral_congr_ae (b3.mono fun x hx => lintegral_congr fun j => ?_)
        change h (back m (moveSide m x.2),j) = _
        rw [back_move hx]

end CriticalFK.P1966
