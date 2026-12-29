import CriticalFK.S49Statements3
import CriticalFK.P170Span
import CriticalFK.P170Maps
import CriticalFK.P170Chain
import CriticalFK.P612CountKernel
import CriticalFK.P602Base

/-! P619: the law of (field, log-radius, shape of the loop) under a cut of the sphere is a product. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

/-- Field, log-radius and shape of a cut. -/
def readCut (x : (CField × LoopCollection) × Loop) : CField × ℝ × ChainShape :=
  (x.1.1, logRadius x.2, normalizedMap x.2, P170.spanZero x.2, nextDrop x.1.2 x.2)

theorem measurable_readCut : Measurable readCut :=
  measurable_fst.fst.prodMk ((P170.measurable_logRadius.comp measurable_snd).prodMk
    ((P170.measurable_normalizedMap.comp measurable_snd).prodMk
      ((P170.measurable_spanZero.comp measurable_snd).prodMk
        (P170.measurable_nextDrop.comp (measurable_fst.snd.prodMk measurable_snd)))))

/-- The law of field, log-radius and shape: a product. -/
def cutLaw : Measure (CField × ℝ × ChainShape) :=
  twoEnded.prod (ENNReal.ofReal (1 / Real.pi ^ 2) • (volume : Measure ℝ).prod (chainShapeLaw whole))

theorem chain_lintegral (Γ : LoopCollection) {f : ℝ × ChainShape → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ L, f (logRadius L, normalizedMap L, P170.spanZero L, nextDrop Γ L) ∂counting S49.around Γ = ∫⁻ x, f x ∂P170.chainKernel Γ := by
  have hG : Measurable fun L : Loop => f (logRadius L, normalizedMap L, P170.spanZero L, nextDrop Γ L) :=
    hf.comp (P170.measurable_logRadius.prodMk (P170.measurable_normalizedMap.prodMk
      (P170.measurable_spanZero.prodMk (P170.measurable_nextDrop.comp measurable_prodMk_left))))
  have hS : {L : Loop | (Γ, L) ∈ S49.around} = {L | surroundsZero L} := rfl
  rw [S49.counting, hS, ← lintegral_indicator P170.measurableSet_surrounds,
    P170.count_sum (hG.indicator P170.measurableSet_surrounds), P170.chainKernel, lintegral_sum_measure]
  refine tsum_congr fun i => ?_
  simp only
  by_cases h : surroundsZero (occurrenceLoop i)
  · rw [indicator_of_mem (show occurrenceLoop i ∈ {L | surroundsZero L} from h), ite_eq_left h]
    have hs : P170.spanZero (occurrenceLoop i) = loopSpan (occurrenceLoop i) := ite_eq_left h
    rw [hs]
    exact (lintegral_dirac' (logRadius (occurrenceLoop i), normalizedMap (occurrenceLoop i),
      loopSpan (occurrenceLoop i), nextDrop Γ (occurrenceLoop i)) hf).symm
  · rw [indicator_of_notMem (show occurrenceLoop i ∉ {L | surroundsZero L} from h), ite_eq_right h, lintegral_zero_measure]

/-- **The link**: the cuts of the sphere, seen through field, log-radius and shape. -/
theorem link {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hC : E4_chain) :
    J.map (fun r => readCut r.1) = cutLaw := by
  have := hC.1
  have m1 : Measurable fun r : Rec deletedPlane => r.1 := measurable_fst
  have hc : Measurable fun x : CField × LoopCollection => (counting S49.around x.2).map (Prod.mk x) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    let κ : Kernel (CField × LoopCollection) Loop := (P612.countKernel hJ.count).comap Prod.snd measurable_snd
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ) hA
    convert h1 using 1
    funext x
    exact Measure.map_apply measurable_prodMk_left hA
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [show (fun r : Rec deletedPlane => readCut r.1) = readCut ∘ fun r => r.1 from rfl, lintegral_map hf (measurable_readCut.comp m1)]
  have h1 := lintegral_map (μ := J) (hf.comp measurable_readCut) m1
  refine h1.symm.trans ?_
  have hb : J.map (fun r : Rec deletedPlane => r.1) = _ := hJ.base
  rw [hb, Measure.lintegral_bind hc.aemeasurable (hf.comp measurable_readCut).aemeasurable, cutLaw]
  have hB : ENNReal.ofReal (1 / Real.pi ^ 2) • (volume : Measure ℝ).prod (chainShapeLaw whole) = S49.whole.bind P170.chainKernel := by
    rw [← hC.2.2.1]; rfl
  have m2 : Measurable fun x : CField × LoopCollection => ∫⁻ y, f (x.1, y) ∂P170.chainKernel x.2 := by
    let κ : Kernel (CField × LoopCollection) Loop := (P612.countKernel hJ.count).comap Prod.snd measurable_snd
    have h1 : Measurable fun x : CField × LoopCollection => ∫⁻ L, f (readCut (x, L)) ∂κ x :=
      Measurable.lintegral_kernel_prod_right' (κ := κ) (f := fun p => f (readCut p)) (hf.comp measurable_readCut)
    convert h1 using 2 with x
    exact (chain_lintegral x.2 (hf.comp measurable_prodMk_left)).symm
  have hsf : SFinite (S49.whole.bind P170.chainKernel) := by rw [← hB]; infer_instance
  rw [hB, lintegral_prod _ hf.aemeasurable]
  have e1 : ∀ x : CField × LoopCollection, ∫⁻ y, (f ∘ readCut) y ∂(counting S49.around x.2).map (Prod.mk x) =
      ∫⁻ y, f (x.1, y) ∂P170.chainKernel x.2 := fun x => by
    rw [lintegral_map (hf.comp measurable_readCut) measurable_prodMk_left]
    exact chain_lintegral x.2 (f := fun y => f (x.1, y)) (hf.comp measurable_prodMk_left)
  simp only [e1]
  rw [lintegral_prod _ m2.aemeasurable]
  exact lintegral_congr fun h => (Measure.lintegral_bind P170.measurable_chainKernel.aemeasurable
    (hf.comp measurable_prodMk_left).aemeasurable).symm

theorem link_lintegral {J : Measure (Rec deletedPlane)} (hJ : SphereCut J) (hC : E4_chain) {f : CField × ℝ × ChainShape → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ r, f (readCut r.1) ∂J = ENNReal.ofReal (1 / Real.pi ^ 2) *
      ∫⁻ t : ℝ, ∫⁻ x, f (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod (palmShapeInput whole) := by
  have := hC.1
  have m0 : Measurable fun r : Rec deletedPlane => readCut r.1 := measurable_readCut.comp measurable_fst
  rw [← lintegral_map (μ := J) hf m0, link hJ hC, cutLaw, lintegral_prod_symm _ hf.aemeasurable,
    lintegral_smul_measure, smul_eq_mul]
  congr 1
  have m1 : Measurable fun y : ℝ × ChainShape => ∫⁻ h, f (h, y) ∂twoEnded := hf.lintegral_prod_left'
  rw [lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun t => ?_
  have m2 : Measurable fun x : ℝ × S01.ShapeSample × ChainShape => f (twoEndedAt (x.1, x.2.1), t, x.2.2) :=
    hf.comp ((P602.measurable_twoEndedAt.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (measurable_const.prodMk measurable_snd.snd))
  have m3 : ∀ a, Measurable fun h => f (h, t, a) := fun a => hf.comp measurable_prodMk_right
  have m4 : Measurable fun z : (ℝ × S01.ShapeSample) × ChainShape => f (twoEndedAt z.1, t, z.2) :=
    hf.comp ((P602.measurable_twoEndedAt.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  have h5 := (measurePreserving_prodAssoc ((2 : ℝ≥0∞) • (volume : Measure ℝ)) S01.shapeLaw (chainShapeLaw whole)).lintegral_comp m2
  refine Eq.trans ?_ h5
  refine Eq.trans ?_ (lintegral_prod_symm (fun z : (ℝ × S01.ShapeSample) × ChainShape => f (twoEndedAt z.1, t, z.2)) m4.aemeasurable).symm
  refine lintegral_congr fun a => ?_
  rw [twoEnded, lintegral_map (m3 a) P602.measurable_twoEndedAt]
  rfl

end CriticalFK.P619
