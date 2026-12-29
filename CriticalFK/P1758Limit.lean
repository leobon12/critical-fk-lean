import CriticalFK.P1758Gaps
import CriticalFK.P705Coupling
import CriticalFK.P1761Loops

/-! P1758: given state, loops and height, the added field is independent of the central loop, because the colour of the first
mark is a fair coin; so the chances of the central loop are the same given the added field too. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- With a fair coin half a period is added. -/
def tossed (p : Bool × S10.WallSample) : S10.WallSample := if p.1 = true then p.2 else flipSample p.2

theorem tossed_measurable : Measurable tossed :=
  Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
    (P589.Colours.flipSample_measurable.comp measurable_snd)

/-- The added field for a fair colour: it depends on state and loops alone. -/
def addedKernel : Kernel Place S10.WallSample :=
  ((Kernel.const Place S08.fairSide) ×ₖ (fieldCompanionKernel.comap Prod.fst measurable_fst)).map tossed

instance [IsMarkovKernel fieldCompanionKernel] : IsMarkovKernel addedKernel := Kernel.IsMarkovKernel.map _ tossed_measurable

theorem added_lintegral [IsMarkovKernel fieldCompanionKernel] (X : Place) {ψ : S10.WallSample → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ w, ψ w ∂addedKernel X = 2⁻¹ * ∫⁻ w, ψ (flipSample w) ∂fieldCompanionKernel X.1 +
      2⁻¹ * ∫⁻ w, ψ w ∂fieldCompanionKernel X.1 := by
  rw [addedKernel, Kernel.map_apply _ tossed_measurable, lintegral_map hψ tossed_measurable, Kernel.prod_apply,
    Kernel.const_apply, Kernel.comap_apply, lintegral_prod (fun z => ψ (tossed z)) (hψ.comp tossed_measurable).aemeasurable, P170.fairSide_lintegral]
  simp [tossed]

theorem centred_measurable (hx : IsSurface .free x) : Measurable (centred x) := by
  have h1 : Measurable x.sphere := hx.1.2.1
  have h2 : Measurable x.height := hx.1.2.2.1
  exact ((((P589.gaugeTarget_measurable .marks).comp measurable_fst).comp h1).prodMk h2).prodMk
    ((P704.gaugeLoop_measurable .marks).comp h1)

/-- **State, loops, height and central loop, and then the added field.** -/
theorem centred_law (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairColour) (hP : P1816.MixedPair (inputLaw x)) (hx : IsSurface .free x) :
    haveI := (P513.FieldCompanionExtension_of hC h6).1
    (surfaceLaw .marks x).map (fun s => (centred x s.1,s.2)) =
      (x.primary.law.map (centred x)) ⊗ₘ (addedKernel.comap Prod.fst measurable_fst) := by
  have hK := (P513.FieldCompanionExtension_of hC h6).1
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core .free x hx).1
  have hq := centred_measurable hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) hq.aemeasurable).2 inferInstance
  have hv : Measurable fun ω => markedTarget (x.sphere ω) (x.height ω) :=
    P705.markedTarget_measurable.comp (hx.1.2.1.prodMk hx.1.2.2.1)
  have hbit : MeasurableSet {ω | markBlue (x.sphere ω)} := hx.1.2.1 P589.Colours.markBlue_measurable
  -- half of the law on each colour
  have hT : (x.primary.law.restrict {ω | markBlue (x.sphere ω)}).map (centred x) = (2⁻¹ : ℝ≥0∞) • x.primary.law.map (centred x) := by
    refine Measure.ext fun B hBm => ?_
    rw [Measure.map_apply hq hBm, Measure.restrict_apply (hq hBm), Measure.smul_apply, Measure.map_apply hq hBm]
    exact hB Ω x hx hP B hBm
  have hF : (x.primary.law.restrict {ω | markBlue (x.sphere ω)}ᶜ).map (centred x) = (2⁻¹ : ℝ≥0∞) • x.primary.law.map (centred x) := by
    refine Measure.ext fun B hBm => ?_
    have h1 := congrArg (fun μ : Measure (Place × Loop) => μ B) hT
    simp only [Measure.map_apply hq hBm, Measure.restrict_apply (hq hBm), Measure.smul_apply, smul_eq_mul] at h1 ⊢
    have h2 := measure_inter_add_sdiff (μ := x.primary.law) (centred x ⁻¹' B) hbit
    rw [h1] at h2
    have h3 : (2⁻¹ : ℝ≥0∞) * x.primary.law (centred x ⁻¹' B) + 2⁻¹ * x.primary.law (centred x ⁻¹' B) = x.primary.law (centred x ⁻¹' B) := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact (ENNReal.add_right_inj (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))).1 (h2.trans h3.symm)
  have hm : Measurable fun s : Ω × S10.WallSample => (centred x s.1,s.2) := (hq.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun A hA => ?_
  let φ : (Place × Loop) → S10.WallSample → ℝ≥0∞ := fun q w => A.indicator 1 (q,w)
  have hφ : Measurable (Function.uncurry φ) := measurable_one.indicator hA
  have hs : ∀ q, Measurable (φ q) := fun q => hφ.comp measurable_prodMk_left
  let F : Bool → Place × Loop → ℝ≥0∞ := fun b q => ∫⁻ w, φ q (P705.paintTarget (q.1.1,(q.2,b),q.1.2) w) ∂fieldCompanionKernel q.1.1
  have hFm : ∀ b, Measurable (F b) := fun b => by
    have h1 : Measurable fun p : (Place × Loop) × S10.WallSample => ((p.1.1.1,(p.1.2,b),p.1.1.2) : MarkedTarget) := by fun_prop
    exact Measurable.lintegral_kernel_prod_right' (κ := fieldCompanionKernel.comap (fun q : Place × Loop => q.1.1) (by fun_prop))
      (f := fun p : (Place × Loop) × S10.WallSample => φ p.1 (P705.paintTarget (p.1.1.1,(p.1.2,b),p.1.1.2) p.2))
      (hφ.comp (measurable_fst.prodMk (P705.paintTarget_measurable.comp (h1.prodMk measurable_snd))))
  have hsum : ∀ q, 2⁻¹ * F true q + 2⁻¹ * F false q = ∫⁻ w, φ q w ∂addedKernel q.1 := fun q => by
    have e : F true q + F false q = ∫⁻ w, φ q (flipSample w) ∂fieldCompanionKernel q.1.1 + ∫⁻ w, φ q w ∂fieldCompanionKernel q.1.1 := by
      have mp : ∀ b, Measurable fun w => φ q (P705.paintTarget (q.1.1,(q.2,b),q.1.2) w) := fun b =>
        (hs q).comp (P705.paintTarget_measurable.comp measurable_prodMk_left)
      rw [← lintegral_add_left (mp true), ← lintegral_add_left (f := fun w => φ q (flipSample w)) ((hs q).comp P589.Colours.flipSample_measurable)]
      refine lintegral_congr fun w => ?_
      by_cases h : wallBlue q.2 (pt 0) w <;> simp [P705.paintTarget, h, add_comm]
    rw [added_lintegral q.1 (hs q), ← mul_add, ← mul_add, e]
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA), P705.surface_target_law hx, Measure.lintegral_compProd
    (measurable_one.indicator (hm hA)), Measure.compProd_apply hA]
  have e1 : ∀ ω, ∫⁻ w, ((fun s : Ω × S10.WallSample => (centred x s.1,s.2)) ⁻¹' A).indicator 1 (ω,w)
      ∂(P705.targetKernel.comap _ hv) ω = F (decide (markBlue (x.sphere ω))) (centred x ω) := fun ω => by
    rw [Kernel.comap_apply, P705.targetKernel_apply]
    exact lintegral_map (hs (centred x ω)) (P705.paintTarget_measurable.comp measurable_prodMk_left)
  simp_rw [e1]
  rw [← lintegral_add_compl _ hbit]
  have e2 : ∫⁻ ω in {ω | markBlue (x.sphere ω)}, F (decide (markBlue (x.sphere ω))) (centred x ω) ∂x.primary.law =
      ∫⁻ q, 2⁻¹ * F true q ∂x.primary.law.map (centred x) := by
    rw [lintegral_const_mul _ (hFm true), ← smul_eq_mul, ← lintegral_smul_measure, ← hT, lintegral_map (hFm true) hq]
    exact setLIntegral_congr_fun hbit fun ω hω => by
      have h : markBlue (x.sphere ω) := hω
      simp [h]
  have e3 : ∫⁻ ω in {ω | markBlue (x.sphere ω)}ᶜ, F (decide (markBlue (x.sphere ω))) (centred x ω) ∂x.primary.law =
      ∫⁻ q, 2⁻¹ * F false q ∂x.primary.law.map (centred x) := by
    rw [lintegral_const_mul _ (hFm false), ← smul_eq_mul, ← lintegral_smul_measure, ← hF, lintegral_map (hFm false) hq]
    exact setLIntegral_congr_fun hbit.compl fun ω hω => by
      have h : ¬ markBlue (x.sphere ω) := hω
      simp [h]
  rw [e2, e3, ← lintegral_add_left ((hFm true).const_mul _)]
  refine lintegral_congr fun q => ?_
  rw [hsum q, Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left hA)]
  rfl

end CriticalFK.P1758
