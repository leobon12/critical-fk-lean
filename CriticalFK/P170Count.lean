import CriticalFK.P170Loops
import CriticalFK.S08StatementsPalm
import CriticalFK.P48SamplingBase

/-! P170: Campbell integrals over the marked loops of a sphere as iterated integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P170
open S08 ST3

instance fairSide_prob : IsProbabilityMeasure fairSide :=
  ⟨by simpa [fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

theorem fairSide_lintegral (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂fairSide = 2⁻¹ * f false + 2⁻¹ * f true := by
  simp [fairSide, lintegral_add_measure, lintegral_smul_measure]

/-- The kernel of marked loops of a sphere with its collection. -/
def decoratedKernel : Kernel (ST2.State × LoopCollection) DecoratedPalmPoint :=
  ((Kernel.deterministic (id : ST2.State × LoopCollection → _) measurable_id) ×ₖ
    ((countingKernel.comap Prod.snd measurable_snd) ×ₖ Kernel.const _ fairSide)).map
      (fun x => (x.1.1, x.1.2, x.2.1, x.2.2))

theorem measurable_reorder : Measurable
    (fun x : (ST2.State × LoopCollection) × (Loop × Bool) => (x.1.1, x.1.2, x.2.1, x.2.2)) :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)

instance counting_sfinite (Γ : LoopCollection) : SFinite (loopCounting Γ) := by
  change SFinite (countingKernel Γ)
  infer_instance

theorem decoratedKernel_apply (x : ST2.State × LoopCollection) :
    decoratedKernel x = ((loopCounting x.2).prod fairSide).map (fun y => (x.1, x.2, y.1, y.2)) := by
  rw [decoratedKernel, Kernel.map_apply _ measurable_reorder, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map measurable_reorder measurable_prodMk_left]
  rfl

theorem decorated_measurable : Measurable (fun x : ST2.State × LoopCollection =>
    ((loopCounting x.2).prod fairSide).map
      (fun y => ((x.1, x.2, y.1, y.2) : DecoratedPalmPoint))) := by
  have h := decoratedKernel.measurable
  convert h using 1
  funext x
  exact (decoratedKernel_apply x).symm

theorem measurable_forget : Measurable forgetPalm :=
  measurable_fst.prodMk measurable_snd.snd

theorem loopPalm_eq (P : Measure ST2.State) (ν : Measure LoopCollection) :
    loopPalm P ν = (decoratedLoopPalm P ν).map forgetPalm := by
  unfold loopPalm decoratedLoopPalm
  refine Measure.ext fun A hA => ?_
  have e : (fun x : ST2.State × LoopCollection => ((loopCounting x.2).prod fairSide).map
      (fun y => ((x.1, y.1, y.2) : PalmPoint))) = fun x =>
      (((loopCounting x.2).prod fairSide).map
        (fun y => ((x.1, x.2, y.1, y.2) : DecoratedPalmPoint))).map forgetPalm := by
    funext x
    rw [Measure.map_map measurable_forget (by fun_prop)]
    rfl
  have hm : Measurable (fun x : ST2.State × LoopCollection =>
      (((loopCounting x.2).prod fairSide).map
        (fun y => ((x.1, x.2, y.1, y.2) : DecoratedPalmPoint))).map forgetPalm) :=
    (Measure.measurable_map _ measurable_forget).comp decorated_measurable
  rw [e, Measure.map_apply measurable_forget hA, Measure.bind_apply hA hm.aemeasurable,
    Measure.bind_apply (measurable_forget hA) decorated_measurable.aemeasurable]
  exact lintegral_congr fun x => Measure.map_apply measurable_forget hA

theorem decorated_lintegral (P : Measure ST2.State) (ν : Measure LoopCollection) [SFinite ν]
    [SFinite P] {f : DecoratedPalmPoint → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂decoratedLoopPalm P ν = ∫⁻ s, ∫⁻ Γ, ∫⁻ η, ∫⁻ b, f (s, Γ, η, b) ∂fairSide
      ∂loopCounting Γ ∂ν ∂P := by
  unfold decoratedLoopPalm
  rw [Measure.lintegral_bind decorated_measurable.aemeasurable hf.aemeasurable, lintegral_prod]
  · refine lintegral_congr fun s => lintegral_congr fun Γ => ?_
    have hm : Measurable (fun y : Loop × Bool => ((s, Γ, y.1, y.2) : DecoratedPalmPoint)) := by
      fun_prop
    rw [lintegral_map hf hm]
    exact lintegral_prod _ (hf.comp hm).aemeasurable
  · exact ((Measure.measurable_lintegral hf).comp decorated_measurable).aemeasurable

theorem measurable_sideArea : Measurable sideArea := by
  let κ : Kernel PalmPoint ST3.Sphere :=
    ⟨fun x => (x.1.2 : Measure ST3.Sphere),
      P48.measurable_probability_coe.comp
        ((show Measurable (fun s : ST2.State => s.2) from continuous_snd.measurable).comp measurable_fst)⟩
  have : IsMarkovKernel κ := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (x.1.2 : Measure ST3.Sphere))⟩
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ)
    (t := {x : PalmPoint × ST3.Sphere | x.2 ∈ sideDomain x.1.2.1 x.1.2.2})
    (measurableSet_side.preimage (by fun_prop :
      Measurable fun x : PalmPoint × ST3.Sphere => ((x.1.2.1, x.1.2.2), x.2)))
  exact h.ennreal_toReal

end CriticalFK.P170
