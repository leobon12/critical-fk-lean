import CriticalFK.P1018Plan
import CriticalFK.P1063Field
import CriticalFK.P1063Walls
import CriticalFK.P206Product

/-! The marginals of the conditional product over the common punctured field. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1063
open S10 P801 P1018

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace ChartField := chartField_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩

/-- Both coordinates of the conditional product of two disintegrations. -/
theorem condProduct_marginals {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B] {μ : Measure A} [IsProbabilityMeasure μ]
    {ρ σ : Measure (A × B)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hρ : ρ.fst = μ) (hσ : σ.fst = μ) :
    (μ.compProd (ρ.condKernel.prod σ.condKernel)).map (fun x => (x.1, x.2.1)) = ρ ∧
    (μ.compProd (ρ.condKernel.prod σ.condKernel)).map (fun x => (x.1, x.2.2)) = σ := by
  constructor
  · have h := Measure.compProd_map (μ := μ) (κ := ρ.condKernel.prod σ.condKernel)
      (f := Prod.fst) measurable_fst
    rw [← Kernel.fst_eq, Kernel.fst_prod] at h
    refine h.symm.trans ?_
    rw [← hρ]
    exact ρ.disintegrate ρ.condKernel
  · have h := Measure.compProd_map (μ := μ) (κ := ρ.condKernel.prod σ.condKernel)
      (f := Prod.snd) measurable_snd
    rw [← Kernel.snd_eq, Kernel.snd_prod] at h
    refine h.symm.trans ?_
    rw [← hσ]
    exact σ.disintegrate σ.condKernel

theorem Gap1_of : P1018.Gap1 := by
  intro Q hQ g
  have hl : Measurable (fun x : WallSample => (chartPart x.1, x.2)) :=
    (measurable_chartPart.comp measurable_fst).prodMk measurable_snd
  have hr : Measurable (fun x : WallSample => (chartTransport g x.1, mapSystem g.homeo x.2)) :=
    ((measurable_chartTransport g).comp measurable_fst).prodMk
      ((measurable_mapSystem g.homeo).comp measurable_snd)
  have : IsProbabilityMeasure chartLaw :=
    inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.map _))
  have : IsProbabilityMeasure (leftLaw Q) :=
    inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))
  have : IsProbabilityMeasure (rightLaw Q g) :=
    inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))
  have hlf : (leftLaw Q).fst = chartLaw := by
    unfold leftLaw chartLaw Measure.fst
    rw [Measure.map_map measurable_fst hl, ← hQ.field,
      Measure.map_map measurable_chartPart measurable_fst]
    rfl
  have hrf : (rightLaw Q g).fst = chartLaw := by
    rw [← map_chartTransport g, ← hQ.field,
      Measure.map_map (measurable_chartTransport g) measurable_fst]
    unfold rightLaw Measure.fst
    rw [Measure.map_map measurable_fst hr]
    rfl
  obtain ⟨h1, h2⟩ := condProduct_marginals hlf hrf
  have h1' : (pairLaw Q g).map (fun x => (x.1, x.2.1)) = leftLaw Q := h1
  have h2' : (pairLaw Q g).map (fun x => (x.1, x.2.2)) = rightLaw Q g := h2
  have m1 : Measurable (fun x : PairSample => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have m2 : Measurable (fun x : PairSample => (x.1, x.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have mu : Measurable (fun x : ChartSample => unmarked x.2) :=
    P203.measurable_unmarked.comp measurable_snd
  refine ⟨inferInstanceAs (IsProbabilityMeasure (chartLaw.compProd _)), ?_, ?_, ?_⟩
  · have e := congrArg (Measure.map (fun x : ChartSample => unmarked x.2)) h1'
    rw [Measure.map_map mu m1] at e
    refine e.trans ?_
    unfold leftLaw
    rw [Measure.map_map mu hl]
    rfl
  · have e := congrArg (Measure.map (fun x : ChartSample => unmarked x.2)) h2'
    rw [Measure.map_map mu m2] at e
    refine e.trans ?_
    unfold rightLaw
    rw [Measure.map_map mu hr, Measure.map_map
      (ST3.mapCollection_continuous g.homeo).measurable P203.measurable_unmarked_sample]
    apply Measure.map_congr
    filter_upwards [hQ.valid] with x hx
    exact unmarked_mapSystem g.homeo hx
  · have v1 : ∀ᵐ x ∂leftLaw Q, ValidSystem false x.2 :=
      P202.ae_map_of hl (G := fun x : ChartSample => ValidSystem false x.2) hQ.valid
    have v2 : ∀ᵐ x ∂rightLaw Q g, ValidSystem false x.2 :=
      P202.ae_map_of hr (G := fun x : ChartSample => ValidSystem false x.2)
        (hQ.valid.mono fun x hx => mapSystem_valid g.homeo hx)
    rw [← h1'] at v1
    rw [← h2'] at v2
    filter_upwards [ae_of_ae_map m1.aemeasurable v1, ae_of_ae_map m2.aemeasurable v2]
      with x a b
    exact ⟨a, b⟩

end CriticalFK.P1063
