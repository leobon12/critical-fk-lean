import CriticalFK.I01DefsSurface

/-! K15: **the last clause of an extraction depends on the law of the embedded input only**, so every recoupling keeps it. Used by all producers of extractions.
`C`: `K13.HasExploration` for random sizes, `UnitClause` for exact sizes, or `FreeMarks`. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.K15
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {C : Measure SurfaceInput → Prop}

/-- The same law of the input. -/
theorem explored_congr {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    (h : y.primary.law.map (surfaceInput y) = x.primary.law.map (surfaceInput x))
    (hx : C (x.primary.law.map (surfaceInput x))) : C (y.primary.law.map (surfaceInput y)) := by
  rw [h]; exact hx

/-- The input is read from one sample π of the old space. -/
theorem explored_read {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {π : Ω' → Ω} (hm : AEMeasurable (surfaceInput x) x.primary.law)
    (hπ : Measurable π) (hl : y.primary.law.map π = x.primary.law) (h : surfaceInput y = surfaceInput x ∘ π)
    (hx : C (x.primary.law.map (surfaceInput x))) : C (y.primary.law.map (surfaceInput y)) := by
  refine explored_congr ?_ hx
  rw [h, ← AEMeasurable.map_map_of_aemeasurable (by rwa [hl]) hπ.aemeasurable, hl]

/-- The input from limit, sphere and height. -/
theorem input_read {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {π : Ω' → Ω}
    (h : ∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧ y.height ω = x.height (π ω)) :
    surfaceInput y = surfaceInput x ∘ π := funext fun ω => by
  obtain ⟨h1,h2,h3⟩ := h ω
  have h4 : placedCells y ω = placedCells x (π ω) := by unfold placedCells primaryPlaces; rw [h1]
  simp only [surfaceInput,embeddedPart,Function.comp_apply,h1,h2,h3,h4]

/-- The law of a pair (t, E), where E is drawn by the kernel K from q and t is a function of q up to a null set. -/
theorem drawn_law {Y C E P : Type} [MeasurableSpace Y] [MeasurableSpace C] [MeasurableSpace E] [MeasurableSpace P] (μ : Measure Y) [IsProbabilityMeasure μ]
    (K : Kernel C E) [IsMarkovKernel K] {q : Y → C} (hq : Measurable q) {t : Y → P} {f : C → P} (hf : AEMeasurable f (μ.map q)) (ht : ∀ᵐ y ∂μ, t y = f (q y)) :
    (μ ⊗ₘ K.comap q hq).map (fun w => (t w.1,w.2)) = (μ.map q ⊗ₘ K).map fun s => (f s.1,s.2) := by
  have hp : IsProbabilityMeasure (μ.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have m1 : Measurable fun w : Y × E => (q w.1,w.2) := (hq.comp measurable_fst).prodMk measurable_snd
  have e1 : (μ ⊗ₘ K.comap q hq).map (fun w => (q w.1,w.2)) = μ.map q ⊗ₘ K := by
    ext A hA
    rw [Measure.map_apply m1 hA, Measure.compProd_apply (m1 hA), Measure.compProd_apply hA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hq]
    rfl
  have g1 : AEMeasurable (fun s : C × E => (f s.1,s.2)) (μ.map q ⊗ₘ K) := by
    refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
    refine AEMeasurable.comp_measurable (g := f) (f := Prod.fst) ?_ measurable_fst
    have : (μ.map q ⊗ₘ K).map Prod.fst = μ.map q := Measure.fst_compProd _ _
    rwa [this]
  rw [← e1] at g1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable g1 m1.aemeasurable]
  refine Measure.map_congr ?_
  have h2 : (μ ⊗ₘ K.comap q hq).map Prod.fst = μ := Measure.fst_compProd _ _
  have h3 : ∀ᵐ y ∂(μ ⊗ₘ K.comap q hq).map Prod.fst, t y = f (q y) := by rw [h2]; exact ht
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h3] with w hw
  exact Prod.ext hw rfl

end CriticalFK.K15
#print axioms CriticalFK.K15.drawn_law
