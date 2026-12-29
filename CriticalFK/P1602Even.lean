import CriticalFK.P1602Frame

/-! P1602, for P1637: `P1637.evenRed_of` for the clause as it stands in `I01DefsSharedInput.lean`, where the view also holds
the colour of the point 0 and the places of the cells. The proof is that of P1637: whatever is read from sphere, loops, cells
and frame in the same way in both charts can be added to the face. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1602
open I01

/-- The view without the tree: marked sphere with colour, and places of the cells. -/
def faceOf (g : ReadChart) (E : EmbeddedPart) : MarkedTarget × Placements :=
  let w := viewOf g ((fun _ => .inl ()),E)
  (w.1,w.2.2)

theorem faceOf_measurable (g : ReadChart) : Measurable (faceOf g) := by
  have h : Measurable fun E : EmbeddedPart => viewOf g ((fun _ => .inl ()),E) :=
    (viewOf_measurable g).comp (measurable_const.prodMk measurable_id)
  exact (measurable_fst.comp h).prodMk (measurable_snd.snd.comp h)

/-- `P1637.EvenFace` with colour and cells. -/
def EvenFace (μ : Measure EmbeddedPart) : Prop :=
  (μ.map (faceOf .sphere)).withDensity (fun w => redMass w.1) = (μ.restrict thirdRed).map (faceOf .marks)

/-- An even frame given y is an even frame with every reading of y. -/
theorem evenRed_of {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (L : Kernel Y EmbeddedPart)
    [IsMarkovKernel L] {t : Y → S12.PrimaryInput} (ht : Measurable t) (h : ∀ᵐ y ∂μ, EvenFace (L y)) :
    EvenRed ((μ ⊗ₘ L).map fun w => (t w.1,w.2)) := by
  have hr : Measurable fun w : Y × EmbeddedPart => ((t w.1,w.2) : SurfaceInput) := (ht.comp measurable_fst).prodMk measurable_snd
  have hG : MeasurableSet {v : SurfaceInput | v.2 ∈ thirdRed} := redInput_measurable
  have hR : Measurable fun w : View => redMass w.1 := redMass_measurable.comp measurable_fst
  have hR' : Measurable fun w : MarkedTarget × Placements => redMass w.1 := redMass_measurable.comp measurable_fst
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hv : ∀ g, Measurable fun v : SurfaceInput => φ (viewOf g v) := fun g => hφ.comp (viewOf_measurable g)
  have hF : Measurable fun v : SurfaceInput => redMass (viewOf .sphere v).1 * φ (viewOf .sphere v) :=
    (hR.comp (viewOf_measurable _)).mul (hv _)
  have e1 : ∫⁻ w, φ w ∂(((μ ⊗ₘ L).map fun w => ((t w.1,w.2) : SurfaceInput)).map (viewOf .sphere)).withDensity
      (fun w => redMass w.1) =
        ∫⁻ y, ∫⁻ E, redMass (faceOf .sphere E).1 * φ ((faceOf .sphere E).1,t y,(faceOf .sphere E).2) ∂L y ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hR hφ, lintegral_map (hR.mul hφ) (viewOf_measurable _)]
    refine (lintegral_map hF hr).trans ?_
    exact Measure.lintegral_compProd (hF.comp hr)
  have e2 : ∫⁻ w, φ w ∂((((μ ⊗ₘ L).map fun w => ((t w.1,w.2) : SurfaceInput)).restrict {v | v.2 ∈ thirdRed}).map
      (viewOf .marks)) =
        ∫⁻ y, ∫⁻ E, thirdRed.indicator (fun E => φ ((faceOf .marks E).1,t y,(faceOf .marks E).2)) E ∂L y ∂μ := by
    rw [lintegral_map hφ (viewOf_measurable _), ← lintegral_indicator hG]
    refine (lintegral_map ((hv _).indicator hG) hr).trans ?_
    exact Measure.lintegral_compProd (((hv _).indicator hG).comp hr)
  rw [e1, e2]
  refine lintegral_congr_ae (h.mono fun y hy => ?_)
  have hψ : Measurable fun w : MarkedTarget × Placements => φ (w.1,t y,w.2) :=
    hφ.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h1 := congrArg (fun ν => ∫⁻ w, φ (w.1,t y,w.2) ∂ν) hy
  rw [lintegral_withDensity_eq_lintegral_mul _ hR' hψ,
    lintegral_map (hR'.mul hψ) (faceOf_measurable _), lintegral_map hψ (faceOf_measurable _),
    ← lintegral_indicator thirdRed_measurable] at h1
  exact h1

end CriticalFK.P1602
#print axioms CriticalFK.P1602.evenRed_of
