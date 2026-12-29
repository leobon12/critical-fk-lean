import CriticalFK.P704Assemble
import CriticalFK.P704Coloured

/-! P704. The four facts about one surface which are left open for the plan, and what follows: `FieldsDecide'`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

section Facts
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)

/-- The label in both charts tells the marks: a Möbius map which keeps area and loops is the identity. -/
def MarksFromLabels : Prop := ∃ ρ : Label × Label → Marks, Measurable ρ ∧
  ∀ᵐ ω ∂x.primary.law, ρ (label .sphere x ω,label .marks x ω) = (x.sphere ω).1.2

/-- The marks are spread like three points from the area. -/
def MarksSpread : Prop := x.primary.law.map (fun ω => (label .sphere x ω,(x.sphere ω).1.2)) ≪
  (x.primary.law.map (label .sphere x)) ⊗ₘ marksKernel

/-- The embedded input tells the colours. -/
def ColoursFromInput : Prop := ∃ R : SurfaceInput → ℝ, Measurable R ∧
  ∀ᵐ ω ∂x.primary.law, mainLimit x ω = R (surfaceInput x ω)

/-- The two fields tell the label. -/
def LabelFromFields : Prop := ∀ g, g ≠ ReadChart.finite → ∃ F : PlaneField × S10.AuxiliaryField → Label, Measurable F ∧
  ∀ᵐ s ∂surfaceLaw' g x, F (inputFields g (fieldInput x s)) = label g x s.1

end Facts

/-- One surface x, with a fresh surface y next to it. -/
theorem decide_of_fresh (hf : FieldInputMeasurable) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {κ₀ : SurfaceKind}
    {x : RawSurfaceData Ω} (hx : IsSurface κ₀ x) {T : CostUnits} (hl : HasSurfaceLimits x T) {y : RawSurfaceData Ω'}
    {X : Ω' → SurfaceInput} (f : IsFresh x T y X) (hn : MarksNear y)
    (hr : ∀ C, MeasurableSet C → ReadSet y (label .marks y ⁻¹' C)) (hG : SamplerAt y (label .marks y))
    (hs : ∀ [IsProbabilityMeasure y.primary.law], Settled y fun ω => (y.primary.limit ω).tree)
    (hm : MarksFromLabels y) (hw : MarksSpread x) (hc : ColoursFromInput x) (hF : LabelFromFields x)
    (g : ReadChart) (hg : g ≠ .finite) (K : Set ℂ) [IsFiniteMeasure x.primary.law] :
    ∃ k : Kernel (PlaneField × S10.AuxiliaryField) SurfaceProfiles, IsMarkovKernel k ∧
      ∀ᵐ s ∂surfaceLaw' g x, condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x s.1) = k (inputFields g (fieldInput x s)) := by
  have := (P589.surface_core κ₀ x hx).1
  obtain ⟨κ', hy, _⟩ := f.surface
  have := (P589.surface_core κ' y hy).1
  obtain ⟨ρ, hρ, hρ'⟩ := hm
  obtain ⟨R, hR, hR'⟩ := hc
  obtain ⟨F, hFm, hF⟩ := hF g hg
  have hlr : Measurable[readSpace y] (label .marks y) := fun C hC =>
    ⟨(label_measurable hy .marks hC).nullMeasurableSet, hr C hC⟩
  obtain ⟨Q, κ, _, _, e1, e2⟩ := fresh_kernel f hn hG hs hlr hρ hρ'
  have hX := (P589.SurfaceInputMeasurable_of κ₀ Ω x hx).2
  have hU : AEMeasurable (fun ω => (surfaceInput x ω,mainLimit x ω)) x.primary.law :=
    hX.prodMk (mainLimit_measurable hx).aemeasurable
  have hV : Measurable fun ω => (X ω,mainLimit y ω) := f.input.prodMk (mainLimit_measurable hy)
  have e3 : (y.primary.law.map fun ω => (X ω,mainLimit y ω)) = x.primary.law.map fun ω => (surfaceInput x ω,mainLimit x ω) := by
    have := congrArg (Measure.map Prod.fst) f.same
    rwa [Measure.map_map measurable_fst (hV.prodMk f.profiles),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hU.prodMk (hl .sphere).2.1.aemeasurable)] at this
  have hi := inputLabel_measurable .sphere
  have e4 : (y.primary.law.map fun ω => inputLabel .sphere (X ω,mainLimit y ω)) = x.primary.law.map (label .sphere x) := by
    have := congrArg (Measure.map (inputLabel .sphere)) e3
    rwa [Measure.map_map hi hV, AEMeasurable.map_map_of_aemeasurable hi.aemeasurable hU] at this
  rw [f.same, e3] at e1
  rw [e4] at e2
  obtain ⟨k, hk, e⟩ := label_decides hx hl Q κ e1 e2 hw hR hR' g hg
  have hKm := restrictProfiles_measurable K
  have : IsMarkovKernel (k.map (restrictProfiles K)) := Kernel.IsMarkovKernel.map _ hKm
  refine ⟨(k.map (restrictProfiles K)).comap F hFm, inferInstance, ?_⟩
  have q : Measure.QuasiMeasurePreserving Prod.fst (surfaceLaw' g x) x.primary.law :=
    ⟨measurable_fst, (fst_surfaceLaw' hf hx hg).le.absolutelyContinuous⟩
  have a := ae_of_ae_map hX (condDistrib_comp hX (hl g).2.1.aemeasurable hKm)
  filter_upwards [q.ae a, q.ae e, hF] with s a b c
  rw [Kernel.comap_apply, c, Kernel.map_apply _ hKm, ← b, ← Kernel.map_apply _ hKm]
  exact a

end CriticalFK.P704
