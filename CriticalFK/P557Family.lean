import CriticalFK.P513Ordinary
import CriticalFK.P557Proto
import CriticalFK.P557Small
import CriticalFK.P519Fields
import CriticalFK.I01StatementsActualFields

/-! P557: laws in a family over one embedded input; the mean of the prototype kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P571

instance seedsProb : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw; infer_instance

theorem protoPair_measurable : Measurable protoPair := P519.zoomPair_measurable ringWindow 10 one_pos 0

theorem shellPair_measurable (c : GridCode) (hr : 0 < (ringAt c).radius) : Measurable (shellPair c) :=
  P519.zoomPair_measurable ringWindow _ hr _

theorem radius_pos (c : GridCode) : 0 < (ringAt c).radius := by
  change 0 < ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)); positivity

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- Members of a family have the same law of the fields and of the full input. -/
theorem family_law {x : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits} (h : IsSurfaceFamily x T) (e : ℕ) :
    fieldLaw (x e) = fieldLaw (x 0) := by
  obtain ⟨-, -, -, h1, h2⟩ := h e
  have hs (e : ℕ) := (P589.surface_core .free (x e) (h e).1).2.2.1
  have : IsSFiniteKernel fieldCompanionKernel := by
    rcases P513.companion_cases with h | h
    · infer_instance
    · rw [h]; infer_instance
  have := (P589.surface_core .free (x 0) (h 0).1).1
  have h0 : (x e).primary.law = (x 0).primary.law := by rw [h1]
  have he : IsProbabilityMeasure (x e).primary.law := h0 ▸ this
  change surfaceLaw .marks (x e) = surfaceLaw .marks (x 0)
  rw [P705.surfaceLaw_painted .marks (x e) (hs e), P705.surfaceLaw_painted .marks (x 0) (hs 0), h0]
  refine Measure.compProd_congr ?_
  filter_upwards [h2] with ω hω
  have h3 : (x e).sphere ω = (x 0).sphere ω := congrArg (fun v : SurfaceInput => v.2.1.1) hω
  rw [Kernel.comap_apply, Kernel.comap_apply, h3]

theorem family_input {x : ℕ → RawSurfaceData Ω} {T : ℕ → CostUnits} (h : IsSurfaceFamily x T)
    (hF : FieldInputMeasurable) (e : ℕ) : inputLaw (x e) = inputLaw (x 0) := by
  have h1 := (h e).2.2.2.2
  have hfst := (hF .free Ω (x 0) (h 0).1 .marks (by decide)).2.1
  simp only [inputLaw, fieldInputLaw]
  rw [show surfaceLaw .marks (x e) = surfaceLaw .marks (x 0) from family_law h e]
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ s ∂surfaceLaw .marks (x 0), surfaceInput (x e) s.1 = surfaceInput (x 0) s.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact h1)
  filter_upwards [h2] with s hs
  simp only [fieldInput, hs]

theorem protoReading_measurable {x : RawSurfaceData Ω} {T : CostUnits} (hl : HasSurfaceLimits x T) :
    Measurable (protoReading x T) := by
  refine measurable_pi_iff.2 fun q => ?_
  exact ((measurable_pi_apply _).comp ((measurable_pi_apply 0).comp (hl .marks).2.1)).comp measurable_fst

/-- Mean of a conditional probability. -/
theorem mean_condDistrib {S W : Type} [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {V : Type} [MeasurableSpace V] {P : Measure S} [IsFiniteMeasure P] {X : S → V} {Y : S → W} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {D : Set W} (hD : MeasurableSet D) :
    ∫⁻ v, condDistrib Y X P v D ∂P.map X = P (Y ⁻¹' D) := by
  have h1 := compProd_map_condDistrib hX hY
  have h2 := congrArg (fun m => m (univ ×ˢ D)) h1
  rw [Measure.compProd_apply (MeasurableSet.univ.prod hD),
    Measure.map_apply_of_aemeasurable (hX.prodMk hY) (MeasurableSet.univ.prod hD)] at h2
  simpa [mk_preimage_prod_right, preimage] using h2

end
end CriticalFK.P557
