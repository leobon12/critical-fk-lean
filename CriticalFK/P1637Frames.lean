import CriticalFK.P1637Frame

/-! P1637: **even frames from two exchangeable frames.** The surface x is drawn, then the frame u (with third point red) and the marks p,
both from the law N x of three area points. Whatever a chart shows is ONE function H of surface and frame; so the face in the chart
`sphere` is H (x,u), in the chart `marks` it is H (x,p). It does not matter how much H shows: marked sphere, colour, places of cells.
This serves the clause `face` of `IsEmbedding` for the old and for the new text of `EvenFace`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01

section frames
variable {X M : Type} [MeasurableSpace X] [MeasurableSpace M] (μ : Measure X) (N : Kernel X M) (R : Set (X × M))

/-- Mass of the red frames over x. -/
def redPart (x : X) : ℝ≥0∞ := N x {p | (x,p) ∈ R}

/-- Surface, frame conditioned to be red, free marks. -/
def frameLaw : Measure ((X × M) × M) :=
  (((μ ⊗ₘ N).restrict R).withDensity fun a => (redPart N R a.1)⁻¹) ⊗ₘ N.comap Prod.fst measurable_fst

variable {N R} [IsMarkovKernel N]

theorem redPart_measurable (hR : MeasurableSet R) : Measurable (redPart N R) := Kernel.measurable_kernel_prodMk_left hR

/-- Integral over the frame alone, or over the marks alone. -/
theorem frame_integral [SFinite μ] (hR : MeasurableSet R) {f : (X × M) × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂frameLaw μ N R =
      ∫⁻ x, ∫⁻ u, R.indicator (fun a => (redPart N R a.1)⁻¹ * ∫⁻ p, f (a,p) ∂N a.1) (x,u) ∂N x ∂μ := by
  have hm : Measurable fun a : X × M => (redPart N R a.1)⁻¹ := ((redPart_measurable hR).comp measurable_fst).inv
  have hi : Measurable fun a : X × M => ∫⁻ p, f (a,p) ∂N a.1 :=
    hf.lintegral_kernel_prod_right' (κ := N.comap Prod.fst measurable_fst)
  unfold frameLaw
  rw [Measure.lintegral_compProd hf]
  simp only [Kernel.comap_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hi, ← lintegral_indicator hR,
    Measure.lintegral_compProd ((hm.mul hi).indicator hR)]
  rfl

theorem evenFace_of_frames [SFinite μ] (hR : MeasurableSet R) {E : (X × M) × M → EmbeddedPart} (hE : Measurable E)
    {H : X × M → MarkedTarget × Placements} (hH : Measurable H)
    (h : ∀ᵐ s ∂frameLaw μ N R, faceOf .sphere (E s) = H s.1 ∧ redMass (H s.1).1 = redPart N R s.1.1 ∧
      (E s ∈ thirdRed ↔ (s.1.1,s.2) ∈ R) ∧ (E s ∈ thirdRed → faceOf .marks (E s) = H (s.1.1,s.2))) :
    EvenFace ((frameLaw μ N R).map E) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hr : Measurable fun w : MarkedTarget × Placements => redMass w.1 := redMass_measurable.comp measurable_fst
  have hR' : MeasurableSet {s : (X × M) × M | (s.1.1,s.2) ∈ R} := (measurable_fst.fst.prodMk measurable_snd) hR
  have hφH : Measurable fun a => φ (H a) := hφ.comp hH
  have hq := redPart_measurable (N := N) hR
  have f1 : Measurable fun s : (X × M) × M => redPart N R s.1.1 * φ (H s.1) :=
    (hq.comp measurable_fst.fst).mul (hφH.comp measurable_fst)
  have f2 : Measurable fun s : (X × M) × M => R.indicator (fun a => φ (H a)) (s.1.1,s.2) :=
    (hφH.indicator hR).comp (measurable_fst.fst.prodMk measurable_snd)
  have e1 : ∫⁻ w, φ w ∂(((frameLaw μ N R).map E).map (faceOf .sphere)).withDensity (fun w => redMass w.1) =
      ∫⁻ s, redPart N R s.1.1 * φ (H s.1) ∂frameLaw μ N R := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hr hφ, lintegral_map (hr.mul hφ) (faceOf_measurable _)]
    refine (lintegral_map ((hr.mul hφ).comp (faceOf_measurable _)) hE).trans (lintegral_congr_ae (h.mono fun s hs => ?_))
    simp only [Function.comp_apply, Pi.mul_apply, hs.1, hs.2.1]
  have e2 : ∫⁻ w, φ w ∂((((frameLaw μ N R).map E).restrict thirdRed).map (faceOf .marks)) =
      ∫⁻ s, R.indicator (fun a => φ (H a)) (s.1.1,s.2) ∂frameLaw μ N R := by
    have hg : Measurable fun e => φ (faceOf .marks e) := hφ.comp (faceOf_measurable _)
    rw [lintegral_map hφ (faceOf_measurable _), ← lintegral_indicator thirdRed_measurable]
    refine (lintegral_map (hg.indicator thirdRed_measurable) hE).trans (lintegral_congr_ae (h.mono fun s hs => ?_))
    by_cases k : E s ∈ thirdRed
    · simp only [indicator_of_mem k, indicator_of_mem (hs.2.2.1.1 k), hs.2.2.2 k]
    · simp only [indicator_of_notMem k, indicator_of_notMem (fun k' => k (hs.2.2.1.2 k'))]
  rw [e1, e2, frame_integral μ hR f1, frame_integral μ hR f2]
  refine lintegral_congr fun x => ?_
  -- both sides are the integral of φ ∘ H over the red frames
  let G : ℝ≥0∞ := ∫⁻ p, R.indicator (fun a => φ (H a)) (x,p) ∂N x
  have hs : MeasurableSet {p | (x,p) ∈ R} := measurable_prodMk_left hR
  have mG : Measurable fun p => R.indicator (fun a => φ (H a)) (x,p) := (hφH.indicator hR).comp measurable_prodMk_left
  have r1 : ∀ u, R.indicator (fun a => (redPart N R a.1)⁻¹ * ∫⁻ p, redPart N R a.1 * φ (H a) ∂N a.1) (x,u) =
      (redPart N R x)⁻¹ * redPart N R x * R.indicator (fun a => φ (H a)) (x,u) := fun u => by
    by_cases k : (x,u) ∈ R
    · simp only [indicator_of_mem k, lintegral_const, measure_univ, mul_one, mul_assoc]
    · simp only [indicator_of_notMem k, mul_zero]
  have r2 : ∀ u, R.indicator (fun a => (redPart N R a.1)⁻¹ * ∫⁻ p, R.indicator (fun a => φ (H a)) (a.1,p) ∂N a.1) (x,u) =
      {p | (x,p) ∈ R}.indicator (fun _ => (redPart N R x)⁻¹ * G) u := fun u => by
    by_cases k : (x,u) ∈ R
    · rw [indicator_of_mem k, indicator_of_mem (show u ∈ {p | (x,p) ∈ R} from k)]
    · rw [indicator_of_notMem k, indicator_of_notMem (show u ∉ {p | (x,p) ∈ R} from k)]
  simp only [r1, r2]
  rw [lintegral_const_mul _ mG, lintegral_indicator_const hs]
  change _ * G = (redPart N R x)⁻¹ * G * redPart N R x
  ring

end frames

end CriticalFK.P1637
#print axioms CriticalFK.P1637.evenFace_of_frames
