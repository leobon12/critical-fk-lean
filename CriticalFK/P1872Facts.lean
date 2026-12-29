import CriticalFK.P1872Read
import CriticalFK.P192Length

/-! P1872: the loops of the auxiliary field are a CLE4; so almost every sample is `Fine` and its density is positive. The law of the
two fields is the image of the samples with this density. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1872
open ST2 I01 S10
open ST3 (Occurrence occurrenceLoop)

theorem measurable_loopsOf (H : P1761.WallInputs) : Measurable loopsOf :=
  P203.measurable_unmarked.comp (H.six.2.1 false).1.1

/-- The loops which the auxiliary field shows are a CLE4. -/
theorem loops_law (H : P1761.WallInputs) : auxiliaryLaw.map loopsOf = (ST3.cle4Law : Measure ST3.LoopCollection) := by
  obtain ⟨-, haux, -, -, ⟨ν, hν, hlaw⟩, -⟩ := (H.six.1 false).1
  rw [H.cle.2.1 ν hν] at hlaw
  rw [← haux, Measure.map_map (measurable_loopsOf H) measurable_fst, ← hlaw]
  exact Measure.map_congr ((twin_ae H).mono fun w hw => hw.loops)

/-- Facts about sphere and loops hold for almost every sample. -/
theorem sample_ae (H : P1761.WallInputs) {p : P701.Target → Prop} (h : ∀ᵐ a ∂P701.sphereLoops, p a) :
    ∀ᵐ x ∂samples, p (x.1.1,loopsOf x.2) := by
  have hl := measurable_loopsOf H
  have h1 := Measure.map_prod_map (Pcrit : Measure State) auxiliaryLaw measurable_id hl
  rw [Measure.map_id, loops_law H] at h1
  have h2 : ∀ᵐ a ∂((Pcrit : Measure State).prod auxiliaryLaw).map (Prod.map id loopsOf), p a := by rw [← h1]; exact h
  have h3 := ae_of_ae_map (measurable_id.prodMap hl).aemeasurable h2
  have h4 : Measure.QuasiMeasurePreserving (Prod.map Prod.fst id : Sample → State × AuxiliaryField) samples
      ((Pcrit : Measure State).prod auxiliaryLaw) := by
    refine ⟨measurable_fst.prodMap measurable_id, ?_⟩
    have h5 := Measure.map_prod_map ((Pcrit : Measure State).prod heights) auxiliaryLaw measurable_fst measurable_id
    rw [Measure.map_id] at h5
    rw [samples, ← h5]
    exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  exact h4.ae h3

theorem measurable_fieldDens (H : P1761.WallInputs) (b p c κ : ℝ) {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ) :
    Measurable (fieldDens b p c κ ℓ) := by
  have h1 : Measurable fun x : Sample => (((x.1.1,loopsOf x.2),x.1.2) : P1758.Place) :=
    (measurable_fst.fst.prodMk ((measurable_loopsOf H).comp measurable_snd)).prodMk measurable_fst.snd
  have h2 : Measurable fun x : Sample => ENNReal.ofReal (Real.exp (-2 * x.1.2)) :=
    (Real.measurable_exp.comp (measurable_fst.snd.const_mul _)).ennreal_ofReal
  exact h2.mul ((measurable_loopSum (measurable_weight b p c κ) hℓ).comp h1)

theorem weight_cancel (t : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (2 * t)) * (ENNReal.ofReal (Real.exp (-2 * t)) * a) = a := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- An integral over the samples. -/
theorem samples_lintegral {G : Sample → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂samples = ∫⁻ t, ENNReal.ofReal (Real.exp (2 * t)) * ∫⁻ s, ∫⁻ J, G ((s,t),J) ∂auxiliaryLaw ∂(Pcrit : Measure State) := by
  have h1 : Measurable fun q : State × ℝ => ∫⁻ J, G (q,J) ∂auxiliaryLaw := hG.lintegral_prod_right'
  have h2 : Measurable fun q : ℝ × State => ∫⁻ J, G ((q.2,q.1),J) ∂auxiliaryLaw := h1.comp (measurable_snd.prodMk measurable_fst)
  have h3 : Measurable fun t : ℝ => ∫⁻ s, ∫⁻ J, G ((s,t),J) ∂auxiliaryLaw ∂(Pcrit : Measure State) := h2.lintegral_prod_right'
  rw [samples, lintegral_prod _ hG.aemeasurable, lintegral_prod_symm _ h1.aemeasurable, heights,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h3]
  rfl

/-- **The law of the two fields** is the image of the samples with the density `fieldDens`. -/
theorem law_samples (H : P1761.WallInputs) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {b p c κ : ℝ} {ℓ : State × ST3.Loop → ℝ} (hℓ : Measurable ℓ)
    (h : x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) = P1871.palmMeasure ℓ b p c κ) :
    P567.fieldLaw x = (samples.withDensity (fieldDens b p c κ ℓ)).map toFields := by
  have hD := measurable_fieldDens H b p c κ hℓ
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφt : Measurable fun x => φ (toFields x) := hφ.comp measurable_toFields
  rw [fieldLaw_sum H hx hℓ h hφ, lintegral_map hφ measurable_toFields, lintegral_withDensity_eq_lintegral_mul _ hD hφt,
    samples_lintegral (hD.mul hφt)]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun J => ?_
  rw [Pi.mul_apply, fieldDens, mul_assoc, weight_cancel]
  rfl

/-- Almost every sample is fine, with positive density. -/
theorem fine_ae (H : P1761.WallInputs) (h9 : S08.P5_9) (h2 : S01.P2_9) (hX : WholeWallExhaustion) {b p c κ : ℝ} (hc : 0 < c)
    (hκ : 0 < κ) {ℓ : State × ST3.Loop → ℝ} (hℓ : P1758.IsLength ℓ) (hfin : ∀ᵐ x ∂samples, fieldDens b p c κ ℓ x ≠ ⊤) :
    ∀ᵐ x ∂samples, Fine b p c κ ℓ x ∧ fieldDens b p c κ ℓ x ≠ 0 := by
  have a1 : ∀ᵐ x ∂samples, P569.AreaRead (realField x.1.1 x.1.2) x.1.2 := by
    have := (Measure.quasiMeasurePreserving_fst (μ := (Pcrit : Measure State).prod heights) (ν := auxiliaryLaw)).ae
      (Measure.quasiMeasurePreserving_fst.ae (state_facts h2))
    exact this.mono fun x hx => area_of_state hx.2.1 hx.2.2 _
  have a2 := sample_ae H (P1818.all_cuts h9)
  have a3 := sample_ae H hℓ.eq
  have a4 := sample_ae H (P705.base_of_sample (p := fun a => ∀ i : Occurrence a.2, 0 < S09.intrinsicLength a.1 (occurrenceLoop i))
    (P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed).2.2.2)
  have a5 := sample_ae H (P705.base_of_sample (p := fun a => ∀ i : Occurrence a.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace)
    ((P705.good_sample H.cle h9).mono fun y hy i => (hy.2 i).2.1))
  have a6 := sample_ae H (p := fun a => ∃ i : Occurrence a.2, P705.Splits (occurrenceLoop i))
    (Measure.quasiMeasurePreserving_snd.ae (P705.cle_splits H.cle H.six hX))
  filter_upwards [a1, a2, a3, a4, a5, a6, hfin] with x b1 b2 b3 b4 b5 b6 b7
  refine ⟨⟨b1, fun i => ⟨b5 i, b2 i, b3 i, b4 i⟩, b7⟩, fun h0 => ?_⟩
  obtain ⟨i, hi⟩ := b6
  rw [dens_tsum hℓ.borel, ENNReal.tsum_eq_zero] at h0
  have h3 := h0 i
  rw [ite_eq_left hi, ENNReal.ofReal_eq_zero] at h3
  have h4 : 0 < Real.exp x.1.2 * ℓ (x.1.1,occurrenceLoop i) := mul_pos (Real.exp_pos _) (by rw [b3 i]; exact b4 i)
  exact absurd (value_pos (b := b) (p := p) hc hκ h4 x.1.2) (not_lt.2 h3)

end CriticalFK.P1872
