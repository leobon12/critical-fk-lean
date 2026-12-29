import CriticalFK.P99Tilt
import MoT.S15A4K

/-! P99: the two measures on the closed disk in raw units, their scaling under a constant, and almost sure
convergence along a subsequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

theorem measurable_compactify : Measurable compactify := by
  unfold compactify S04.cayley
  exact (Complex.measurable_exp.sub_const _).div (Complex.measurable_exp.add_const _)

theorem finiteVersion_of {μ : Measure ℂ} (h : IsFiniteMeasure μ) : finiteVersion μ = ⟨μ, h⟩ := dite_eq_left h
theorem finiteVersion_not {μ : Measure ℂ} (h : ¬ IsFiniteMeasure μ) : finiteVersion μ = 0 := dite_eq_right h

theorem finiteVersion_coe (μ : Measure ℂ) [h : IsFiniteMeasure μ] : (finiteVersion μ : Measure ℂ) = μ := by
  rw [finiteVersion_of h]; rfl

theorem finiteVersion_smul {c : ℝ} (hc : 0 < c) (μ : Measure ℂ) :
    finiteVersion (ENNReal.ofReal c • μ) = c.toNNReal • finiteVersion μ := by
  by_cases h : IsFiniteMeasure μ
  · have h' : IsFiniteMeasure (ENNReal.ofReal c • μ) := Measure.smul_finite μ ENNReal.ofReal_ne_top
    apply Subtype.ext
    rw [show ((finiteVersion (ENNReal.ofReal c • μ)).1) = _ from finiteVersion_coe _]
    show _ = ((c.toNNReal • finiteVersion μ : FiniteMeasure ℂ) : Measure ℂ)
    rw [FiniteMeasure.toMeasure_smul, finiteVersion_coe]
    rfl
  · have h' : ¬ IsFiniteMeasure (ENNReal.ofReal c • μ) := fun h1 => h ⟨by
      have := h1.measure_univ_lt_top
      rw [Measure.smul_apply, smul_eq_mul] at this
      exact (ENNReal.mul_lt_top_iff.1 this).elim (fun h => h.2) fun h => h.elim
        (fun h => absurd h (ENNReal.ofReal_pos.2 hc).ne') fun h => h ▸ ENNReal.zero_lt_top⟩
    rw [finiteVersion_not h, finiteVersion_not h', smul_zero]

/-! ## The raw state and its rescaling -/

def areaOf (γ : ℝ) (h : StripField) : FiniteMeasure ℂ := finiteVersion ((S04.stripArea γ h).map compactify)
def lenOf (γ : ℝ) (h : StripField) : FiniteMeasure ℂ := finiteVersion ((stripLengthInitial γ h).map compactify)

def raw (γ : ℝ) (ω : StripNoise) : DiskState :=
  (stripShape γ ω, areaOf γ (stripShape γ ω), lenOf γ (stripShape γ ω))

def rescale (γ ℓ b V : ℝ) (x : DiskState) : DiskState :=
  (shift x.1 (2 / γ * Real.log (ℓ / V)), ((ℓ / V) ^ 2).toNNReal • x.2.1, (b * (ℓ / V)).toNNReal • x.2.2)

theorem coe_areaOf {γ : ℝ} {h : StripField} (H : S04.stripArea γ h univ < ⊤) :
    (areaOf γ h : Measure ℂ) = (S04.stripArea γ h).map compactify := by
  have : IsFiniteMeasure (S04.stripArea γ h) := ⟨H⟩
  exact finiteVersion_coe _

theorem coe_lenOf {γ : ℝ} {h : StripField} (H : stripLengthInitial γ h univ < ⊤) :
    (lenOf γ h : Measure ℂ) = (stripLengthInitial γ h).map compactify := by
  have : IsFiniteMeasure (stripLengthInitial γ h) := ⟨H⟩
  exact finiteVersion_coe _

theorem mass_areaOf {γ : ℝ} {h : StripField} (H : S04.stripArea γ h univ < ⊤) :
    ((areaOf γ h).mass : ℝ) = (S04.stripArea γ h univ).toReal := by
  rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass, coe_areaOf H, Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ]

theorem mass_lenOf {γ : ℝ} {h : StripField} (H : stripLengthInitial γ h univ < ⊤) :
    ((lenOf γ h).mass : ℝ) = (stripLengthInitial γ h univ).toReal := by
  rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass, coe_lenOf H, Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ]

theorem areaOf_shift (γ : ℝ) (h : StripField) (c : ℝ) :
    areaOf γ (shift h c) = (Real.exp (γ * c)).toNNReal • areaOf γ h := by
  rw [areaOf, stripArea_shift, Measure.map_smul _ measurable_compactify.aemeasurable, finiteVersion_smul (Real.exp_pos _)]; rfl

theorem rawBoundary_shift (γ : ℝ) (h : StripField) (c : ℝ) :
    stripRawBoundary γ (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • stripRawBoundary γ h := by
  have e : qLen γ (chg γ hWin Complex.log (shift h c)) =
      ENNReal.ofReal (Real.exp (γ / 2 * c)) • qLen γ (chg γ hWin Complex.log h) := by
    ext A _
    rw [S08J.chg_shift S06P9.conf_log, S15A4.qLen_shift]; rfl
  rw [stripRawBoundary, e, Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable]; rfl

theorem stripLengthInitial_shift {γ : ℝ} (hγ : γ ≠ 2) (h : StripField) (c : ℝ) :
    stripLengthInitial γ (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • stripLengthInitial γ h := by
  simp only [stripLengthInitial, ite_eq_right hγ, stripBoundaryBelow, rawBoundary_shift]
  rw [smul_comm]

theorem lenOf_shift {γ : ℝ} (hγ : γ ≠ 2) (h : StripField) (c : ℝ) :
    lenOf γ (shift h c) = (Real.exp (γ / 2 * c)).toNNReal • lenOf γ h := by
  rw [lenOf, stripLengthInitial_shift hγ, Measure.map_smul _ measurable_compactify.aemeasurable, finiteVersion_smul (Real.exp_pos _)]; rfl

/-- The shifted field with boundary measure in the units `b`. -/
theorem state_eq {γ ℓ b : ℝ} (hγ : 0 < γ) (h2 : γ ≠ 2) (hℓ : 0 < ℓ) (hb : 0 < b) {ω : StripNoise}
    (hV : 0 < shapePerimeter γ ω ∧ shapePerimeter γ ω < ⊤) :
    (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω)),
      areaOf γ (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω))),
      b.toNNReal • lenOf γ (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω)))) =
    rescale γ ℓ b (shapePerimeter γ ω).toReal (raw γ ω) := by
  rw [areaOf_shift, lenOf_shift h2, exp_area hγ hℓ hV, exp_length hγ hℓ hV, smul_smul, ← Real.toNNReal_mul hb.le]
  rfl

theorem diskState_eq {γ : ℝ} (hb : 0 < boundaryScale γ) (h : StripField) :
    diskState γ h = (h, areaOf γ h, (boundaryScale γ).toNNReal • lenOf γ h) := by
  rw [diskState, stripLength, Measure.map_smul _ measurable_compactify.aemeasurable, finiteVersion_smul hb]; rfl

/-! ## Continuity of the rescaling -/

theorem shift_apply (h : StripField) (c : ℝ) (φ : Test quantumStrip) : shift h c φ = h φ + c * ∫ z, φ z :=
  MoT.S03F1.shift_eval ..

theorem tendsto_rescale {T : Type} {l : Filter T} {γ ℓ b V : T → ℝ} {x : T → DiskState} {γ₀ ℓ₀ b₀ V₀ : ℝ} {x₀ : DiskState}
    (hγ : Tendsto γ l (𝓝 γ₀)) (hℓ : Tendsto ℓ l (𝓝 ℓ₀)) (hb : Tendsto b l (𝓝 b₀)) (hV : Tendsto V l (𝓝 V₀))
    (hx : Tendsto x l (𝓝 x₀)) (h1 : γ₀ ≠ 0) (h2 : 0 < ℓ₀) (h3 : 0 < V₀) :
    Tendsto (fun t => rescale (γ t) (ℓ t) (b t) (V t) (x t)) l (𝓝 (rescale γ₀ ℓ₀ b₀ V₀ x₀)) := by
  have hq : Tendsto (fun t => ℓ t / V t) l (𝓝 (ℓ₀ / V₀)) := hℓ.div hV h3.ne'
  have hx1 := (continuous_fst.tendsto x₀).comp hx
  have hx2 := ((continuous_fst.comp continuous_snd).tendsto x₀).comp hx
  have hx3 := ((continuous_snd.comp continuous_snd).tendsto x₀).comp hx
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · refine (tendsto_dist_iff quantumStrip).2 fun φ => ?_
    have h := (tendsto_dist_iff quantumStrip).1 hx1 φ
    have hc : Tendsto (fun t => 2 / γ t * Real.log (ℓ t / V t)) l (𝓝 (2 / γ₀ * Real.log (ℓ₀ / V₀))) :=
      (tendsto_const_nhds.div hγ h1).mul (hq.log (div_pos h2 h3).ne')
    have h' := h.add (hc.mul_const (∫ z, φ z))
    exact (shift_apply x₀.1 (2 / γ₀ * Real.log (ℓ₀ / V₀)) φ).symm ▸ h'.congr fun t => (shift_apply _ _ φ).symm
  · exact ((continuous_real_toNNReal.tendsto _).comp (hq.pow 2)).smul hx2
  · exact ((continuous_real_toNNReal.tendsto _).comp (hb.mul hq)).smul hx3

/-! ## Almost sure convergence along a subsequence -/

theorem tendsto_of_integrals {T : Type} {l : Filter T} [l.IsCountablyGenerated] {m : T → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (H : ∀ i : TestIndex ℂ, Tendsto (fun n => ∫ x, (testFamily i x : ℝ) ∂(m n : Measure ℂ)) l
      (𝓝 (∫ x, (testFamily i x : ℝ) ∂(μ : Measure ℂ)))) : Tendsto m l (𝓝 μ) := by
  refine tendsto_of_testFamily fun i => ?_
  have e : ∀ ν : FiniteMeasure ℂ, ∫⁻ x, testFamily i x ∂(ν : Measure ℂ) =
      ENNReal.ofReal (∫ x, (testFamily i x : ℝ) ∂(ν : Measure ℂ)) := fun ν => by
    have hi : Integrable (fun x => (testFamily i x : ℝ)) (ν : Measure ℂ) := (testFamily i).integrable_of_nnreal _
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => NNReal.coe_nonneg _)]
    simp
  simp only [e]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (H i)

theorem subsequence (h : U4_2_untilted_limit) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[<] 2))
    (hs : ∀ n, Subcritical (u n)) : ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun n => raw (u (ms n)) ω) atTop (𝓝 (raw 2 ω)) ∧
        Tendsto (fun n => (shapeArea (u (ms n)) ω).toReal) atTop (𝓝 (shapeArea 2 ω).toReal) ∧
        Tendsto (fun n => (shapePerimeter (u (ms n)) ω).toReal) atTop (𝓝 (shapePerimeter 2 ω).toReal) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  let g : TestIndex ℂ → BoundedContinuousFunction ℂ ℝ := fun i =>
    BoundedContinuousFunction.comp _ (NNReal.isometry_coe.lipschitzWith) (testFamily i)
  let X : TestIndex ℂ ⊕ TestIndex ℂ → ℝ → StripNoise → ℝ := Sum.elim
    (fun i γ ω => ∫ x, g i x ∂((S04.stripArea γ (stripShape γ ω)).map compactify))
    (fun i γ ω => ∫ x, g i x ∂((stripLengthInitial γ (stripShape γ ω)).map compactify))
  have hX : ∀ j, TendstoInMeasure stripNoiseLaw (fun n => X j (u n)) atTop (X j 2) := by
    rintro (i | i)
    · exact (P98.inProb_iff.1 (h3 (g i))).comp hu
    · exact (P98.inProb_iff.1 (h4 (g i))).comp hu
  obtain ⟨ms, hms, H⟩ := P42.subseq_countable hX
  refine ⟨ms, hms, ?_⟩
  have hf : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, shapeArea (u n) ω < ⊤ ∧ shapePerimeter (u n) ω < ⊤ :=
    ae_all_iff.2 fun n => (h2 _ (Or.inl (hs n))).2.2.mono fun ω h => ⟨h.2.1, h.2.2.2⟩
  filter_upwards [H, hf, (h2 2 (Or.inr rfl)).2.2, h1] with ω H hf h0 h1
  have ha : Tendsto (fun n => areaOf (u (ms n)) (stripShape (u (ms n)) ω)) atTop (𝓝 (areaOf 2 (stripShape 2 ω))) := by
    refine tendsto_of_integrals fun i => ?_
    simp only [fun n => coe_areaOf (hf (ms n)).1, coe_areaOf h0.2.1]
    exact H (Sum.inl i)
  have hb : Tendsto (fun n => lenOf (u (ms n)) (stripShape (u (ms n)) ω)) atTop (𝓝 (lenOf 2 (stripShape 2 ω))) := by
    refine tendsto_of_integrals fun i => ?_
    simp only [fun n => coe_lenOf (hf (ms n)).2, coe_lenOf h0.2.2.2]
    exact H (Sum.inr i)
  refine ⟨(h1.comp (hu.comp hms.tendsto_atTop)).prodMk_nhds (ha.prodMk_nhds hb), ?_, ?_⟩
  · have := (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto _).comp ha)
    rw [mass_areaOf h0.2.1] at this
    exact this.congr fun n => mass_areaOf (hf (ms n)).1
  · have := (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto _).comp hb)
    rw [mass_lenOf h0.2.2.2] at this
    exact this.congr fun n => mass_lenOf (hf (ms n)).2

end CriticalFK.P99
