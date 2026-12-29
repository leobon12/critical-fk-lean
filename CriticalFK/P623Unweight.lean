import CriticalFK.P170Cut

/-! P623: removing a finite positive density from both marginals of a coupling. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace CriticalFK.P623

theorem density_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (T : X → Y) (hT : Measurable T)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (fun x => w (T x))).map T = (μ.map T).withDensity w := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hT,
    lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_map (hw.mul hf) hT]
  simpa only [Function.comp_def, Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul μ (hw.comp hT) (hf.comp hT)

theorem unweight_coupling {X A B : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (J : Measure X) (μ : Measure A) (ν : Measure B)
    (a : X → A) (b : X → B) (ha : Measurable a) (hb : Measurable b)
    (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hμ : J.map a = μ.withDensity f) (hν : J.map b = ν.withDensity g)
    (hfg : ∀ᵐ x ∂J, f (a x) = g (b x))
    (hf0 : ∀ᵐ x ∂μ, f x ≠ 0) (hfT : ∀ᵐ x ∂μ, f x ≠ ⊤)
    (hg0 : ∀ᵐ x ∂ν, g x ≠ 0) (hgT : ∀ᵐ x ∂ν, g x ≠ ⊤) :
    let J' := J.withDensity (fun x => (f (a x))⁻¹)
    J'.map a = μ ∧ J'.map b = ν ∧ J' ≪ J := by
  dsimp only
  refine ⟨?_, ?_, withDensity_absolutelyContinuous _ _⟩
  · rw [density_map J a ha (fun y => (f y)⁻¹) hf.inv, hμ]
    exact withDensity_inv_same hf hf0 hfT
  · have he : (fun x => (f (a x))⁻¹) =ᵐ[J] fun x => (g (b x))⁻¹ :=
      hfg.mono fun _ h => congrArg Inv.inv h
    rw [withDensity_congr_ae he,
      density_map J b hb (fun y => (g y)⁻¹) hg.inv, hν]
    exact withDensity_inv_same hg hg0 hgT

theorem separationWeight_pos {v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    0 < S08.separationWeight v :=
  ENNReal.ofReal_pos.2 (mul_pos (mul_pos (by norm_num) h0) (sub_pos.2 h1))

/-- No choice of a conditional disk kernel can put mass outside the open
area interval. The fallback zero kernel also satisfies this assertion. -/
theorem quantumPair_positive (C : ℝ) :
    ∀ᵐ q ∂S08.quantumPairLaw 2 C, 0 < q.1.2 ∧ q.1.2 < 1 := by
  rcases P170.kernel_cases 2 with hK | hK
  · exact (P170.quantumPair_ae (C := C) (by norm_num [S04.shape]) hK).2.mono
      fun _ h => h.1.2
  · simp [S08.quantumPairLaw, S08.matchedPairLaw, hK]

end CriticalFK.P623
