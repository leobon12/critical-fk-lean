import CriticalFK.P612Translate

/-! P612: translation of the chosen vague limits, including their zero fallback. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P612
open MoT.S03A2 S04

theorem vague_homeomorph {I : Set ℝ} {m : ℕ → Measure ℝ} {μ : Measure ℝ}
    (h : Vg I m μ) (e : ℝ ≃ₜ ℝ) :
    Vg (e.symm ⁻¹' I) (fun n => (m n).map e) (μ.map e) := by
  refine ⟨?_, ?_, ?_⟩
  · change (μ.map e.toMeasurableEquiv) (e.symm ⁻¹' I)ᶜ = 0
    rw [e.toMeasurableEquiv.measurableEmbedding.map_apply]
    change μ (e ⁻¹' (e.symm ⁻¹' I)ᶜ) = 0
    simpa only [preimage_compl, preimage_preimage, Function.comp_def,
      e.symm_apply_apply, preimage_id'] using h.1
  · intro K hK hKI
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    apply h.2.1 _ (e.isCompact_preimage.2 hK)
    intro x hx
    simpa using hKI hx
  · intro f hf hs hi
    have ht : tsupport (f ∘ e) ⊆ e ⁻¹' tsupport f :=
      closure_minimal (fun x hx => subset_tsupport f hx)
        (isClosed_tsupport f |>.preimage e.continuous)
    have hh := h.2.2 (f ∘ e) (hf.comp e.continuous) (hs.comp_homeomorph e)
      (fun x hx => by simpa using hi (ht hx))
    have heInt (ν : Measure ℝ) : (∫ x, f x ∂ν.map e) = ∫ x, f (e x) ∂ν :=
      integral_map_equiv e.toMeasurableEquiv f
    simpa only [heInt, Function.comp_def] using hh

theorem density_translate (c : ℝ) (f : ℝ → ℝ≥0∞) :
    (volume.withDensity (fun x => f (x + c))).map (fun x => x + c) =
      volume.withDensity f := by
  ext B hB
  rw [Measure.map_apply (by fun_prop) hB,
    withDensity_apply _ ((by fun_prop : Measurable (fun x : ℝ => x + c)) hB),
    withDensity_apply _ hB]
  exact (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight c).toMeasurableEquiv.measurableEmbedding f B

theorem edgeSeq_translate {U : Window} (γ c : ℝ) (h : Fld U) (n : ℕ) :
    (edgeSeq γ (chg γ (translatedWindow U c) (fun z : ℂ => z + c) h) n).map
        (fun x : ℝ => x + c) = edgeSeq γ h n := by
  simp only [edgeSeq, edgeApp, edgeDens_translate]
  exact density_translate c (fun x => ENNReal.ofReal
    (((2 ^ n : ℕ) : ℝ)⁻¹ * ∫ s in (((2 ^ n : ℕ) : ℝ))..(2 * ((2 ^ n : ℕ) : ℝ)),
      edgeDens γ h s x))

theorem edgeLen_translate {U : Window} (γ c : ℝ) (h : Fld U)
    {I : Set ℝ} (hI : IsOpen I) :
    (edgeLen γ ((fun x : ℝ => x + c) ⁻¹' I)
      (chg γ (translatedWindow U c) (fun z : ℂ => z + c) h)).map
        (fun x : ℝ => x + c) = edgeLen γ I h := by
  let e := Homeomorph.addRight c
  let k := chg γ (translatedWindow U c) (fun z : ℂ => z + c) h
  have he (n : ℕ) : (edgeSeq γ k n).map e = edgeSeq γ h n := edgeSeq_translate γ c h n
  have hi : IsOpen (e ⁻¹' I) := hI.preimage e.continuous
  have fw {μ : Measure ℝ} (H : Vg (e ⁻¹' I) (edgeSeq γ k) μ) :
      Vg I (edgeSeq γ h) (μ.map e) := by
    have H' := vague_homeomorph H e
    simpa only [preimage_preimage, Function.comp_def, e.apply_symm_apply,
      preimage_id', he] using H'
  have bw {μ : Measure ℝ} (H : Vg I (edgeSeq γ h) μ) :
      Vg (e ⁻¹' I) (edgeSeq γ k) (μ.map e.symm) := by
    have H' := vague_homeomorph H e.symm
    have hh (n : ℕ) : (edgeSeq γ h n).map e.symm = edgeSeq γ k n := by
      rw [← he, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
      simp
    simpa only [Homeomorph.symm_symm, hh] using H'
  by_cases H : ∃ μ, Vg I (edgeSeq γ h) μ
  · have hk := edgeLen_spec (bw H.choose_spec)
    exact (fw hk).unique hI (edgeLen_spec H.choose_spec)
  · have Hk : ¬ ∃ μ, Vg (e ⁻¹' I) (edgeSeq γ k) μ :=
      fun Hk => H ⟨_, fw Hk.choose_spec⟩
    change (edgeLen γ (e ⁻¹' I) k).map e = edgeLen γ I h
    simp only [edgeLen, show ¬ ∃ μ, QuantumZipper.IsVagueLimitOnR I (edgeSeq γ h) μ from H,
      show ¬ ∃ μ, QuantumZipper.IsVagueLimitOnR (e ⁻¹' I) (edgeSeq γ k) μ from Hk,
      dite_false, Measure.map_zero]

end CriticalFK.P612
