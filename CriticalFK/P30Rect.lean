import CriticalFK.P30EL
import CriticalFK.P30Flow
import CriticalFK.P30Scale
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! P30: bounds of extremal length from a parallel family of straight paths and from the constant
density; the extremal length of a rectangle. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

/-- The straight path from `p` with the displacement `v`. -/
def seg (p v : ℂ) : Curve ℂ := ⟨fun t => p + (t : ℝ) • v, by fun_prop⟩

/-- The arclength integral along a straight path. -/
theorem lineIntegral_seg (p : ℂ) {v : ℂ} (hv : v ≠ 0) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    lineIntegral ρ (seg p v) = ‖v‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1, ρ (p + t • v) := by
  let g : ℝ → ℂ := fun t => p + t • v
  have hg : Measurable g := by fun_prop
  have hgi : Function.Injective g := fun a b h => by
    have : (a - b) • v = 0 := by rw [sub_smul]; exact sub_eq_zero.2 (add_left_cancel h)
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv)
  have hd : ∀ a b : ℝ, dist (g a) (g b) = ‖v‖ * dist a b := fun a b => by
    rw [dist_eq_norm, Real.dist_eq]
    have : g a - g b = (a - b) • v := by simp only [g]; rw [sub_smul]; ring
    rw [this, norm_smul, Real.norm_eq_abs, mul_comm]
  have hL : LocSim g (Icc (0 : ℝ) 1) fun _ => ‖v‖₊ := by
    intro x _
    refine ⟨nnnorm_pos.2 hv, fun K hK => ⟨1, one_pos, fun a _ b _ => ?_, fun a _ => ?_⟩⟩
    · rw [hd, coe_nnnorm]
      have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK.le
      have h2 : 0 ≤ ‖v‖ * dist a b := by positivity
      constructor <;> nlinarith
    · exact ⟨le_mul_of_one_le_left zero_le hK.le, le_mul_of_one_le_left zero_le hK.le⟩
  have h1 := lintegral_hausdorff_image hg (measurable_const (a := ‖v‖₊))
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) hgi.injOn
    (fun E _ hE => hE.image_of_measurable_injOn hg hgi.injOn) hL hρ
  rw [hausdorffMeasure_real, lintegral_mul_const (f := fun x => ρ (g x)) _ (hρ.comp hg)] at h1
  rw [lineIntegral_eq _ hρ, mul_comm]
  refine Eq.trans ?_ h1
  have him : g '' Icc 0 1 = range (seg p v) := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
  have hm : MeasurableSet (g '' Icc 0 1) := by
    rw [him]; exact (isCompact_range (seg p v).continuous).isClosed.measurableSet
  rw [← lintegral_indicator hm]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ g '' Icc 0 1
  · rw [indicator_of_mem hz]
    obtain ⟨t, ht, rfl⟩ := hz
    have : (seg p v) ⁻¹' {g t} = {(⟨t, ht⟩ : Time)} := by
      ext s; simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h; exact Subtype.ext (hgi h)
      · rintro rfl; rfl
    simp [S15.multiplicity, this]
  · rw [indicator_of_notMem hz]
    have : (seg p v) ⁻¹' {z} = ∅ := by
      ext s; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; exact hz (him ▸ ⟨s, h⟩)
    simp [S15.multiplicity, this]

/-- The oriented area of the parallelogram of `u` and `v`. -/
def crs (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Integration over a parallelogram. -/
theorem lintegral_parallelogram (p u v : ℂ) (h : crs u v ≠ 0) (F : ℂ → ℝ≥0∞)
    (hF : Measurable F) :
    ENNReal.ofReal |crs u v| * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1,
      F (p + s • u + t • v) ≤ ∫⁻ z, F z := by
  let L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight u + Complex.imCLM.smulRight v
  have hL : ∀ z, L z = z.re • u + z.im • v := fun z => rfl
  have hdet : L.det = crs u v := by
    have : (L : ℂ →ₗ[ℝ] ℂ).det = crs u v := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hL, crs]
      ring
    exact this
  have hinj : Function.Injective fun z => p + L z := fun a b e => by
    have h1 := add_left_cancel e
    rw [hL, hL] at h1
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    simp at e1 e2
    have a1 : (a.re - b.re) * crs u v = 0 := by rw [crs]; linear_combination v.im * e1 - v.re * e2
    have a2 : (a.im - b.im) * crs u v = 0 := by rw [crs]; linear_combination u.re * e2 - u.im * e1
    exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 a1).resolve_right h))
      (sub_eq_zero.1 ((mul_eq_zero.1 a2).resolve_right h))
  have hS : MeasurableSet (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    (Complex.measurable_re measurableSet_Icc).inter (Complex.measurable_im measurableSet_Icc)
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f := fun z => p + L z) (f' := fun _ => L)
    (fun z _ => (L.hasFDerivAt.const_add p).hasFDerivWithinAt) hinj.injOn F
  rw [hdet] at h1
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral ((fun z => p + L z) ''
    (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)) F)
  have hG : Measurable fun z => F (p + L z) := hF.comp (by fun_prop)
  rw [h1, lintegral_const_mul _ hG]
  congr 1
  have h2 := Complex.volume_preserving_equiv_real_prod.symm
  have h3 : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =
      Complex.measurableEquivRealProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := rfl
  have h4 := (h2.setLIntegral_comp_preimage hS hG)
  rw [← h4]
  have h5 : Complex.measurableEquivRealProd.symm ⁻¹' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) =
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [mem_preimage, Complex.mem_reProdIm, mem_prod]
    exact Iff.rfl
  rw [h5, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun a => F (p + L (Complex.measurableEquivRealProd.symm a)))
      (hG.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun s => lintegral_congr fun t => ?_
  rw [hL]
  simp [Complex.measurableEquivRealProd_symm_apply, add_assoc]

/-- **Upper bound**: straight parallel paths which fill a parallelogram. -/
theorem extremalLength_le_parallelogram {Γ : Set (Curve ℂ)} (p u v : ℂ) (h : crs u v ≠ 0)
    (hΓ : ∀ s ∈ Ioo (0 : ℝ) 1, seg (p + s • u) v ∈ Γ) :
    extremalLength volume Γ ≤ ENNReal.ofReal (‖v‖ ^ 2 / |crs u v|) := by
  have hv : v ≠ 0 := by rintro rfl; simp [crs] at h
  have hc : 0 < |crs u v| := abs_pos.2 h
  refine extremalLength_le fun ρ hρ => ?_
  set L := ⨅ γ ∈ Γ, lineIntegral ρ γ
  let G : ℝ → ℝ → ℝ≥0∞ := fun s t => ρ (p + s • u + t • v)
  have h1 : L ≤ ‖v‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, G s t := by
    have hG : Measurable fun s => ∫⁻ t in Icc (0 : ℝ) 1, G s t :=
      Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => ρ (p + q.1 • u + q.2 • v))
        (hρ.1.comp (by fun_prop))
    calc L = ∫⁻ _s in Icc (0 : ℝ) 1, L := by simp
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖v‖ₑ * ∫⁻ t in Icc (0 : ℝ) 1, G s t := by
        have hae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), s ∈ Ioo (0 : ℝ) 1 := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          exact ae_restrict_mem measurableSet_Ioo
        refine lintegral_mono_ae (hae.mono fun s hs => ?_)
        rw [← lineIntegral_seg _ hv hρ.1]
        exact iInf₂_le _ (hΓ s hs)
      _ = _ := lintegral_const_mul _ hG
  have h2 : (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, G s t) ^ 2 ≤
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, G s t ^ 2 := by
    have jensen : ∀ f : ℝ → ℝ≥0∞, Measurable f →
        (∫⁻ t in Icc (0 : ℝ) 1, f t) ^ 2 ≤ ∫⁻ t in Icc (0 : ℝ) 1, f t ^ 2 := fun f hf => by
      have := cauchy_schwarz (volume.restrict (Icc (0 : ℝ) 1)) hf (measurable_const (a := 1))
      simpa [energy] using this
    refine (jensen _ (Measurable.lintegral_prod_right'
      (f := fun q : ℝ × ℝ => ρ (p + q.1 • u + q.2 • v)) (hρ.1.comp (by fun_prop)))).trans ?_
    exact lintegral_mono fun s => jensen _ (hρ.1.comp (by fun_prop))
  have h3 := lintegral_parallelogram p u v h (fun z => ρ z ^ 2) (hρ.1.pow_const 2)
  calc L ^ 2 ≤ (‖v‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, G s t) ^ 2 := by gcongr
    _ ≤ ‖v‖ₑ ^ 2 * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, G s t ^ 2 := by
      rw [mul_pow]; gcongr
    _ = ENNReal.ofReal (‖v‖ ^ 2 / |crs u v|) * (ENNReal.ofReal |crs u v| *
          ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ t in Icc (0 : ℝ) 1, G s t ^ 2) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hc.ne',
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
    _ ≤ _ := by gcongr; exact h3

/-- **Lower bound**: the constant density on `U`. -/
theorem le_extremalLength_const {Γ : Set (Curve ℂ)} {U : Set ℂ} (hU : MeasurableSet U)
    (hΓ : ∀ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U) {ℓ : ℝ≥0∞}
    (hℓ : ∀ γ ∈ Γ, ℓ ≤ edist (γ ⟨1, by norm_num⟩) (γ ⟨0, by norm_num⟩)) {E : ℝ≥0∞} (hE : E ≠ 0)
    (hE' : E ≠ ∞) (hv : volume U ≤ E) (hd : ∃ ρ, AdmissibleDensity (volume : Measure ℂ) ρ) :
    ℓ ^ 2 / E ≤ extremalLength volume Γ := by
  refine le_extremalLength hd (ρ := U.indicator fun _ => 1) (measurable_const.indicator hU) hE hE'
    ?_ fun γ hγ => ?_
  · have h1 : ∀ x, (U.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ 2 = U.indicator (fun _ => 1) x :=
      fun x => by by_cases hx : x ∈ U <;> simp [hx]
    simp only [energy, h1]
    rw [lintegral_indicator hU]; simpa using hv
  · rw [lineIntegral_congr_on (σ := fun _ => 1) (arcMeasure_compl_of_open_part γ (hΓ γ hγ))
      fun x hx => indicator_of_mem hx _, lineIntegral, lintegral_one, arcMeasure_univ_eq]
    exact (hℓ γ hγ).trans (eVariationOn.edist_le γ (mem_univ _) (mem_univ _))

end CriticalFK.P30
