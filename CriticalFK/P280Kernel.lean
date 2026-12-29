import CriticalFK.S41DefsLaws
import Mathlib.Probability.Kernel.CondDistrib

/-! P280, 5: a measure on a standard Borel space whose image under a pair of numbers has a finite density on the quadrant is an integral of
finite measures with prescribed values of the pair (`IsLengthKernel`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41

theorem measurableSet_quadrant : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

theorem exists_kernel {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] {M : Measure X} {ℓ : X → ℝ × ℝ}
    (hℓ : Measurable ℓ) {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n) (hfin : ∀ᵐ p ∂volume.restrict quadrant, n p < ⊤)
    (h : M.map ℓ = (volume.restrict quadrant).withDensity n) : ∃ K, IsLengthKernel M ℓ K := by
  have hs : SigmaFinite (M.map ℓ) := by rw [h]; exact SigmaFinite.withDensity_of_ne_top (hfin.mono fun p hp => hp.ne)
  obtain ⟨w, hw0, hwm, hwi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (M.map ℓ) one_ne_zero
  let u : ℝ × ℝ → ℝ≥0∞ := fun p => (w p : ℝ≥0∞)
  have hu : Measurable u := hwm.coe_nnreal_ennreal
  have hu0 : ∀ p, u p ≠ 0 := fun p => by simpa [u] using (hw0 p).ne'
  have hut : ∀ p, u p ≠ ⊤ := fun p => ENNReal.coe_ne_top
  set M' := M.withDensity fun x => u (ℓ x) with hM'
  have hf : IsFiniteMeasure M' := isFiniteMeasure_withDensity (by
    rw [← lintegral_map hu hℓ]; exact (hwi.trans ENNReal.one_lt_top).ne)
  -- the law of the pair under the finite measure
  have hlaw : M'.map ℓ = (volume.restrict quadrant).withDensity (n * u) := by
    rw [withDensity_mul _ hn hu, ← h]
    ext A hA
    rw [Measure.map_apply hℓ hA, hM', withDensity_apply _ (hℓ hA), withDensity_apply _ hA, setLIntegral_map hA hu hℓ]
  let κ := condDistrib (id : X → X) ℓ M'
  have hc : (M'.map ℓ) ⊗ₘ κ = M'.map fun x => (ℓ x, x) := compProd_map_condDistrib hℓ.aemeasurable measurable_id.aemeasurable
  have hint : ∀ F : (ℝ × ℝ) × X → ℝ≥0∞, Measurable F → ∫⁻ x, F (ℓ x, x) ∂M' = ∫⁻ p, ∫⁻ x, F (p, x) ∂κ p ∂M'.map ℓ := fun F hF => by
    have hp : Measurable fun x : X => (ℓ x, x) := hℓ.prodMk measurable_id
    rw [← lintegral_map (f := F) hF hp, ← hc, Measure.lintegral_compProd hF]
  have hconc : ∀ᵐ p ∂M'.map ℓ, ∀ᵐ x ∂κ p, ℓ x = p := by
    have hD : MeasurableSet {q : (ℝ × ℝ) × X | ℓ q.2 ≠ q.1} :=
      (measurableSet_eq_fun (hℓ.comp measurable_snd) measurable_fst).compl
    have h1 := hint ({q : (ℝ × ℝ) × X | ℓ q.2 ≠ q.1}.indicator (1 : (ℝ × ℝ) × X → ℝ≥0∞)) (measurable_one.indicator hD)
    have h2 : ∫⁻ x, ({q : (ℝ × ℝ) × X | ℓ q.2 ≠ q.1}.indicator (1 : (ℝ × ℝ) × X → ℝ≥0∞)) (ℓ x, x) ∂M' = 0 := by simp
    rw [h2, eq_comm, lintegral_eq_zero_iff ((measurable_one.indicator hD).lintegral_kernel_prod_right')] at h1
    filter_upwards [h1] with p hp
    have hp' : ∫⁻ x, ({x : X | ℓ x ≠ p}.indicator (1 : X → ℝ≥0∞)) x ∂κ p = 0 := hp
    have hB : MeasurableSet {x : X | ℓ x ≠ p} := (measurableSet_eq_fun hℓ measurable_const).compl
    rw [lintegral_indicator_one hB] at hp'
    exact ae_iff.2 hp'
  refine ⟨fun p => n p • κ p, ?_, ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hn.mul (Kernel.measurable_coe κ hA)
  · have h3 : ∀ᵐ p ∂volume.restrict quadrant, n p ≠ 0 → ∀ᵐ x ∂κ p, ℓ x = p := by
      rw [hlaw, ae_withDensity_iff (hn.mul hu)] at hconc
      exact hconc.mono fun p hp h0 => hp (mul_ne_zero h0 (hu0 p))
    filter_upwards [hfin, h3] with p h4 h5
    refine ⟨Measure.smul_finite _ h4.ne, ?_⟩
    by_cases h0 : n p = 0
    · rw [h0, zero_smul]; simp
    · exact Measure.ae_smul_measure (h5 h0) _
  · have hK : Measurable fun p => n p • κ p := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      exact hn.mul (Kernel.measurable_coe κ hA)
    ext A hA
    rw [Measure.bind_apply hA hK.aemeasurable]
    have mF : Measurable fun q : (ℝ × ℝ) × X => (u q.1)⁻¹ * A.indicator (1 : X → ℝ≥0∞) q.2 :=
      (hu.comp measurable_fst).inv.mul ((measurable_one.indicator hA).comp measurable_snd)
    have h1 := hint _ mF
    have e1 : ∫⁻ x, (u (ℓ x))⁻¹ * A.indicator (1 : X → ℝ≥0∞) x ∂M' = M A := by
      have g1 : Measurable fun x => u (ℓ x) := hu.comp hℓ
      have g2 : Measurable fun x => (u (ℓ x))⁻¹ * A.indicator (1 : X → ℝ≥0∞) x := g1.inv.mul (measurable_one.indicator hA)
      rw [hM', lintegral_withDensity_eq_lintegral_mul _ g1 g2,
        ← lintegral_indicator_one hA]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (hu0 _) (hut _), one_mul]
    rw [← e1, h1, hlaw]
    have m2 : Measurable fun p => ∫⁻ x, (u p)⁻¹ * A.indicator (1 : X → ℝ≥0∞) x ∂κ p := mF.lintegral_kernel_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ (hn.mul hu) m2]
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply, Measure.smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA, mul_assoc, ← mul_assoc (u p),
      ENNReal.mul_inv_cancel (hu0 _) (hut _), one_mul]

end CriticalFK.P280
