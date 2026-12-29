import CriticalFK.P191Couple
import CriticalFK.P192Push
import CriticalFK.S09DefsCouplings

/-! P494, general part: a measure below both marginals which misses little mass gives a coupling; new coordinates are
attached by conditional laws; the minimum of two densities; a property is pushed forward without measurability. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494

variable {E F X Y Z : Type} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem map_mass {μ : Measure E} {f : E → F} (hf : Measurable f) : μ.map f univ = μ univ := by
  rw [Measure.map_apply hf .univ, preimage_univ]

/-- A measure below both marginals, bad on a set of mass `≤ e₁`, which misses mass `≤ e₂`, is completed to a coupling. -/
theorem coupled_of_sub {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : E → F → Prop}
    {R : Measure (E × F)} {ε : ℝ} (h1 : R.map Prod.fst ≤ μ) (h2 : R.map Prod.snd ≤ ν) {e₁ e₂ : ℝ≥0∞}
    (h3 : R {z | ¬ p z.1 z.2} ≤ e₁) (h4 : 1 ≤ R univ + e₂) (h5 : e₁ + e₂ ≤ ENNReal.ofReal ε) : P191.CoupledUpTo ε μ ν p := by
  have m1 : R univ ≤ 1 := by
    have := h1 univ
    rw [map_mass measurable_fst] at this
    exact this.trans_eq measure_univ
  have : IsFiniteMeasure R := ⟨m1.trans_lt ENNReal.one_lt_top⟩
  have f1 : IsFiniteMeasure (R.map Prod.fst) := inferInstance
  have f2 : IsFiniteMeasure (R.map Prod.snd) := inferInstance
  set μ' := μ - R.map Prod.fst with hμ'
  set ν' := ν - R.map Prod.snd with hν'
  have a1 : μ' + R.map Prod.fst = μ := Measure.sub_add_cancel_of_le h1
  have a2 : ν' + R.map Prod.snd = ν := Measure.sub_add_cancel_of_le h2
  set m := 1 - R univ with hm
  have b1 : μ' univ = m := by
    have := congrArg (fun x : Measure E => x univ) a1
    simp only [Measure.add_apply, measure_univ, map_mass measurable_fst] at this
    exact (ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) this.symm).symm
  have b2 : ν' univ = m := by
    have := congrArg (fun x : Measure F => x univ) a2
    simp only [Measure.add_apply, measure_univ, map_mass measurable_snd] at this
    exact (ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) this.symm).symm
  have mt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have : IsFiniteMeasure μ' := ⟨by rw [b1]; exact mt.lt_top⟩
  have : IsFiniteMeasure ν' := ⟨by rw [b2]; exact mt.lt_top⟩
  have me : m ≤ e₂ := tsub_le_iff_left.2 h4
  have c1 : m⁻¹ • ν' univ • μ' = μ' := by
    rw [b2, smul_smul]
    by_cases h0 : m = 0
    · rw [h0] at b1 ⊢
      rw [Measure.measure_univ_eq_zero.1 b1]; simp
    · rw [ENNReal.inv_mul_cancel h0 mt, one_smul]
  have c2 : m⁻¹ • μ' univ • ν' = ν' := by
    rw [b1, smul_smul]
    by_cases h0 : m = 0
    · rw [h0] at b2 ⊢
      rw [Measure.measure_univ_eq_zero.1 b2]; simp
    · rw [ENNReal.inv_mul_cancel h0 mt, one_smul]
  have d1 : (R + m⁻¹ • μ'.prod ν').map Prod.fst = μ := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, c1, add_comm, a1]
  have d2 : (R + m⁻¹ • μ'.prod ν').map Prod.snd = ν := by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod, c2, add_comm, a2]
  refine ⟨R + m⁻¹ • μ'.prod ν', ⟨?_⟩, d1, d2, ?_⟩
  · rw [← map_mass (f := Prod.fst) measurable_fst, d1, measure_univ]
  · refine le_trans ?_ h5
    rw [Measure.add_apply]
    refine add_le_add h3 ((measure_mono (subset_univ _)).trans (le_trans ?_ me))
    rw [Measure.smul_apply, ← univ_prod_univ, Measure.prod_prod, b1, b2, smul_eq_mul]
    by_cases h0 : m = 0
    · simp [h0]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 mt, one_mul]

/-- The same for finite measures which are normalized. -/
theorem coupled_normalized {μ : Measure E} {ν : Measure F} {p : E → F → Prop} {R : Measure (E × F)} {ε : ℝ}
    (h1 : R.map Prod.fst ≤ μ) (h2 : R.map Prod.snd ≤ ν) (hμ : μ univ ≠ ⊤) (hν : ν univ ≠ ⊤) (hμ0 : μ univ ≠ 0) (hν0 : ν univ ≠ 0)
    {e : ℝ≥0∞} (h3 : R {z | ¬ p z.1 z.2} ≤ e) (h4 : μ univ ≤ R univ + e) (h5 : ν univ ≤ R univ + e)
    (h6 : 2 * e ≤ ENNReal.ofReal ε * ν univ) : P191.CoupledUpTo ε (S09.normalizedFinite μ) (S09.normalizedFinite ν) p := by
  set t := max (μ univ) (ν univ) with ht
  have t0 : t ≠ 0 := fun h => hν0 (le_zero_iff.1 (h ▸ le_max_right _ _))
  have tt : t ≠ ⊤ := by rw [ht]; exact (max_lt hμ.lt_top hν.lt_top).ne
  have p1 : IsProbabilityMeasure (S09.normalizedFinite μ) := ⟨by simp [S09.normalizedFinite, ENNReal.inv_mul_cancel hμ0 hμ]⟩
  have p2 : IsProbabilityMeasure (S09.normalizedFinite ν) := ⟨by simp [S09.normalizedFinite, ENNReal.inv_mul_cancel hν0 hν]⟩
  have key : 2 * (t⁻¹ * e) ≤ ENNReal.ofReal ε := by
    calc 2 * (t⁻¹ * e) = t⁻¹ * (2 * e) := by ring
      _ ≤ t⁻¹ * (ENNReal.ofReal ε * t) := mul_le_mul_right (h6.trans (mul_le_mul_right (le_max_right _ _) _)) _
      _ = ENNReal.ofReal ε := by rw [mul_left_comm, ENNReal.inv_mul_cancel t0 tt, mul_one]
  refine coupled_of_sub (R := t⁻¹ • R) (e₁ := t⁻¹ * e) (e₂ := t⁻¹ * e) ?_ ?_ ?_ ?_ (by rw [← two_mul]; exact key)
  · rw [Measure.map_smul _ measurable_fst.aemeasurable]
    intro A
    simp only [S09.normalizedFinite, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 (le_max_left _ _)) (h1 A)
  · rw [Measure.map_smul _ measurable_snd.aemeasurable]
    intro A
    simp only [S09.normalizedFinite, Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 (le_max_right _ _)) (h2 A)
  · rw [Measure.smul_apply, smul_eq_mul]; exact mul_le_mul_right h3 _
  · rw [Measure.smul_apply, smul_eq_mul, ← mul_add, ← ENNReal.inv_mul_cancel t0 tt]
    exact mul_le_mul_right (max_le h4 h5) _

/-- **A new coordinate** is drawn from its conditional law under `M`, given a function of the old ones. -/
theorem attach [StandardBorelSpace Z] [Nonempty Z] {R : Measure X} [IsFiniteMeasure R] {f : X → Y} (hf : Measurable f) {M : Measure (Y × Z)}
    [IsFiniteMeasure M] (h : R.map f ≤ M.map Prod.fst) :
    ∃ R' : Measure (X × Z), IsFiniteMeasure R' ∧ R'.map Prod.fst = R ∧ R'.map (fun z => (f z.1, z.2)) ≤ M := by
  refine ⟨R ⊗ₘ (M.condKernel.comap f hf), inferInstance, Measure.fst_compProd _ _, ?_⟩
  have m1 : Measurable fun z : X × Z => (f z.1, z.2) := (hf.comp measurable_fst).prodMk measurable_snd
  have e : (R ⊗ₘ (M.condKernel.comap f hf)).map (fun z => (f z.1, z.2)) = (R.map f) ⊗ₘ M.condKernel := by
    ext A hA
    rw [Measure.map_apply m1 hA, Measure.compProd_apply (m1 hA), Measure.compProd_apply hA,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hf]
    rfl
  rw [e]
  refine Measure.le_iff.2 fun A hA => ?_
  conv_rhs => rw [← M.disintegrate M.condKernel]
  rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
  exact lintegral_mono' h le_rfl

/-- A property which holds on a big part of the source holds on a big part of the image. -/
theorem push_bad [StandardBorelSpace X] [MeasurableEq Y] {R : Measure X} [IsFiniteMeasure R] {f : X → Y} (hf : Measurable f)
    {p : Y → Prop} {N : Set X} (hN : MeasurableSet N) {e : ℝ≥0∞} (h : R N ≤ e) (hp : ∀ᵐ x ∂R, x ∉ N → p (f x)) :
    R.map f {y | ¬ p y} ≤ e := by
  have h1 : ∀ᵐ y ∂(R.restrict Nᶜ).map f, p y :=
    P192.ae_map_push hf ((ae_restrict_iff' hN.compl).2 hp)
  have e1 : R.map f = (R.restrict N).map f + (R.restrict Nᶜ).map f := by
    rw [← Measure.map_add _ _ hf, Measure.restrict_add_restrict_compl hN]
  rw [e1, Measure.add_apply, ae_iff.1 h1, add_zero]
  refine (measure_mono (subset_univ _)).trans ?_
  rw [map_mass hf, Measure.restrict_apply_univ]
  exact h

theorem map_mono' {μ ν : Measure E} (h : μ ≤ ν) {f : E → F} (hf : Measurable f) : μ.map f ≤ ν.map f := Measure.map_mono h hf

theorem map_withDensity_comp {μ : Measure E} {f : E → F} (hf : Measurable f) {g : F → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity fun x => g (f x)).map f = (μ.map f).withDensity g := by
  ext A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA, setLIntegral_map hA hg hf]

theorem withDensity_mono_measure' {μ ν : Measure E} (h : μ ≤ ν) (g : E → ℝ≥0∞) : μ.withDensity g ≤ ν.withDensity g := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono le_rfl h) le_rfl

/-- The mass of the smaller density. -/
theorem min_mass {Λ : Measure E} {g₁ g₂ : E → ℝ≥0∞} {η : ℝ≥0∞} (h : ∀ᵐ x ∂Λ, g₁ x ≤ g₂ x + η) :
    ∫⁻ x, g₁ x ∂Λ ≤ ∫⁻ x, min (g₁ x) (g₂ x) ∂Λ + η * Λ univ := by
  rw [← lintegral_const, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono_ae (h.mono fun x hx => ?_)
  rcases le_total (g₁ x) (g₂ x) with h1 | h1
  · rw [min_eq_left h1]; exact le_self_add
  · rw [min_eq_right h1]; exact hx

end CriticalFK.P494
