import CriticalFK.P201AreaHalf

/-! P201: the two kinds of cells of a two-valued layer with symmetric offsets have in expectation
half of the area each. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical ENNReal

namespace CriticalFK.P201
open AreaHalf

variable {V : Window}

theorem ar_lt (hV : Bornology.IsBounded (points V)) (E : Set ℝ) (a : Layer) : ar V E a < ∞ :=
  (ar_le E a).trans_lt hV.measure_lt_top

/-- The integral of the mean, and the areas, for a layer with two labels. -/
theorem mean_ar (hV : Bornology.IsBounded (points V)) {ℓ g : ℝ} (hg : 0 < g) {a : Layer} (hr : Reg V a)
    (hl : ∀ n, idx (off V a) n → a.label n ∈ ({ℓ - g, ℓ + g} : Set ℝ)) :
    ∫ z in (V : Set ℂ), clip (|ℓ| + g) (layerMean V a z) =
        (ℓ + g) * (ar V {ℓ + g} a).toReal + (ℓ - g) * (ar V {ℓ - g} a).toReal ∧
      ar V {ℓ + g} a + ar V {ℓ - g} a = volume (V : Set ℂ) := by
  set P : ℝ → Set ℂ := fun s => {z | z ∈ off V a ∧ a.label (ix (off V a) z) ∈ ({s} : Set ℝ)}
  have hm : ∀ s, MeasurableSet (P s) := fun s =>
    measurable_prodMk_left (x := ()) (ar_set_meas (X := Unit) (W := fun _ => V) (A := fun _ => a)
      (measurableSet_singleton s) measurable_const measurable_const)
  have hd : Disjoint (P (ℓ + g)) (P (ℓ - g)) := by
    rw [disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    have : ℓ + g = ℓ - g := h1.symm.trans h2
    linarith
  have hc : ∀ z ∈ off V a, z ∈ P (ℓ + g) ∨ z ∈ P (ℓ - g) := fun z hz =>
    (hl _ (ix_spec hz).1).symm.imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  have hlab : ∀ s ∈ ({ℓ - g, ℓ + g} : Set ℝ), |s| ≤ |ℓ| + g := by
    rintro s (rfl | rfl)
    · exact (abs_sub _ _).trans (by rw [abs_of_pos hg])
    · exact (abs_add_le _ _).trans (by rw [abs_of_pos hg])
  have hfin : ∀ s, volume (P s) ≠ ∞ := fun s => (ar_lt hV {s} a).ne
  constructor
  · have e1 : ∀ z, (V : Set ℂ).indicator (fun z => clip (|ℓ| + g) (layerMean V a z)) z =
        (P (ℓ + g)).indicator (fun _ => ℓ + g) z + (P (ℓ - g)).indicator (fun _ => ℓ - g) z := by
      intro z
      by_cases hz : z ∈ off V a
      · rw [indicator_of_mem (off_le _ _ hz : z ∈ (V : Set ℂ)), layerMean_eq, ite_eq_left hz]
        rcases hc z hz with h1 | h1
        · rw [indicator_of_mem h1, indicator_of_notMem (disjoint_left.1 hd h1), add_zero,
            show a.label (ix (off V a) z) = ℓ + g from h1.2, clip_eq (hlab _ (Or.inr rfl))]
        · rw [indicator_of_mem h1, indicator_of_notMem (disjoint_right.1 hd h1), zero_add,
            show a.label (ix (off V a) z) = ℓ - g from h1.2, clip_eq (hlab _ (Or.inl rfl))]
      · rw [indicator_of_notMem (fun h : z ∈ P (ℓ + g) => hz h.1),
          indicator_of_notMem (fun h : z ∈ P (ℓ - g) => hz h.1), add_zero]
        have h0 : clip (|ℓ| + g) (0 : ℝ) = 0 := clip_eq (by rw [abs_zero]; positivity)
        by_cases hzV : z ∈ (V : Set ℂ)
        · rw [indicator_of_mem hzV, layerMean_eq, ite_eq_right hz, h0]
        · rw [indicator_of_notMem hzV]
    rw [← integral_indicator V.isOpen.measurableSet]
    simp only [e1]
    have i1 : ∀ s : ℝ, Integrable ((P s).indicator fun _ => s) := fun s =>
      (integrable_indicator_iff (hm s)).2 (integrableOn_const (hfin s))
    rw [integral_add (i1 _) (i1 _), integral_indicator (hm _), integral_indicator (hm _),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (volume.real _)]
    rfl
  · show volume (P (ℓ + g)) + volume (P (ℓ - g)) = _
    rw [← measure_union hd (hm _)]
    refine le_antisymm (measure_mono ?_) ?_
    · rintro z (h | h) <;> exact off_le _ _ h.1
    · have h1 : (V : Set ℂ) ⊆ (P (ℓ + g) ∪ P (ℓ - g)) ∪ (a.trace ∩ points V) := by
        intro z hz
        by_cases h : z ∈ a.trace
        · exact Or.inr ⟨h, hz⟩
        · exact Or.inl (hc z ⟨hz, h⟩)
      refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
      rw [hr.2.2.1, add_zero]

/-- **Half of the area.** -/
theorem half_area (hV : Bornology.IsBounded (points V)) {ℓ g : ℝ} (hg : 0 < g) {F : Fld V → Layer}
    (hF : IsRev V (gffLaw V fun _ => ℓ) {ℓ - g, ℓ + g} F)
    (hP : IsProbabilityMeasure (gffLaw V fun _ => ℓ)) :
    2 * ∫⁻ T, ar V {ℓ + g} (F T) ∂gffLaw V (fun _ => ℓ) = volume (V : Set ℂ) ∧
      2 * ∫⁻ T, ar V {ℓ - g} (F T) ∂gffLaw V (fun _ => ℓ) = volume (V : Set ℂ) := by
  set P := gffLaw V (fun _ => ℓ)
  set B := |ℓ| + g with hBd
  have hB : 0 ≤ B := by positivity
  have hS : ∀ s ∈ ({ℓ - g, ℓ + g} : Set ℝ), |s| ≤ B := by
    rintro s (rfl | rfl)
    · exact (abs_sub _ _).trans (by rw [abs_of_pos hg])
    · exact (abs_add_le _ _).trans (by rw [abs_of_pos hg])
  have hfin : volume (V : Set ℂ) ≠ ∞ := hV.measure_lt_top.ne
  obtain ⟨χ, h⟩ := exists_cut V
  let φ : ℕ → Test V := fun j => ⟨χ j, h.smooth j,
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hV.subset (h.supp j)), h.supp j⟩
  have hi : Integrable ((V : Set ℂ).indicator fun _ => B) :=
    (integrable_indicator_iff V.isOpen.measurableSet).2 (integrableOn_const hfin)
  -- limits along the cutoffs
  have lim : ∀ f : ℂ → ℝ, Measurable f → (∀ z, |f z| ≤ B) →
      Tendsto (fun j => ∫ z, f z * φ j z) atTop (𝓝 (∫ z in (V : Set ℂ), f z)) := by
    intro f hf hfB
    rw [← integral_indicator V.isOpen.measurableSet]
    refine tendsto_integral_of_dominated_convergence _
      (fun j => (hf.mul (φ j).continuous.measurable).aestronglyMeasurable) hi
      (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · show ‖f z * χ j z‖ ≤ _
      by_cases hz : z ∈ (V : Set ℂ)
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg j z)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (h.le_one j z)).trans (hfB z)
      · rw [indicator_of_notMem hz, cut_off h j hz]; simp
    · refine tendsto_const_nhds.congr' ?_
      by_cases hz : z ∈ (V : Set ℂ)
      · filter_upwards [h.event z hz] with j hj
        show _ = f z * χ j z
        rw [indicator_of_mem hz, hj, mul_one]
      · filter_upwards with j
        show _ = f z * χ j z
        rw [indicator_of_notMem hz, cut_off h j hz, mul_zero]
  have mlm : ∀ a : Layer, Measurable fun z => clip B (layerMean V a z) := fun a =>
    clip_meas.comp (meas_lm measurable_const measurable_const measurable_id)
  have mjt : Measurable fun q : Fld V × ℂ => clip B (layerMean V (F q.1) q.2) :=
    clip_meas.comp (meas_lm measurable_const (hF.meas.comp measurable_fst) measurable_snd)
  have h1 : Tendsto (fun j => ∫ T, (∫ z, clip B (layerMean V (F T) z) * φ j z) ∂P) atTop
      (𝓝 (∫ T, (∫ z in (V : Set ℂ), clip B (layerMean V (F T) z)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∫ z, (V : Set ℂ).indicator (fun _ => B) z)
      (fun j => (meas_int mjt (φ j)).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun T => ?_) (ae_of_all _ fun T => lim _ (mlm _) fun z => clip_abs hB _)
    refine norm_integral_le_of_norm_le (f := fun z => clip B (layerMean V (F T) z) * φ j z) hi
      (ae_of_all _ fun z => ?_)
    show ‖_ * χ j z‖ ≤ _
    by_cases hz : z ∈ (V : Set ℂ)
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg j z)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.le_one j z)).trans (clip_abs hB _)
    · rw [indicator_of_notMem hz, cut_off h j hz]; simp
  have h2 : Tendsto (fun j => ℓ * ∫ z, φ j z) atTop (𝓝 (ℓ * volume.real (V : Set ℂ))) := by
    have h3 := lim (fun _ => ℓ) measurable_const fun _ => by rw [hBd]; linarith
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h3
    exact h3.congr fun j => integral_const_mul _ _
  have h3 : ∫ T, (∫ z in (V : Set ℂ), clip B (layerMean V (F T) z)) ∂P = ℓ * volume.real (V : Set ℂ) :=
    tendsto_nhds_unique h1 (h2.congr fun j => (mean_id hV hB hS hF hP (φ j)).symm)
  set p : ℝ → Fld V → ℝ := fun s T => (ar V {s} (F T)).toReal
  have mp : ∀ s, Measurable fun T => ar V {s} (F T) := fun s =>
    meas_ar (measurableSet_singleton s) measurable_const hF.meas
  have ip : ∀ s, Integrable (p s) P := fun s =>
    Integrable.of_bound (mp s).ennreal_toReal.aestronglyMeasurable (volume (V : Set ℂ)).toReal
      (ae_of_all _ fun T => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hfin (ar_le _ _))
  have hsum : ∀ᵐ T ∂P, p (ℓ + g) T + p (ℓ - g) T = volume.real (V : Set ℂ) := by
    filter_upwards [hF.reg, hF.lab] with T h4 h5
    have := (mean_ar hV hg h4 h5).2
    show (ar _ _ _).toReal + (ar _ _ _).toReal = _
    rw [← ENNReal.toReal_add (ar_lt hV _ _).ne (ar_lt hV _ _).ne, this]; rfl
  have e1 : (ℓ + g) * ∫ T, p (ℓ + g) T ∂P + (ℓ - g) * ∫ T, p (ℓ - g) T ∂P = ℓ * volume.real (V : Set ℂ) := by
    rw [← h3, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((ip _).const_mul _) ((ip _).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hF.reg, hF.lab] with T h4 h5
    exact (mean_ar hV hg h4 h5).1.symm
  have e2 : ∫ T, p (ℓ + g) T ∂P + ∫ T, p (ℓ - g) T ∂P = volume.real (V : Set ℂ) := by
    rw [← integral_add (ip _) (ip _), integral_congr_ae hsum]; simp
  have e3 : ∫ T, p (ℓ + g) T ∂P = ∫ T, p (ℓ - g) T ∂P := by
    have : g * (∫ T, p (ℓ + g) T ∂P - ∫ T, p (ℓ - g) T ∂P) = 0 := by
      rw [← e2] at e1; linarith
    have := (mul_eq_zero.1 this).resolve_left hg.ne'
    linarith
  have key : ∀ s, 2 * ∫ T, p s T ∂P = volume.real (V : Set ℂ) →
      2 * ∫⁻ T, ar V {s} (F T) ∂P = volume (V : Set ℂ) := by
    intro s hs
    have h4 : ∫⁻ T, ar V {s} (F T) ∂P = ENNReal.ofReal (∫ T, p s T ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (ip s) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      exact lintegral_congr fun T => (ENNReal.ofReal_toReal (ar_lt hV _ _).ne).symm
    rw [h4, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two, hs]
    exact ENNReal.ofReal_toReal hfin
  exact ⟨key _ (by linarith), key _ (by linarith)⟩

end CriticalFK.P201
