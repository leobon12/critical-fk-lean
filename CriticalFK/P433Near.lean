import CriticalFK.P433Geo
import MoT.S24N15AB

/-! P433, part J: two sequences of finite measures which agree up to a factor near 1 on sets which carry almost all of the mass have the same
weak limit; and the state in a dilated chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.For
open scoped ENNReal NNReal BoundedContinuousFunction Pointwise
namespace CriticalFK.P433
open S04 (DiskState StripField)

section near
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem le_near {m m' : Measure X} {U : Set X} (hU : MeasurableSet U) {c : ℝ≥0∞} (h : ∀ B ⊆ U, MeasurableSet B → m B ≤ c * m' B)
    (f : X →ᵇ ℝ≥0) : ∫⁻ x, f x ∂m ≤ c * ∫⁻ x, f x ∂m' + (nndist f 0 : ℝ≥0) * m Uᶜ := by
  have h1 : m ≤ c • m' + m.restrict Uᶜ := by
    refine Measure.le_iff.2 fun B hB => ?_
    calc m B = m (B ∩ U) + m (B ∩ Uᶜ) := by rw [← Set.sdiff_eq, measure_inter_add_sdiff _ hU]
      _ ≤ c * m' (B ∩ U) + m (B ∩ Uᶜ) := by gcongr; exact h _ inter_subset_right (hB.inter hU)
      _ ≤ c * m' B + m (B ∩ Uᶜ) := by gcongr; exact inter_subset_left
      _ = (c • m' + m.restrict Uᶜ) B := by rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
  calc ∫⁻ x, f x ∂m ≤ ∫⁻ x, f x ∂(c • m' + m.restrict Uᶜ) := lintegral_mono' h1 le_rfl
    _ = c * ∫⁻ x, f x ∂m' + ∫⁻ x in Uᶜ, f x ∂m := by rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := by
      gcongr
      calc ∫⁻ x in Uᶜ, (f x : ℝ≥0∞) ∂m ≤ ∫⁻ x in Uᶜ, ((nndist f 0 : ℝ≥0) : ℝ≥0∞) ∂m := lintegral_mono fun x =>
            ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f x)
        _ = _ := by rw [setLIntegral_const]

theorem weak_near {m m' : ℕ → FiniteMeasure X} {μ : FiniteMeasure X} (h : Tendsto m' atTop (𝓝 μ)) {U : ℕ → Set X}
    (hU : ∀ n, MeasurableSet (U n)) {c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 1))
    (h1 : ∀ n, ∀ B ⊆ U n, MeasurableSet B → (m n : Measure X) B ≤ c n * (m' n : Measure X) B)
    (h2 : ∀ n, ∀ B ⊆ U n, MeasurableSet B → (m' n : Measure X) B ≤ c n * (m n : Measure X) B)
    (t1 : Tendsto (fun n => (m n : Measure X) (U n)ᶜ) atTop (𝓝 0)) (t2 : Tendsto (fun n => (m' n : Measure X) (U n)ᶜ) atTop (𝓝 0)) :
    Tendsto m atTop (𝓝 μ) := by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at h ⊢
  intro f
  have hf : ∫⁻ x, f x ∂(μ : Measure X) ≠ ⊤ := (f.lintegral_lt_top_of_nnreal (μ : Measure X)).ne
  have e : ∀ a : ℕ → ℝ≥0∞, Tendsto a atTop (𝓝 0) → Tendsto (fun n => ((nndist f 0 : ℝ≥0) : ℝ≥0∞) * a n) atTop (𝓝 0) := fun a ha => by
    simpa using ENNReal.Tendsto.const_mul (a := ((nndist f 0 : ℝ≥0) : ℝ≥0∞)) ha (Or.inr ENNReal.coe_ne_top)
  have up : Tendsto (fun n => c n * ∫⁻ x, f x ∂(m' n : Measure X) + ((nndist f 0 : ℝ≥0) : ℝ≥0∞) * (m n : Measure X) (U n)ᶜ) atTop
      (𝓝 (∫⁻ x, f x ∂(μ : Measure X))) := by
    simpa using (ENNReal.Tendsto.mul hc (Or.inl one_ne_zero) (h f) (Or.inr ENNReal.one_ne_top)).add (e _ t1)
  have hci : Tendsto (fun n => (c n)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_inv.tendsto (1 : ℝ≥0∞)).comp hc
  have dn : Tendsto (fun n => (c n)⁻¹ * (∫⁻ x, f x ∂(m' n : Measure X) - ((nndist f 0 : ℝ≥0) : ℝ≥0∞) * (m' n : Measure X) (U n)ᶜ)) atTop
      (𝓝 (∫⁻ x, f x ∂(μ : Measure X))) := by
    simpa using ENNReal.Tendsto.mul hci (Or.inl one_ne_zero) (ENNReal.Tendsto.sub (h f) (e _ t2) (Or.inl hf)) (Or.inr ENNReal.one_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' dn up ?_ (Eventually.of_forall fun n => le_near (hU n) (h1 n) f)
  have hc1 : ∀ᶠ n in atTop, c n ≠ 0 ∧ c n ≠ ⊤ :=
    (hc.eventually_ne one_ne_zero).and (hc.eventually_ne ENNReal.one_ne_top)
  filter_upwards [hc1] with n hn
  have h3 := le_near (hU n) (h2 n) f
  calc _ ≤ (c n)⁻¹ * (c n * ∫⁻ x, f x ∂(m n : Measure X)) := by gcongr; exact tsub_le_iff_right.2 h3
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hn.1 hn.2, one_mul]

end near

/-! ## The state in a dilated chart -/

theorem med_div {μ : Measure ℝ} {r : ℝ} (hr : 0 < r) : med (μ.map fun x => x / r) = med μ / r := by
  have hm : Measurable fun x : ℝ => x / r := measurable_id.div_const r
  unfold med
  have e : {a | 0 < a ∧ (μ.map fun x => x / r) univ ≤ 2 * (μ.map fun x => x / r) (Icc (-a) a)} =
      (r⁻¹ : ℝ) • {a | 0 < a ∧ μ univ ≤ 2 * μ (Icc (-a) a)} := by
    ext a
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_pos.2 hr).ne', inv_inv, smul_eq_mul]
    simp only [mem_ofPred_eq]
    rw [Measure.map_apply hm MeasurableSet.univ, Measure.map_apply hm measurableSet_Icc, preimage_univ]
    have : (fun x => x / r) ⁻¹' Icc (-a) a = Icc (-(r * a)) (r * a) := by
      ext x
      simp only [mem_preimage, mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    rw [this]
    refine and_congr_left fun _ => ?_
    constructor
    · exact fun h => mul_pos hr h
    · exact fun h => pos_of_mul_pos_right h hr.le
  rw [e, Real.sInf_smul_of_nonneg (inv_pos.2 hr).le, smul_eq_mul, div_eq_inv_mul]

theorem GeoC_aff {γ p r : ℝ} (hr : 0 < r) (k : HField) {L : FiniteMeasure ℝ} (hd : Dif (L : Measure ℝ)) (A : FiniteMeasure ℂ) :
    GeoC γ p k L A = GeoC γ 0 (chg γ hWin (affChart r p) k) (L.map fun x => (x - p) / r) (A.map fun z => (z - p) / r) := by
  have m1 : Measurable fun x : ℝ => (x - p) / r := (measurable_id.sub_const p).div_const r
  have m0 : Measurable fun x : ℝ => x - p := measurable_id.sub_const p
  have m0' : Measurable fun x : ℝ => x - 0 := measurable_id.sub_const 0
  have md : Measurable fun x : ℝ => x / r := measurable_id.div_const r
  have mz : Measurable fun z : ℂ => (z - p) / r := (measurable_id.sub_const _).div_const _
  have hq := (hd.moved p).med_pos
  set q := med ((L.map fun x => x - p : FiniteMeasure ℝ) : Measure ℝ)
  have e1 : med (((L.map fun x => (x - p) / r).map fun x => x - 0 : FiniteMeasure ℝ) : Measure ℝ) = q / r := by
    rw [← med_div hr]
    congr 1
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, Measure.map_map m0' m1, Measure.map_map md m0]
    congr 1; funext x; simp
  have e2 : cen 0 (L.map fun x => (x - p) / r) = (0, Real.log q - Real.log r) := by
    unfold cen; rw [e1, Real.log_div hq.ne' hr.ne']
  have e3 : ∀ z : ℂ, dsk (0, Real.log q - Real.log r) ((z - p) / r) = dsk (p, Real.log q) z := fun z => by
    unfold dsk
    congr 2
    simp only [Complex.ofReal_zero, sub_zero]
    rw [neg_sub, Real.exp_sub, Real.exp_log hr, Real.exp_neg]
    push_cast
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    field_simp
  have mdsk : ∀ θ, Measurable (dsk θ) := fun θ => (continuous_dsk.comp (continuous_const.prodMk continuous_id)).measurable
  have mdskR : ∀ θ, Measurable (dskR θ) := fun θ => (continuous_dskR.comp (continuous_const.prodMk continuous_id)).measurable
  unfold GeoC
  rw [e2]
  unfold Geo cen
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show chg γ quantumStrip Complex.exp (chg γ hWin (affChart (Real.exp (Real.log q)) p) k) =
      chg γ quantumStrip Complex.exp (chg γ hWin (affChart (Real.exp (Real.log q - Real.log r)) 0) (chg γ hWin (affChart r p) k))
    rw [chg_comp γ (S24N15A.conf_aff r p hr) (S24N15A.conf_aff _ 0 (Real.exp_pos _))]
    congr 2
    funext z
    show ((Real.exp (Real.log q) : ℝ) : ℂ) * z + (p : ℂ) = (r : ℂ) * (((Real.exp (Real.log q - Real.log r) : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ)) + p
    rw [Real.exp_sub, Real.exp_log hr]
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    push_cast
    field_simp
    ring
  · apply FiniteMeasure.toMeasure_injective
    show ((A.map (dsk (p, Real.log q)) : FiniteMeasure ℂ) : Measure ℂ) = (((A.map _).map (dsk (0, Real.log q - Real.log r)) : FiniteMeasure ℂ) : Measure ℂ)
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, Measure.map_map (mdsk _) mz]
    congr 1; funext z; exact (e3 z).symm
  · apply FiniteMeasure.toMeasure_injective
    show ((L.map (dskR (p, Real.log q)) : FiniteMeasure ℂ) : Measure ℂ) = (((L.map _).map (dskR (0, Real.log q - Real.log r)) : FiniteMeasure ℂ) : Measure ℂ)
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, Measure.map_map (mdskR _) m1]
    congr 1; funext x
    show dsk _ _ = dsk _ (((x - p) / r : ℝ) : ℂ)
    rw [← e3]; push_cast; rfl

end CriticalFK.P433
