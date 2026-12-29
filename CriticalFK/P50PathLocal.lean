import MoT.S24N8AC
import MoT.Pf.S01_E2

/-! Finite-window absolute continuity for the translated excursion measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P50
open MoT MoT.Pf.S24_N7 MoT.S24N8A

/-- Extend a continuous function on a closed interval by its endpoint values. -/
def extendWindow (T : ℝ) (hT : 0 ≤ T) (X : C(Icc (-T) T, ℝ)) : C(ℝ, ℝ) :=
  X.comp ⟨fun t => ⟨max (-T) (min T t),
    le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _⟩

theorem measurable_extendWindow (T : ℝ) (hT : 0 ≤ T) :
    Measurable (extendWindow T hT) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (continuous_eval_const _).measurable

theorem extendWindow_restrict {T : ℝ} (hT : 0 ≤ T) (X : C(ℝ, ℝ))
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    extendWindow T hT (X.restrict (Icc (-T) T)) t = X t := by
  change X (max (-T) (min T t)) = X t
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- The existing density formula transfers every measurable finite-window event. -/
theorem lift_local_ae {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    {E : Set C(ℝ, ℝ)} (hE : MeasurableSet E)
    (hloc : ∀ X Y : C(ℝ, ℝ), (∀ t ∈ Icc (-T) T, X t = Y t) →
      (X ∈ E ↔ Y ∈ E)) (h : ∀ᵐ X ∂liftRef, X ∈ E) :
    ∀ᵐ X ∂liftLaw a, X ∈ E := by
  let r : C(ℝ, ℝ) → C(Icc (-T) T, ℝ) := ContinuousMap.restrict (Icc (-T) T)
  have mr : Measurable r := (ContinuousMap.continuous_restrict _).measurable
  have he (X : C(ℝ, ℝ)) : X ∈ E ↔ extendWindow T hT (r X) ∈ E :=
    hloc X _ fun t ht => (extendWindow_restrict hT X ht).symm
  have h' : ∀ᵐ X ∂liftRef, extendWindow T hT (r X) ∈ E :=
    h.mono fun X hX => (he X).mp hX
  have hw := (withDensity_absolutelyContinuous
    liftRef (fun X => ENNReal.ofReal
      (a⁻¹ * Real.exp (-(a / 2) * (X (-T) + X T) - a ^ 2 * T / 2)))).ae_le h'
  have hm := hE.preimage (measurable_extendWindow T hT)
  have hw' := (ae_map_iff mr.aemeasurable hm).2 hw
  rw [← n7_density a ha T hT] at hw'
  exact ((ae_map_iff mr.aemeasurable hm).1 hw').mono fun X hX => (he X).mpr hX

/-- A positive-drift maximum-centered excursion, translated with Lebesgue measure,
has every local property modulo constants enjoyed by two-sided Brownian motion. -/
theorem translated_positive_ae {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    {E : Set C(ℝ, ℝ)} (hE : MeasurableSet E)
    (hloc : ∀ X Y : C(ℝ, ℝ), (∀ t ∈ Icc (-T) T, X t = Y t) →
      (X ∈ E ↔ Y ∈ E))
    (hconst : ∀ (X : C(ℝ, ℝ)) (c : ℝ),
      (X + ContinuousMap.const ℝ c ∈ E ↔ X ∈ E))
    (h : ∀ᵐ X ∂muW, Real.sqrt 2 • X ∈ E) :
    ∀ᵐ q ∂twoSided.prod (volume : Measure ℝ),
      shiftC q.2 (pth a (q.1, 0)) ∈ E := by
  have href : ∀ᵐ X ∂liftRef, X ∈ E := by
    rw [liftRef_eq]
    apply (ae_map_iff (meas_chi 0).aemeasurable hE).2
    refine (Measure.ae_prod_iff_ae_ae (hE.preimage (meas_chi 0))).2 ?_
    refine ae_of_all _ fun c => h.mono fun X hX => ?_
    have he : chi 0 (c, X) = Real.sqrt 2 • X + ContinuousMap.const ℝ c := by
      ext t
      change c + Real.sqrt 2 * X t + 0 = Real.sqrt 2 * X t + c
      ring
    rw [he]
    exact (hconst _ _).mpr hX
  have hpos := lift_local_ae ha hT hE hloc href
  rw [← nu_eq ha, nu] at hpos
  have hpos' := (ae_map_iff (measurable_sft a).aemeasurable hE).1 hpos
  have hac : (volume : Measure ℝ) ≪ maxInt 2 a := by
    refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x => ?_)
    apply ENNReal.ofReal_ne_zero_iff.mpr
    positivity
  haveI : NeZero (maxInt 2 a) := ⟨fun hz => by
    have hz' : (volume : Measure ℝ) = 0 :=
      Measure.absolutelyContinuous_zero_iff.mp (hz ▸ hac)
    exact (NeZero.ne (volume : Measure ℝ)) hz'⟩
  have hb := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hpos')
  have hm : Measurable fun q : TwoSided × ℝ => shiftC q.2 (pth a (q.1, 0)) :=
    measurable_shift2.comp (((measurable_pth a).comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
  refine (Measure.ae_prod_iff_ae_ae (hE.preimage hm)).2 ?_
  filter_upwards [hb] with b hb
  obtain ⟨m, hm⟩ := hb.exists
  refine hm.mono fun s hs => ?_
  have he : sft a ((b, m), s) =
      shiftC s (pth a (b, 0)) + ContinuousMap.const ℝ m := by
    ext t
    change m - _ - _ = (0 - _ - _) + m
    ring
  rw [he] at hs
  exact (hconst _ _).mp hs

/-- A bounded-horizon drift in the first of three independent coordinates. -/
def vecDrift (β : ℝ) (R : ℝ≥0) (b : Fin 3 → MoT.HalfPath) : Fin 3 → MoT.HalfPath :=
  fun i => addDrift (if i = 0 then β else 0) R (b i)

theorem qmp_vecDrift (β : ℝ) (R : ℝ≥0) :
    Measure.QuasiMeasurePreserving (vecDrift β R)
      (Measure.pi fun _ : Fin 3 => wiener) (Measure.pi fun _ : Fin 3 => wiener) := by
  have hm (i : Fin 3) := meas_addDrift (if i = 0 then β else 0) R
  refine ⟨measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  unfold vecDrift
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  apply MoT.Pf.S01_E2.pi_absolutelyContinuous
  intro i
  rw [← wiener_tilt]
  exact withDensity_absolutelyContinuous _ _

def twoDrift (β : ℝ) (R : ℝ≥0) (b : TwoSided) : TwoSided :=
  (b.1, vecDrift β R b.2.1, vecDrift β R b.2.2)

theorem qmp_twoDrift (β : ℝ) (R : ℝ≥0) :
    Measure.QuasiMeasurePreserving (twoDrift β R) twoSided twoSided :=
  MeasureTheory.QuasiMeasurePreserving.prodMap (Measure.QuasiMeasurePreserving.id wiener)
    (MeasureTheory.QuasiMeasurePreserving.prodMap (qmp_vecDrift β R) (qmp_vecDrift β R))

theorem condPos_vecDrift (a : ℝ) (R : ℝ≥0) (b : Fin 3 → MoT.HalfPath)
    {t : ℝ≥0} (ht : t ≤ R) :
    condPos 2 1 (vecDrift ((a - 1) / Real.sqrt 2) R b) t = condPos 2 a b t := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have he : Real.sqrt 2 * ((a - 1) / Real.sqrt 2) = a - 1 := by
    field_simp
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  unfold condPos vecDrift addDrift
  simp only [ContinuousMap.coe_mk, ↓reduceIte, Fin.isValue, one_ne_zero,
    h2, zero_mul, add_zero, min_eq_left (NNReal.coe_le_coe.mpr ht), one_mul]
  congr 2
  rw [mul_add, ← mul_assoc, he]
  ring

theorem pth_twoDrift (a : ℝ) (R : ℝ≥0) (b : TwoSided)
    {t : ℝ} (ht : |t| ≤ R) :
    pth 1 (twoDrift ((a - 1) / Real.sqrt 2) R b, 0) t = pth a (b, 0) t := by
  have hp : t.toNNReal ≤ R := (Real.toNNReal_le_iff_le_coe).2
    ((le_abs_self t).trans ht)
  have hn : (-t).toNNReal ≤ R := (Real.toNNReal_le_iff_le_coe).2
    ((neg_le_abs t).trans ht)
  change 0 - condPos 2 1 (vecDrift _ R b.2.2) t.toNNReal -
      condPos 2 1 (vecDrift _ R b.2.1) (-t).toNNReal = _
  rw [condPos_vecDrift a R _ hp, condPos_vecDrift a R _ hn]
  rfl

/-- The same local comparison includes zero drift. The translation remains integrated. -/
theorem translated_any_drift_ae (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {E : Set C(ℝ, ℝ)} (hE : MeasurableSet E)
    (hloc : ∀ X Y : C(ℝ, ℝ), (∀ t ∈ Icc (-T) T, X t = Y t) →
      (X ∈ E ↔ Y ∈ E))
    (hconst : ∀ (X : C(ℝ, ℝ)) (c : ℝ),
      (X + ContinuousMap.const ℝ c ∈ E ↔ X ∈ E))
    (h : ∀ᵐ X ∂muW, Real.sqrt 2 • X ∈ E) :
    ∀ᵐ q ∂twoSided.prod (volume : Measure ℝ),
      shiftC q.2 (pth a (q.1, 0)) ∈ E := by
  have hpos := translated_positive_ae (a := 1) zero_lt_one hT hE hloc hconst h
  have hn (n : ℕ) : ∀ᵐ q ∂twoSided.prod (volume : Measure ℝ),
      |q.2| ≤ (n : ℝ) → shiftC q.2 (pth a (q.1, 0)) ∈ E := by
    let R := (T + n).toNNReal
    have hR : (R : ℝ) = T + n := Real.coe_toNNReal _ (by positivity)
    have hq := (MeasureTheory.QuasiMeasurePreserving.prodMap
      (qmp_twoDrift ((a - 1) / Real.sqrt 2) R)
      (Measure.QuasiMeasurePreserving.id (volume : Measure ℝ))).ae hpos
    filter_upwards [hq] with q hq hs
    apply (hloc _ _ ?_).mp hq
    intro t ht
    apply pth_twoDrift
    rw [hR]
    calc |t + q.2| ≤ |t| + |q.2| := abs_add_le _ _
      _ ≤ T + n := add_le_add (abs_le.mpr ht) hs
  filter_upwards [ae_all_iff.2 hn] with q hq
  obtain ⟨n, hn⟩ := exists_nat_ge |q.2|
  exact hq n hn

/-- Variance-one, maximum-zero radial path. -/
def shapePath (a : ℝ) (b : TwoSided) : C(ℝ, ℝ) :=
  (Real.sqrt 2)⁻¹ • pth (Real.sqrt 2 * a) (b, 0)

theorem measurable_shapePath (a : ℝ) : Measurable (shapePath a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (((continuous_eval_const t).measurable.comp (measurable_pth _)).comp
    (measurable_id.prodMk measurable_const)).const_mul _

theorem translated_shapePath_ae (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {E : Set C(ℝ, ℝ)} (hE : MeasurableSet E)
    (hloc : ∀ X Y : C(ℝ, ℝ), (∀ t ∈ Icc (-T) T, X t = Y t) →
      (X ∈ E ↔ Y ∈ E))
    (hconst : ∀ (X : C(ℝ, ℝ)) (c : ℝ),
      (X + ContinuousMap.const ℝ c ∈ E ↔ X ∈ E))
    (h : ∀ᵐ X ∂muW, X ∈ E) :
    ∀ᵐ q ∂twoSided.prod (volume : Measure ℝ),
      shiftC q.2 (shapePath a q.1) ∈ E := by
  let f : C(ℝ, ℝ) → C(ℝ, ℝ) := fun X => (Real.sqrt 2)⁻¹ • X
  have mf : Measurable f := ContinuousMap.measurable_iff_eval.2 fun t =>
    (continuous_eval_const t).measurable.const_mul _
  have hl : ∀ X Y : C(ℝ, ℝ), (∀ t ∈ Icc (-T) T, X t = Y t) →
      (f X ∈ E ↔ f Y ∈ E) := by
    intro X Y hXY
    apply hloc
    intro t ht
    change (Real.sqrt 2)⁻¹ * X t = (Real.sqrt 2)⁻¹ * Y t
    rw [hXY t ht]
  have hc (X : C(ℝ, ℝ)) (c : ℝ) :
      f (X + ContinuousMap.const ℝ c) ∈ E ↔ f X ∈ E := by
    have he : f (X + ContinuousMap.const ℝ c) =
        f X + ContinuousMap.const ℝ ((Real.sqrt 2)⁻¹ * c) := by
      ext t
      exact mul_add _ _ _
    rw [he]
    exact hconst _ _
  have hb : ∀ᵐ X ∂muW, f (Real.sqrt 2 • X) ∈ E := by
    simpa only [f, smul_smul, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0),
      one_smul] using h
  exact translated_any_drift_ae (Real.sqrt 2 * a) hT (hE.preimage mf) hl hc hb

theorem condPos_scale (a : ℝ) (b : Fin 3 → MoT.HalfPath) (t : ℝ≥0) :
    condPos 2 (Real.sqrt 2 * a) b t = Real.sqrt 2 * condPos 1 a b t := by
  unfold condPos
  rw [Real.sqrt_one]
  simp only [one_mul]
  rw [show Real.sqrt 2 * b 0 t + Real.sqrt 2 * a * (t : ℝ) =
    Real.sqrt 2 * (b 0 t + a * t) by ring, mul_pow, Real.sq_sqrt zero_le_two]
  rw [show 2 * (b 0 t + a * (t : ℝ)) ^ 2 + 2 * b 1 t ^ 2 + 2 * b 2 t ^ 2 =
    2 * ((b 0 t + a * t) ^ 2 + b 1 t ^ 2 + b 2 t ^ 2) by ring]
  exact Real.sqrt_mul zero_le_two _

theorem shapePath_apply (a : ℝ) (b : TwoSided) (t : ℝ) :
    shapePath a b t = -condPos 1 a b.2.2 t.toNNReal -
      condPos 1 a b.2.1 (-t).toNNReal := by
  change (Real.sqrt 2)⁻¹ * (0 - condPos 2 (Real.sqrt 2 * a) b.2.2 t.toNNReal -
    condPos 2 (Real.sqrt 2 * a) b.2.1 (-t).toNNReal) = _
  rw [condPos_scale, condPos_scale]
  field_simp
  <;> ring

end CriticalFK.P50
