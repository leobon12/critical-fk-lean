import CriticalFK.P1870Limit
import CriticalFK.P35SlabNull
import CriticalFK.P354

/-! P1870: from paths to fields. The maximum sampler with Lebesgue height and Lebesgue position is the increasing limit of
mixtures of slab samplers; equalities of averages and null sets pass between the two. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 P35 MoT MoT.S04L1 MoT.Pf.S24_N7

/-- The maximum sampler with Lebesgue height and Lebesgue position. -/
def free : Measure CylinderField := ((pathOn univ).prod lateralLaw).map (Function.uncurry P50.fieldOf)

instance : SFinite (pathOn univ) := by unfold pathOn; infer_instance

/-- The average over the lateral part. -/
def lat (G : CylinderField → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ Y, G (P50.fieldOf X Y) ∂lateralLaw

theorem measurable_lat {G : CylinderField → ℝ≥0∞} (hG : Measurable G) : Measurable (lat G) := by
  have h : Measurable fun p : C(ℝ, ℝ) × PlaneField => G (P50.fieldOf p.1 p.2) := hG.comp P50.measurable_fieldOf
  exact h.lintegral_prod_right'

theorem free_int {G : CylinderField → ℝ≥0∞} (hG : Measurable G) : ∫⁻ k, G k ∂free = ∫⁻ X, lat G X ∂pathOn univ := by
  unfold free
  rw [lintegral_map hG P50.measurable_fieldOf]
  have h : Measurable fun p : C(ℝ, ℝ) × PlaneField => G (P50.fieldOf p.1 p.2) := hG.comp P50.measurable_fieldOf
  exact lintegral_prod _ h.aemeasurable

/-- The slab sampler with fixed end points. -/
def pin (K : ℝ) (T : ℝ≥0) (p : ℝ × ℝ) : Measure CylinderField := S16.slabNoiseLaw.map fun w => slabMap K T (p, w)

theorem measurable_pinned (K : ℝ) (T : ℝ≥0) (p : ℝ × ℝ) : Measurable fun w => slabMap K T (p, w) :=
  (measurable_slabMap K T).comp measurable_prodMk_left

instance (K : ℝ) (T : ℝ≥0) (p : ℝ × ℝ) : IsProbabilityMeasure (pin K T p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pinned K T p).aemeasurable).2 inferInstance

/-- Fubini in the order of the slab noise. -/
theorem noise_int {α β β' δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ν' : Measure β') (π : Measure δ) [SFinite μ] [SFinite ν] [SFinite ν'] [SFinite π]
    {F : α × (β × (β' × δ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂μ.prod (ν.prod (ν'.prod π)) = ∫⁻ w, (∫⁻ z, (∫⁻ y, F (w, (z.1, (z.2, y))) ∂π) ∂ν.prod ν') ∂μ := by
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h1 : Measurable fun q : β × (β' × δ) => F (w, q) := hF.comp measurable_prodMk_left
  have ha := measurePreserving_prodAssoc ν ν' π
  rw [← ha.lintegral_comp h1]
  have h2 : Measurable fun q : (β × β') × δ => F (w, MeasurableEquiv.prodAssoc q) := h1.comp ha.measurable
  exact lintegral_prod _ h2.aemeasurable

theorem pin_int (K : ℝ) (T : ℝ≥0) (p : ℝ × ℝ) {G : CylinderField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ k, G k ∂pin K T p = slabOn K T univ (lat G) p.1 p.2 := by
  unfold pin
  rw [lintegral_map hG (measurable_pinned K T p)]
  have h : Measurable fun w => G (slabMap K T (p, w)) := hG.comp (measurable_pinned K T p)
  refine (noise_int MoT.wiener V3 V3 lateralLaw h).trans ?_
  unfold slabOn
  simp only [indicator_univ]
  rfl

/-- For end points below the barrier this is the slab sampler. -/
theorem pin_eq {K : ℝ} {T : ℝ≥0} (hT : 0 < T) {p : ℝ × ℝ} (h1 : p.1 < K) (h2 : p.2 < K) :
    S16.slabSampler T K (Measure.dirac p) = pin K T p := by
  have hm : Measurable fun s : (ℝ × ℝ) × S16.SlabNoise => slabMap K T s := measurable_slabMap K T
  have e : (fun s : (ℝ × ℝ) × S16.SlabNoise => S16.slabField T K s.1 s.2) =ᵐ[(Measure.dirac p).prod S16.slabNoiseLaw]
      slabMap K T := by
    have h0 : ∀ᵐ q ∂Measure.dirac p, q.1 < K ∧ q.2 < K :=
      (ae_dirac_iff ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const))).2
        ⟨h1, h2⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae ae_noise_zero] with s hs hw
    unfold S16.slabField slabMap P50.fieldOf S03F3.radFld
    congr 2
    funext z
    exact slabRadial_eq hT hs.1 hs.2 hw.1 hw.2.1 hw.2.2 _
  unfold S16.slabSampler pin
  rw [Measure.map_congr e, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

theorem slabAll_prod (K : ℝ) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    slabAll K T G = 2 * ∫⁻ p : ℝ × ℝ, wt K T p.1 p.2 * slabOn K T univ G p.1 p.2 := by
  have h : Measurable fun p : ℝ × ℝ => wt K T p.1 p.2 * slabOn K T univ G p.1 p.2 :=
    (measurable_wt K T).mul (measurable_slabOn K T MeasurableSet.univ hG)
  unfold slabAll
  congr 1
  exact (lintegral_prod _ h.aemeasurable).symm

/-- **Equalities of averages pass to the free sampler.** -/
theorem transfer {T : ℝ≥0} (hT : 0 < T) {A B : CylinderField → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    (h : ∀ K : ℝ, ∀ᵐ p : ℝ × ℝ, p.1 < K → p.2 < K → ∫⁻ k, A k ∂pin K T p = ∫⁻ k, B k ∂pin K T p) :
    ∫⁻ k, A k ∂free = ∫⁻ k, B k ∂free := by
  rw [free_int hA, free_int hB, all_eq hT (measurable_lat hA), all_eq hT (measurable_lat hB)]
  refine iSup_congr fun n => ?_
  rw [slabAll_prod _ _ (measurable_lat hA), slabAll_prod _ _ (measurable_lat hB)]
  congr 1
  refine lintegral_congr_ae ((h n).mono fun p hp => ?_)
  change wt n T p.1 p.2 * _ = wt n T p.1 p.2 * _
  by_cases hk : p.1 < (n : ℝ) ∧ p.2 < (n : ℝ)
  · rw [← pin_int _ _ p hA, ← pin_int _ _ p hB, hp hk.1 hk.2]
  · rw [wt_zero hk, zero_mul, zero_mul]

theorem wt_ne {K : ℝ} {T : ℝ≥0} (hT : 0 < T) {x y : ℝ} (hx : x < K) (hy : y < K) : wt K T x y ≠ 0 :=
  mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne' (ENNReal.ofReal_pos.2 (by linarith)).ne')
    (heat_pos (by positivity) _)

/-- **Null sets of the free sampler are null for the slab samplers.** -/
theorem null {T : ℝ≥0} (hT : 0 < T) {p : CylinderField → Prop} (h : ∀ᵐ k ∂free, p k) (K : ℝ) :
    ∀ᵐ q : ℝ × ℝ, q.1 < K → q.2 < K → ∀ᵐ k ∂pin K T q, p k := by
  let N := toMeasurable free {k | p k}ᶜ
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : free N = 0 := (measure_toMeasurable _).trans h
  let G : CylinderField → ℝ≥0∞ := N.indicator 1
  have hG : Measurable G := measurable_one.indicator hN
  have h1 : ∫⁻ X, lat G X ∂pathOn univ = 0 := by rw [← free_int hG, lintegral_indicator_one hN, h0]
  have h2 := le_all K hT (measurable_lat hG)
  have m : Measurable fun q : ℝ × ℝ => wt K T q.1 q.2 * slabOn K T univ (lat G) q.1 q.2 :=
    (measurable_wt K T).mul (measurable_slabOn K T MeasurableSet.univ (measurable_lat hG))
  rw [h1, slabAll_prod _ _ (measurable_lat hG), nonpos_iff_eq_zero, mul_eq_zero_iff_left two_ne_zero] at h2
  have h4 := (lintegral_eq_zero_iff m).1 h2
  filter_upwards [h4] with q hq hx hy
  have h3 : slabOn K T univ (lat G) q.1 q.2 = 0 := (mul_eq_zero.1 hq).resolve_left (wt_ne hT hx hy)
  rw [← pin_int K T q hG, lintegral_indicator_one hN] at h3
  exact measure_mono_null (subset_toMeasurable _ _) h3

end CriticalFK.P1870
