import CriticalFK.P156Telescope

/-! From the killed transform to the raw pair: prefixes and occupation times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

variable {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ}

/-- Away from the axes by some margin up to time `p.2`. -/
def Al (z : ℝ × ℝ) : Set (CadlagPath × ℝ≥0) :=
  {p | ∃ j : ℕ, ∀ r ≤ p.2, z + p.1.val r ∈ Bx (1 / ((j : ℝ) + 1))}

lemma measurableSet_Al (z : ℝ × ℝ) : MeasurableSet (Al z) := by
  simp only [Al, ofPred_exists]
  exact .iUnion fun j => measurableSet_stays (isClosed_Bx _) z

lemma alive_iff' (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) :
    ∀ᵐ w ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔ (w, s) ∈ Al z :=
  alive_iff hP hz

lemma Al_quad {w : CadlagPath} {s : ℝ≥0} (h : (w, s) ∈ Al z) : z + w.val s ∈ positiveQuadrant := by
  obtain ⟨j, hj⟩ := h
  exact Bx_sub (by positivity) (hj s le_rfl)

lemma Al_mono {w : CadlagPath} {r s : ℝ≥0} (hrs : r ≤ s) (h : (w, s) ∈ Al z) : (w, r) ∈ Al z := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, fun t ht => hj t (ht.trans hrs)⟩

lemma dens_eq (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, survivingDensity z t w = ENNReal.ofReal ((z.1 + z.2) ^ 2) *
      if (w, t) ∈ Al z then
        ENNReal.ofReal (1 / ((z + w.val t).1 + (z + w.val t).2) ^ 2) else 0 := by
  filter_upwards [alive_iff' hP hz] with w hw t
  unfold survivingDensity
  by_cases h : (w, t) ∈ Al z
  · rw [ite_eq_left ((hw t).2 h), ite_eq_left h, ← ENNReal.ofReal_mul (sq_nonneg _), cornerH,
      ite_eq_left (show translatedPath z w t ∈ positiveQuadrant from Al_quad h)]
    rfl
  · rw [ite_eq_right (fun h' => h ((hw t).1 h')), ite_eq_right h, mul_zero]

/-- The law of the prefix before the lifetime, for a functional of the prefix. -/
theorem corner_prefix (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : IsCornerTransform P z Q) (t : ℝ≥0) {f : CoordinatePath → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in {v | (t : ℝ≥0∞) < v.1}, f (stoppedPrefix t v.2.val) ∂Q =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ w, (if (w, t) ∈ Al z then
        ENNReal.ofReal (1 / ((z + w.val t).1 + (z + w.val t).2) ^ 2) else 0) *
          f (stoppedPrefix t (translatedPath z w)) ∂P := by
  have := hP.1
  have m1 : Measurable fun v : LifetimePath => stoppedPrefix t v.2.val :=
    (measurable_stoppedPrefix t).comp (measurable_subtype_coe.comp measurable_snd)
  have m2 : Measurable fun w : CadlagPath => stoppedPrefix t (translatedPath z w) :=
    (measurable_stoppedPrefix t).comp (measurable_translatedPath z)
  have h := congrArg (fun μ : Measure CoordinatePath => ∫⁻ y, f y ∂μ) (hQ.2.2.2 t)
  rw [lintegral_map hf m1, lintegral_map hf m2] at h
  have h2 := lintegral_withDensity_eq_lintegral_mul₀ (aemeasurable_survivingDensity P z t)
    (g := fun w : CadlagPath => f (stoppedPrefix t (translatedPath z w))) (hf.comp m2).aemeasurable
  rw [h, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [dens_eq hP hz] with w hw
  simp only [Pi.mul_apply]
  rw [hw t, mul_assoc]

lemma measurable_eval (z : ℝ × ℝ) :
    Measurable fun p : CadlagPath × ℝ => z + p.1.val p.2.toNNReal :=
  measurable_const.add (measurable_cadlag_evaluation.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))

lemma measurableSet_Al' (z : ℝ × ℝ) :
    MeasurableSet {p : CadlagPath × ℝ | (p.1, p.2.toNNReal) ∈ Al z} :=
  (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd) :
    Measurable fun p : CadlagPath × ℝ => (p.1, p.2.toNNReal)) (measurableSet_Al z)

lemma measurable_rate : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (1 / (x.1 + x.2) ^ 2) := by
  fun_prop

/-- Occupation integrals of the transform, read on the raw pair. -/
theorem corner_time (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : IsCornerTransform P z Q) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) (κ : Measure ℝ) [SFinite κ] :
    ∫⁻ v, ∫⁻ s, (if (s.toNNReal : ℝ≥0∞) < v.1 then Φ (v.2.val s.toNNReal) else 0) ∂κ ∂Q =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ w, ∫⁻ s, (if (w, s.toNNReal) ∈ Al z then
        ENNReal.ofReal (1 / ((z + w.val s.toNNReal).1 + (z + w.val s.toNNReal).2) ^ 2) *
          Φ (z + w.val s.toNNReal) else 0) ∂κ ∂P := by
  have := hP.1
  have := hQ.1
  have m1 : Measurable fun p : LifetimePath × ℝ =>
      if (p.2.toNNReal : ℝ≥0∞) < p.1.1 then Φ (p.1.2.val p.2.toNNReal) else 0 := by
    refine Measurable.ite (measurableSet_lt ?_ (measurable_fst.comp measurable_fst)) (hΦ.comp ?_)
      measurable_const
    · exact measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_snd)
    · exact measurable_cadlag_evaluation.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_real_toNNReal.comp measurable_snd))
  have m2 : Measurable fun p : CadlagPath × ℝ => if (p.1, p.2.toNNReal) ∈ Al z then
      ENNReal.ofReal (1 / ((z + p.1.val p.2.toNNReal).1 + (z + p.1.val p.2.toNNReal).2) ^ 2) *
        Φ (z + p.1.val p.2.toNNReal) else 0 :=
    Measurable.ite (measurableSet_Al' z) ((measurable_rate.comp (measurable_eval z)).mul
      (hΦ.comp (measurable_eval z))) measurable_const
  have s1 := lintegral_lintegral_swap (μ := Q) (ν := κ) (f := fun (v : LifetimePath) (s : ℝ) =>
    if (s.toNNReal : ℝ≥0∞) < v.1 then Φ (v.2.val s.toNNReal) else 0) m1.aemeasurable
  have s2 := lintegral_lintegral_swap (μ := P) (ν := κ) (f := fun (w : CadlagPath) (s : ℝ) =>
    if (w, s.toNNReal) ∈ Al z then
      ENNReal.ofReal (1 / ((z + w.val s.toNNReal).1 + (z + w.val s.toNNReal).2) ^ 2) *
        Φ (z + w.val s.toNNReal) else 0) m2.aemeasurable
  rw [s1, s2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  set t := s.toNNReal
  have h := corner_prefix hP hz hQ t (f := fun y => Φ (y t)) (hΦ.comp (measurable_pi_apply t))
  have e1 : ∀ v : LifetimePath, stoppedPrefix t v.2.val t = v.2.val t := fun v => by
    simp [stoppedPrefix]
  have e2 : ∀ w : CadlagPath, stoppedPrefix t (translatedPath z w) t = z + w.val t := fun w => by
    simp [stoppedPrefix, translatedPath]
  simp only [e1, e2, ite_mul, zero_mul] at h
  rw [← h, ← lintegral_indicator (measurableSet_lt measurable_const measurable_fst)]
  refine lintegral_congr fun v => ?_
  by_cases hv : (t : ℝ≥0∞) < v.1
  · rw [ite_eq_left hv, indicator_of_mem (show v ∈ {v : LifetimePath | (t : ℝ≥0∞) < v.1} from hv)]
  · rw [ite_eq_right hv, indicator_of_notMem (show v ∉ {v : LifetimePath | (t : ℝ≥0∞) < v.1} from hv)]

end CriticalFK.P156
