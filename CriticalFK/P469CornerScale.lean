import CriticalFK.P469CauchyScale
import CriticalFK.P469ScalePath
import CriticalFK.P149CornerLaw
import CriticalFK.P149CornerUniqueness

/-! Self-similarity of the killed Cauchy pair, including its lifetime. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open F04 S07

theorem scaleRaw_inv (a : ℝ≥0) (ha : 0 < a) (w : RawPath) :
    scaleRaw a⁻¹ (inv_pos.2 ha) (scaleRaw a ha w) = w := by
  apply Subtype.ext
  funext t
  simp only [scaleRaw, inv_inv, NNReal.coe_inv, smul_smul]
  rw [inv_mul_cancel_left₀ ha.ne', inv_mul_cancel₀ (show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne'),
    one_smul]

theorem scaleRaw_embedding (a : ℝ≥0) (ha : 0 < a) :
    MeasurableEmbedding (scaleRaw a ha) :=
  (measurable_scaleRaw a ha).measurableEmbedding
    (Function.LeftInverse.injective (scaleRaw_inv a ha))

theorem scaleCorner_inv (a : ℝ≥0) (ha : 0 < a) (v : CornerPath) :
    scaleCorner a⁻¹ (inv_pos.2 ha) (scaleCorner a ha v) = v := by
  apply Prod.ext
  · change ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ((a : ℝ≥0∞) * v.1) = v.1
    rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ ha.ne', ENNReal.coe_one, one_mul]
  · exact congrArg Subtype.val (scaleRaw_inv a ha v.2) |> Subtype.ext

theorem scaleCorner_embedding (a : ℝ≥0) (ha : 0 < a) :
    MeasurableEmbedding (scaleCorner a ha) :=
  (measurable_scaleCorner a ha).measurableEmbedding
    (Function.LeftInverse.injective (scaleCorner_inv a ha))

/-- An embedding transports a density even when the density is only defined
as a function. This avoids a separate measurability assertion for exit times. -/
theorem map_density_embedding {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Y} (hT : MeasurableEmbedding T) (μ : Measure X) (f : Y → ℝ≥0∞) :
    (μ.withDensity (f ∘ T)).map T = (μ.map T).withDensity f := by
  ext S hS
  rw [Measure.map_apply hT.measurable hS, withDensity_apply _ (hT.measurable hS),
    withDensity_apply _ hS, hT.restrict_map, hT.lintegral_map]
  rfl

def scaleCoords (a : ℝ≥0) (w : CoordinatePath) : CoordinatePath :=
  fun t => (a : ℝ) • w (a⁻¹ * t)

theorem measurable_scaleCoords (a : ℝ≥0) : Measurable (scaleCoords a) := by
  apply Measurable.of_eval
  intro t
  change Measurable (fun w : CoordinatePath => (a : ℝ) • w (a⁻¹ * t))
  exact (measurable_const : Measurable (fun _ : CoordinatePath => (a : ℝ))).smul
    (measurable_pi_apply _)

theorem stoppedPrefix_scale {a : ℝ≥0} (ha : 0 < a) (w : CoordinatePath) (t : ℝ≥0) :
    stoppedPrefix (a * t) (scaleCoords a w) = scaleCoords a (stoppedPrefix t w) := by
  funext u
  change (a : ℝ) • w (a⁻¹ * min u (a * t)) =
    (a : ℝ) • w (min (a⁻¹ * u) t)
  congr 2
  rw [mul_min, inv_mul_cancel_left₀ ha.ne']

theorem cornerLaw_scale {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant)
    (a : ℝ≥0) (ha : 0 < a) :
    (cornerLaw z).map (scaleCorner a ha) = cornerLaw ((a : ℝ) • z) := by
  have haz := (quadrant_smul_iff (show (0 : ℝ) < a from ha) z).2 hz
  have hP := P149.L5_1_of.1
  have hQ := (P149.L5_1_of.2 z hz).1
  have hR := (P149.L5_1_of.2 ((a : ℝ) • z) haz).1
  have hs := scaleCorner_embedding a ha
  have hr := scaleRaw_embedding a ha
  have hp := scaleRaw_preserving hP a ha
  apply P149.cornerTransform_unique (P := rawCauchyLaw) (z := (a : ℝ) • z) _ hR
  refine ⟨(Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable).2 hQ.1,
    hR.2.1, hs.ae_map_iff.2 ?_, ?_⟩
  · filter_upwards [hQ.2.2.1] with v hv
    have h := scaleCorner_rescaled a ha v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_zero, hv.1] using h.2 0
    · change 0 < (a : ℝ≥0∞) * v.1
      exact bot_lt_iff_ne_bot.2 (mul_ne_zero (by exact_mod_cast ha.ne') hv.2.1.ne')
    · change (a : ℝ≥0∞) * v.1 < ⊤
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hv.2.2.1
    · intro t ht
      have he : a * (a⁻¹ * t) = t := mul_inv_cancel_left₀ ha.ne' t
      have ht' : ((a⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1 :=
        (h.lt_life ha _).1 (by rwa [he])
      have hv' := hv.2.2.2.1 _ ht'
      have he' := h.2 (a⁻¹ * t)
      rw [he] at he'
      rw [he']
      exact (quadrant_smul_iff (show (0 : ℝ) < a from ha) _).2 hv'
    · intro t ht
      have he : a * (a⁻¹ * t) = t := mul_inv_cancel_left₀ ha.ne' t
      have ht' : v.1 ≤ ((a⁻¹ * t : ℝ≥0) : ℝ≥0∞) := by
        apply le_of_not_gt
        intro hh
        have hh' := (h.lt_life ha _).2 hh
        rw [he] at hh'
        exact not_lt_of_ge ht hh'
      have he' := h.2 (a⁻¹ * t)
      rw [he, hv.2.2.2.2 _ ht', smul_zero] at he'
      exact he'
  · intro t
    obtain ⟨s, rfl⟩ := (P230.mulIso a ha).surjective t
    change (((cornerLaw z).map (scaleCorner a ha)).restrict
      {v | ((a * s : ℝ≥0) : ℝ≥0∞) < v.1}).map
      (fun v => stoppedPrefix (a * s) v.2.val) =
        (rawCauchyLaw.withDensity (survivingDensity ((a : ℝ) • z) (a * s))).map
          (fun w => stoppedPrefix (a * s) (translatedPath ((a : ℝ) • z) w))
    have hevent : scaleCorner a ha ⁻¹' {v : CornerPath | ((a * s : ℝ≥0) : ℝ≥0∞) < v.1} =
        {v : CornerPath | (s : ℝ≥0∞) < v.1} := by
      ext v
      exact (scaleCorner_rescaled a ha v).lt_life ha s
    have hd : (rawCauchyLaw.withDensity (survivingDensity z s)).map (scaleRaw a ha) =
        rawCauchyLaw.withDensity (survivingDensity ((a : ℝ) • z) (a * s)) := by
      have he : survivingDensity z s =
          survivingDensity ((a : ℝ) • z) (a * s) ∘ scaleRaw a ha :=
        funext fun w => (scaleRaw_surviving ha z s w).symm
      rw [he, map_density_embedding hr, hp.map_eq]
    have hl : (fun v : CornerPath => stoppedPrefix (a * s) v.2.val) ∘ scaleCorner a ha =
        scaleCoords a ∘ (fun v : CornerPath => stoppedPrefix s v.2.val) := by
      funext v
      exact stoppedPrefix_scale ha v.2.val s
    have hr' : (fun w => stoppedPrefix (a * s) (translatedPath ((a : ℝ) • z) w)) ∘
        scaleRaw a ha = scaleCoords a ∘ (fun w => stoppedPrefix s (translatedPath z w)) := by
      funext w
      rw [Function.comp_apply, translated_scaleRaw]
      exact stoppedPrefix_scale ha (translatedPath z w) s
    have hst (u : ℝ≥0) : Measurable (fun v : CornerPath => stoppedPrefix u v.2.val) :=
      (measurable_stoppedPrefix u).comp (measurable_subtype_coe.comp measurable_snd)
    have htr (z' : ℝ × ℝ) (u : ℝ≥0) :
        Measurable (fun w => stoppedPrefix u (translatedPath z' w)) :=
      (measurable_stoppedPrefix u).comp (measurable_translatedPath z')
    rw [hs.restrict_map, hevent,
      Measure.map_map (hst (a * s)) hs.measurable,
      hl, ← Measure.map_map (measurable_scaleCoords a)
        (hst s),
      hQ.2.2.2 s, ← hd,
      Measure.map_map (htr ((a : ℝ) • z) (a * s)) hr.measurable,
      hr', Measure.map_map (measurable_scaleCoords a)
        (htr z s)]

end CriticalFK.P469

#print axioms CriticalFK.P469.cornerLaw_scale
