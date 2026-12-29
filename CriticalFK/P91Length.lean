import CriticalFK.P91Unif

/-! P91: **`LengthCoordinates`** (deterministic length coordinates), without any hypothesis. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

theorem lengthProbability_prob (hs : 0 < s) (H : CircleLength ν s) : IsProbabilityMeasure (lengthProbability ν) := ⟨by
  show (ν univ)⁻¹ * ν univ = 1
  rw [H.2.1]; exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top⟩

theorem lengthProbability_circle (H : CircleLength ν s) : ∀ᵐ z ∂lengthProbability ν, z ∈ boundaryCircle := by
  refine Measure.ae_smul_measure ?_ _
  exact H.1

theorem lengthProbability_arc (hs : 0 < s) (H : CircleLength ν s) (x : ℂ) (u : ℝ) :
    lengthProbability ν (initialArc x u) = ENNReal.ofReal (cdf ν s x u) := by
  show (ν univ)⁻¹ * ν (initialArc x u) = _
  rw [arc_eq hs H, H.2.1, ENNReal.ofReal_mul' hs.le, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top, mul_one]

/-- The label pushes the uniform law to the normalized length. -/
theorem map_label (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (boundaryLabel ν x) = lengthProbability ν := by
  have hp := lengthProbability_prob hs H
  have hc := label_cont hs H hx
  have hvol : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  -- the two laws have the same image under the turn, and the turn determines the point of the circle
  have mt := measurable_turn_right x
  have h1 : ((volume.restrict (Ioo (0 : ℝ) 1)).map (boundaryLabel ν x)).map (turn x) = (lengthProbability ν).map (turn x) := by
    have : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map (boundaryLabel ν x)) :=
      (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).2 inferInstance
    have i1 : IsProbabilityMeasure (((volume.restrict (Ioo (0 : ℝ) 1)).map (boundaryLabel ν x)).map (turn x)) :=
      (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
    have i2 : IsProbabilityMeasure ((lengthProbability ν).map (turn x)) := (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
    refine ext_of_generate_finite (range Iio) (borel_eq_generateFrom_Iio ℝ ▸ BorelSpace.measurable_eq) isPiSystem_Iio ?_ (by simp)
    rintro _ ⟨u, rfl⟩
    rw [Measure.map_apply mt measurableSet_Iio, Measure.map_apply mt measurableSet_Iio,
      Measure.map_apply hc.measurable (mt measurableSet_Iio)]
    have e2 : lengthProbability ν (turn x ⁻¹' Iio u) = lengthProbability ν (initialArc x u) := by
      refine measure_congr ((lengthProbability_circle H).mono fun z hz => ?_)
      exact propext ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
    rw [e2, lengthProbability_arc hs H]
    rcases lt_or_ge 1 u with hu | hu
    · have e3 : cdf ν s x u = 1 := by
        have : initialArc x u = initialArc x 1 := by
          rw [arc_one]; ext z; exact ⟨fun h => h.1, fun h => ⟨h, (turn_mem x z).2.trans hu⟩⟩
        rw [cdf, this]; exact cdf_one hs H
      have e4 : boundaryLabel ν x ⁻¹' (turn x ⁻¹' Iio u) = univ := eq_univ_of_forall fun t => (turn_mem _ _).2.trans hu
      rw [e3, e4]; simp
    rcases lt_or_ge u 0 with hu0 | hu0
    · have e3 : cdf ν s x u = 0 := by
        have : initialArc x u = ∅ := by
          ext z; exact ⟨fun h => absurd h.2 (not_lt.2 (hu0.le.trans (turn_mem x z).1)), fun h => h.elim⟩
        rw [cdf, this]; simp
      have e4 : boundaryLabel ν x ⁻¹' (turn x ⁻¹' Iio u) = ∅ :=
        eq_empty_of_forall_notMem fun t h => absurd (mem_Iio.1 h) (not_lt.2 (hu0.le.trans (turn_mem _ _).1))
      rw [e3, e4]; simp
    have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, hu⟩
    rw [Measure.restrict_apply (hc.measurable (mt measurableSet_Iio))]
    have e5 : boundaryLabel ν x ⁻¹' (turn x ⁻¹' Iio u) ∩ Ioo 0 1 = Ioo 0 (cdf ν s x u) := by
      ext t
      constructor
      · rintro ⟨h, ht⟩
        have h2 := turn_label hs H hx ⟨ht.1.le, ht.2⟩
        have hm := turn_mem x (boundaryLabel ν x t)
        exact ⟨ht.1, h2 ▸ cdf_strict hs H hx ⟨hm.1, hm.2.le⟩ hum h⟩
      · intro ht
        have ht1 : t < 1 := ht.2.trans_le (cdf_mem hs H hum).2
        refine ⟨?_, ht.1, ht1⟩
        have h2 := turn_label hs H hx ⟨ht.1.le, ht1⟩
        have hm := turn_mem x (boundaryLabel ν x t)
        refine ((cdf_strict hs H hx).lt_iff_lt ⟨hm.1, hm.2.le⟩ hum).1 ?_
        rw [h2]; exact ht.2
    rw [e5, Real.volume_Ioo, sub_zero]
  have back : ∀ μ : Measure ℂ, (∀ᵐ z ∂μ, z ∈ boundaryCircle) → (μ.map (turn x)).map (circleFrom x) = μ := by
    intro μ hμ
    rw [Measure.map_map (continuous_circleFrom x).measurable mt]
    refine (Measure.map_congr (hμ.mono fun z hz => ?_)).trans Measure.map_id
    exact circleFrom_turn hx hz
  rw [← back _ (lengthProbability_circle H), ← h1, back]
  refine (ae_map_iff hc.measurable.aemeasurable measurableSet_circle).2 ?_
  exact Eventually.of_forall fun t => label_mem ν hx t

theorem coord_eq (hs : 0 < s) (H : CircleLength ν s) (x y : ℂ) : lengthTurn ν x y = cdf ν s x (turn x y) := by
  rw [lengthTurn, ENNReal.toReal_div, H.2.1, ENNReal.toReal_ofReal hs.le]; rfl

/-- The length coordinate of the normalized length is uniform. -/
theorem map_coord (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) :
    (lengthProbability ν).map (lengthTurn ν x) = volume.restrict (Ioo (0 : ℝ) 1) := by
  have e : lengthTurn ν x = cdf ν s x ∘ turn x := funext fun y => coord_eq hs H x y
  have hm : Measurable (lengthTurn ν x) := e ▸ (cdf_cont hs H hx).measurable.comp (measurable_turn_right x)
  rw [← map_label hs H hx, Measure.map_map hm (label_cont hs H hx).measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  show lengthTurn ν x (boundaryLabel ν x t) = t
  rw [coord_eq hs H, turn_label hs H hx ⟨ht.1.le, ht.2⟩]

theorem finiteVersion_coe (ν : Measure ℂ) [h : IsFiniteMeasure ν] : (finiteVersion ν : Measure ℂ) = ν := by
  have e : finiteVersion ν = ⟨ν, h⟩ := by unfold finiteVersion; exact dite_eq_left h
  rw [e]; rfl

/-- **Deterministic length coordinates.** -/
theorem LengthCoordinates_of : LengthCoordinates := by
  refine ⟨measurable_label, fun ν s hs H x hx => ⟨label_cont hs H hx, label_mem ν hx, label_add_one ν x, fun t ht => ?_,
    map_coord hs H hx, map_label hs H hx, fun νn hn hl => ?_⟩⟩
  · rw [arc_eq hs H, turn_label hs H hx ⟨ht.1.le, ht.2⟩]
  · have := CircleLength.finite H
    have h1 := label_unif hs hn (ν := finiteVersion ν) (by rw [finiteVersion_coe]; exact H) hx hl
    rw [finiteVersion_coe] at h1
    exact h1.tendstoUniformlyOn

end CriticalFK.P91
