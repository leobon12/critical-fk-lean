import CriticalFK.F04PathDefinitions

/-! # First passage and exact marginal laws for F04.

These results use only the raw-law definition, not any unproved existence
or Doob-transform theorem. The raw-law existence obligation remains separate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04

theorem measurable_stoppedPrefix (t : ℝ≥0) : Measurable (stoppedPrefix t) := by
  exact Measurable.of_eval fun s => measurable_pi_apply (min s t)

theorem measurable_translatedPath (z : ℝ × ℝ) : Measurable (translatedPath z) := by
  exact Measurable.of_eval fun t =>
    measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe)

theorem measurable_lifetime_prefix (t : ℝ≥0) :
    Measurable (fun v : LifetimePath => stoppedPrefix t v.2.val) :=
  (measurable_stoppedPrefix t).comp (measurable_subtype_coe.comp measurable_snd)

theorem quadrantExit_le {w : CoordinatePath} {t : ℝ≥0}
    (ht : w t ∉ positiveQuadrant) : quadrantExit w ≤ (t : ℝ≥0∞) := by
  unfold quadrantExit
  exact iInf_le_of_le (⟨t, ht⟩ : {s : ℝ≥0 // w s ∉ positiveQuadrant}) le_rfl

theorem mem_quadrant_before_exit {w : CoordinatePath} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < quadrantExit w) : w t ∈ positiveQuadrant := by
  by_contra h
  exact (not_le_of_gt ht) (quadrantExit_le h)

theorem quadrantExit_eq_top_iff (w : CoordinatePath) :
    quadrantExit w = ⊤ ↔ ∀ t, w t ∈ positiveQuadrant := by
  constructor
  · intro h t
    apply mem_quadrant_before_exit
    rw [h]
    exact ENNReal.coe_lt_top
  · intro h
    apply top_unique
    apply le_iInf
    intro t
    exact False.elim (t.property (h t.val))

/-- The recorded lifetime is the actual first exit of the zero-completed path. -/
theorem quadrantExit_eq_lifetime {v : LifetimePath} (hfin : v.1 < ⊤)
    (hbefore : ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → v.2.val t ∈ positiveQuadrant)
    (hafter : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) :
    quadrantExit v.2.val = v.1 := by
  apply le_antisymm
  · have ht : (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hfin.ne
    rw [← ht]
    apply quadrantExit_le
    rw [hafter _ (le_of_eq ht.symm)]
    simp [positiveQuadrant]
  · apply le_iInf
    intro t
    by_contra h
    exact t.property (hbefore _ (lt_of_not_ge h))

/-- Exact independent two-coordinate law at a deterministic time. -/
theorem raw_pair_marginal {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (t : ℝ≥0) :
    HasLaw (fun w => w.val t)
      ((cauchyMeasure 0 (cauchyTimeScale t)).prod
        (cauchyMeasure 0 (cauchyTimeScale t))) P := by
  let : IsProbabilityMeasure P := hP.1
  have hi := hP.2.2.2.1.comp (measurable_pi_apply t) (measurable_pi_apply t)
  exact hi.hasLaw_prod (hP.2.2.2.2.1 t) (hP.2.2.2.2.2 t)

/-- The law of an increment has precisely the elapsed Cauchy scale. -/
theorem raw_pair_increment {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w => w.val t - w.val s)
      ((cauchyMeasure 0 (cauchyTimeScale (t - s))).prod
        (cauchyMeasure 0 (cauchyTimeScale (t - s)))) P := by
  let : IsProbabilityMeasure P := hP.1
  have hL := hP.2.1.stat s t hst
  have hR := hP.2.2.1.stat s t hst
  have hLm : HasLaw (fun w => (w.val t).1 - (w.val s).1)
      (cauchyMeasure 0 (cauchyTimeScale (t - s))) P :=
    ⟨hL.aemeasurable_fst, hL.map_eq.trans (hP.2.2.2.2.1 (t - s)).map_eq⟩
  have hRm : HasLaw (fun w => (w.val t).2 - (w.val s).2)
      (cauchyMeasure 0 (cauchyTimeScale (t - s))) P :=
    ⟨hR.aemeasurable_fst, hR.map_eq.trans (hP.2.2.2.2.2 (t - s)).map_eq⟩
  have hi := hP.2.2.2.1.comp
    ((measurable_pi_apply t).sub (measurable_pi_apply s))
    ((measurable_pi_apply t).sub (measurable_pi_apply s))
  exact hi.hasLaw_prod hLm hRm

/-- Extract total survival probability from the exact prefix law. -/
theorem corner_survival_mass {P : Measure CadlagPath} {Q : Measure LifetimePath}
    {z : ℝ × ℝ} (hQ : IsCornerTransform P z Q) (t : ℝ≥0) :
    Q {v | (t : ℝ≥0∞) < v.1} = ∫⁻ w, survivingDensity z t w ∂P := by
  have h := congrArg (fun μ : Measure CoordinatePath => μ univ) (hQ.2.2.2 t)
  have hm : Measurable (fun w => stoppedPrefix t (translatedPath z w)) :=
    (measurable_stoppedPrefix t).comp (measurable_translatedPath z)
  rw [Measure.map_apply (measurable_lifetime_prefix t) MeasurableSet.univ,
    Measure.map_apply hm MeasurableSet.univ] at h
  simpa only [preimage_univ, Measure.restrict_apply_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h

end CriticalFK.F04
