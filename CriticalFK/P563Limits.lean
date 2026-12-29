import CriticalFK.P563Density
import CriticalFK.P562Truncation

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P563

/-- The bounded density graph is the sole nonformal part of the joint statement. -/
theorem joint_of_graph {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (F : I01.LocalReaders) (c : I01.FiniteChartCode)
    (bound : ℕ) (N : I01.CompletionLimits c) (hR : IsProbabilityMeasure N.reference)
    (h : ∀ m, S03.WeakLimit
      (fun j => ((I01.chartComparison p F c bound N).reference j).map
        (fun e => (e, (I01.chartComparison p F c bound N).weight m j e)))
      (N.reference.map (fun e =>
        (e, (I01.chartComparison p F c bound N).limitWeight m e.1)))) :
    S13.U7_4_joint (I01.chartComparison p F c bound N) := by
  refine ⟨measurable_fst.fst, measurable_fst.snd, hR, ?_⟩
  intro m
  have hb (d : ℝ≥0∞) : 0 ≤ (min d ((m : ℝ≥0∞) + 1)).toReal ∧
      (min d ((m : ℝ≥0∞) + 1)).toReal ≤ (m : ℝ) + 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h := ENNReal.toReal_mono (by finiteness : (m : ℝ≥0∞) + 1 ≠ ⊤)
      (min_le_right d ((m : ℝ≥0∞) + 1))
    exact h.trans_eq (by simp [ENNReal.toReal_add])
  exact ⟨((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal,
    m + 1, by positivity, fun _ _ => hb _, fun _ => hb _, h m⟩

/-- Weighted convergence supplied by the joint statement, using the exact finite identity. -/
theorem truncated_weak {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (F : I01.LocalReaders) (c : I01.FiniteChartCode)
    (bound : ℕ) (N : I01.CompletionLimits c)
    (hd : S13.U7_4_density (I01.chartComparison p F c bound N))
    (hj : S13.U7_4_joint (I01.chartComparison p F c bound N)) (m : ℕ) :
    S03.WeakLimit ((I01.chartComparison p F c bound N).localized m)
      (N.reference.withDensity (fun e => min (I01.limitDensity N e.1) ((m : ℝ≥0∞) + 1))) := by
  let D := I01.chartComparison p F c bound N
  obtain ⟨hw, C, hC, hb, hb₀, hlim⟩ := hj.2.2.2 m
  have h := P306.U7_4_weighted_of (I01.ChartRecord c) D.reference N.reference (D.weight m)
    (fun e => D.limitWeight m e.1) C hd.1 hj.2.2.1 (fun j => (hd.2.2 m j).2.1)
    (hw.comp measurable_fst) hC hb hb₀ hlim
  have hseq : (fun j => (D.reference j).withDensity
      (fun e => ENNReal.ofReal (D.weight m j e))) = D.localized m :=
    funext fun j => (hd.2.2 m j).2.2.symm
  rw [hseq] at h
  have heq : (fun e : I01.ChartRecord c => ENNReal.ofReal (D.limitWeight m e.1)) =
      (fun e => min (I01.limitDensity N e.1) ((m : ℝ≥0∞) + 1)) := by
    funext e
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by finiteness) (min_le_right _ _))
  rwa [heq] at h

/-- Exact truncation of an arbitrary finite density, including zero densities. -/
theorem withDensity_cutoff {E : Type} [MeasurableSpace E] (R : Measure E)
    (ρ : E → ℝ≥0∞) (hρ : Measurable ρ) [IsFiniteMeasure (R.withDensity ρ)] (m : ℕ) :
    (R.withDensity ρ).withDensity (fun e => min 1 (((m : ℝ≥0∞) + 1) / ρ e)) =
      R.withDensity (fun e => min (ρ e) ((m : ℝ≥0∞) + 1)) := by
  have hc : Measurable (fun e => min 1 (((m : ℝ≥0∞) + 1) / ρ e)) :=
    measurable_const.min (measurable_const.div hρ)
  calc
    _ = R.withDensity (fun e => ρ e * min 1 (((m : ℝ≥0∞) + 1) / ρ e)) :=
      (withDensity_mul R hρ hc).symm
    _ = _ := by
      apply withDensity_congr_ae
      have hfin : (∫⁻ e, ρ e ∂ R) ≠ ⊤ := by
        simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
          (measure_ne_top (R.withDensity ρ) Set.univ)
      filter_upwards [ae_lt_top hρ hfin] with e he
      rw [mul_comm, P562.cutoff_mul _ _ he.ne]

/-- The remaining exhaustion clauses are algebra once the full limit density
and the two discarded-mass estimates have been established. -/
theorem exhaustion_of_density {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (F : I01.LocalReaders) (c : I01.FiniteChartCode)
    (bound : ℕ) (N : I01.CompletionLimits c) (hA : IsFiniteMeasure N.actual)
    (hd : S13.U7_4_density (I01.chartComparison p F c bound N))
    (hj : S13.U7_4_joint (I01.chartComparison p F c bound N))
    (heq : N.actual = N.reference.withDensity (fun e => I01.limitDensity N e.1))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop,
      (∫⁻ e, 1 - (I01.chartComparison p F c bound N).cutoff m j e
        ∂(I01.actualRecordLaw p F c bound j)) ≤ ENNReal.ofReal ε)
    (ht₀ : ∀ ε : ℝ, 0 < ε → ∃ m,
      (∫⁻ e, 1 - (I01.chartComparison p F c bound N).limitCutoff m e ∂ N.actual) ≤
        ENNReal.ofReal ε) :
    S13.U7_4_exhaustion (I01.chartComparison p F c bound N) := by
  let D := I01.chartComparison p F c bound N
  have hmono (m : ℕ) (d : ℝ≥0∞) : min 1 (((m : ℝ≥0∞) + 1) / d) ≤
      min 1 ((((m + 1 : ℕ) : ℝ≥0∞) + 1) / d) := by
    exact min_le_min le_rfl (ENNReal.div_le_div_right (by simp) d)
  refine ⟨hA, fun _ _ _ => min_le_left _ _, fun _ _ => min_le_left _ _,
    fun m _ _ => hmono m _, fun m _ => hmono m _,
    fun _ => measurable_const.min (measurable_const.div
      ((Measure.measurable_rnDeriv _ _).comp measurable_fst)), ht, ht₀, ?_⟩
  intro m
  have h := truncated_weak p F c bound N hd hj m
  letI hfinite : IsFiniteMeasure (N.reference.withDensity (fun e => I01.limitDensity N e.1)) :=
    heq ▸ hA
  have hid : D.localizedLimit m = N.reference.withDensity
      (fun e => min (I01.limitDensity N e.1) ((m : ℝ≥0∞) + 1)) := by
    change N.actual.withDensity _ = _
    rw [heq]
    exact withDensity_cutoff N.reference (fun e => I01.limitDensity N e.1)
      ((Measure.measurable_rnDeriv _ _).comp measurable_fst) m
  rwa [hid]

end CriticalFK.P563
