import CriticalFK.P1429Expand

/-! Integration against the scaled completion mass as a lattice sum. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1429
open I01 P1298

theorem extend_injective (c : FiniteChartCode) : Function.Injective (extend c) := by
  intro e f h
  funext j
  rw [← extend_free c e j, ← extend_free c f j, h]

theorem extend_support (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (f : F07.IntVec c.key.schema.chunks → ℝ≥0∞)
    (hf : ∀ d, (∀ Y w, nuisanceMass c P a (d, Y, w) = 0) → f d = 0) :
    ∑' d, f d = ∑' e, f (extend c e) := by
  refine ((extend_injective c).tsum_eq fun d hd => ?_).symm
  by_contra hn
  refine hd (hf d fun Y w => ?_)
  have : ∃ j, c.chunkRetained j ∧ d j ≠ 0 := by
    by_contra h
    push Not at h
    refine hn ⟨fun j => d j.1, funext fun j => ?_⟩
    by_cases hj : c.chunkRetained j
    · rw [extend_retained c _ j hj, h j hj]
    · exact extend_free c _ ⟨j,hj⟩
  obtain ⟨j, hj, hd'⟩ := this
  unfold nuisanceMass
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hd']), zero_mul, zero_mul]

theorem scaled_eq_sum (c : FiniteChartCode) (m : ℕ) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c)
    (hfin : ∀ Y i, IsFiniteMeasure (layer c m P Y i)) :
    scaledNuisance c m P a = Measure.sum fun e : Free c → ℤ => Measure.sum
      fun Y : Fin c.firsts → ℤ => fibreWeight c P a e Y •
        (Measure.pi (layer c m P Y)).map fun s => join c (coord c P e Y, s) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hcut := (recordCut_continuous c m).measurable.ennreal_ofReal
  have hj : ∀ z, Measurable fun s : Sweeps c => join c (z, s) := fun z =>
    ((join_continuous c).comp (Continuous.prodMk_right z)).measurable
  rw [scaledNuisance, lintegral_withDensity_eq_lintegral_mul _ hcut hg,
    lintegral_map (hcut.mul hg) (nuisanceRecord_measurable c P), lintegral_smul_measure,
    S13.atomicLaw, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, lintegral_sum_measure, smul_eq_mul,
    Pi.mul_apply]
  rw [← ENNReal.tsum_mul_left, ENNReal.tsum_prod', extend_support c P a _ fun d hd => by
    simp [hd]]
  refine tsum_congr fun e => ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun Y => ?_
  have := hfin Y
  rw [lintegral_map hg (hj _)]
  have hpi : Measure.pi (layer c m P Y) = Measure.sum fun w : Fin c.key.schema.sweeps →
      List S08.RawMove => (∏ i, atomMass c m P Y i (w i)) •
        Measure.dirac fun i => wordPoint P (w i) :=
    @pi_sum_dirac _ _ _ _ _ (atomMass c m P Y) (fun _ => wordPoint P) this
  rw [hpi, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  have hd : ∫⁻ s, g (join c (coord c P e Y, s)) ∂Measure.dirac (fun i => wordPoint P (w i)) =
      g (join c (coord c P e Y, fun i => wordPoint P (w i))) :=
    lintegral_dirac' _ (hg.comp (hj _))
  rw [lintegral_smul_measure, hd, smul_eq_mul, join_record,
    ← mul_assoc (fibreWeight c P a e Y), ← mass_split c m hP a e Y w]
  ring

theorem scaled_finite (c : FiniteChartCode) (m : ℕ) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c) :
    IsFiniteMeasure (scaledNuisance c m P a) := by
  refine ⟨(scaled_mass_le c m P a).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
  have := P562.nuisanceMass_total_lt_top raw_law c P hP a
  rwa [P309.atomicLaw_univ] at this

/-- Mean of a test over the sweeps, for given integers. -/
def sweepMean (c : FiniteChartCode) (m : ℕ) (P : ℝ) (g : NuisanceRecord c →ᵇ ℝ)
    (e : Free c → ℤ) (Y : Fin c.firsts → ℤ) : ℝ :=
  ∫ s, g (join c (coord c P e Y, s)) ∂Measure.pi (layer c m P Y)

theorem scaled_expand (c : FiniteChartCode) (m : ℕ) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c)
    (hfin : ∀ Y i, IsFiniteMeasure (layer c m P Y i)) (g : NuisanceRecord c →ᵇ ℝ) :
    ∫ n, g n ∂scaledNuisance c m P a = scaleReal c P * ∑' e : Free c → ℤ,
      ∑' Y : Fin c.firsts → ℤ, if rowMap c Y + freeMap c e = base c a then
        Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P)) *
          Real.exp (-(∑ i, ((Y i : ℝ) / P) ^ 2) / 2) * sweepMean c m P g e Y else 0 := by
  have hj : ∀ z, Measurable fun s : Sweeps c => join c (z, s) := fun z =>
    ((join_continuous c).comp (Continuous.prodMk_right z)).measurable
  have h0 : 0 < P := by linarith
  have hs : 0 ≤ scaleReal c P := by unfold scaleReal; positivity
  have := scaled_finite c m hP a
  have hi := bdd_int (scaledNuisance c m P a) g
  rw [scaled_eq_sum c m hP a hfin] at hi ⊢
  rw [integral_sum_measure hi, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  rw [integral_sum_measure (hi.mono_measure (Measure.le_sum (fun e : Free c → ℤ => Measure.sum
    fun Y : Fin c.firsts → ℤ => fibreWeight c P a e Y •
      (Measure.pi (layer c m P Y)).map fun s => join c (coord c P e Y, s)) e)), ← tsum_mul_left]
  refine tsum_congr fun Y => ?_
  rw [integral_smul_measure, integral_map (hj _).aemeasurable
    g.continuous.measurable.aestronglyMeasurable, smul_eq_mul, fibreWeight]
  by_cases h : rowMap c Y + freeMap c e = base c a
  · rw [ite_eq_left h, ite_eq_left h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs,
      ENNReal.toReal_ofReal (by unfold weight; positivity), mul_assoc]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]; simp

end CriticalFK.P1429
