import CriticalFK.P40ScaleMoment
import QuantumZipper.Proofs.Probability.KolmN

/-!
# Circle averages of the whole-plane GFF along every mollifier scale, for every circle

For a whole-plane GFF `X` (LQGMetric `IsWholePlaneGFF`),
almost surely, simultaneously for every circle `∂B(w, ρ)`, `ρ > 0`:

* the scale-`s` mollified circle averages `mollAvgS (X ω) s w ρ` converge to the circle average
  `circleAvg (X ω) ρ w` as `s → 0⁺` along the **continuum** of scales (not only along `2^{-n}`);
* `(ρ, w) ↦ circleAvg (X ω) ρ w` is continuous on `(0, ∞) × ℂ`

(`ae_tendsto_mollAvgS_circleAvg`). This is what makes the circle averages of `X(r · + z)` equal to
the rescaled circle averages of `X` for every `r > 0` at once.

Proof (Kolmogorov–Čentsov in four parameters, QuantumZipper `KolmN`): the process
`q ↦ mollAvgS X |q₀| (q₁ + i q₂) e^{q₃}` (`q₀ ≠ 0`), extended by the circle average at `q₀ = 0`,
has Gaussian increments with variance `≤ C_R ‖q − q'‖` on the box `[−R, R]⁴`
(`logCov_circDiffS_le`; at `q₀ = 0` by Fatou from the a.s. dyadic convergence), hence tenth
moments `≤ K_R ‖q − q'‖⁵` and a continuous modification `Y`. On `{q₀ ≠ 0}` the process itself is
continuous (`continuousOn_mollAvgS`), so a.s. it equals `Y` there (agreement on a countable dense
set); letting `q₀ → 0` gives the claim. Source: Duplantier–Sheffield arXiv:0808.1560 Prop. 3.1
(continuity of the circle-average process; the mollified version is the same chaining argument).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real

namespace CriticalFK.P40.Scale

open LQGMetric LQGMetric.CircleAvg QuantumZipper QuantumZipper.KolmD QuantumZipper.KolmG

/-! ## Absolute moments of centred Gaussians -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → DistC}


/-! ## The almost sure statement -/

/-- rational points with nonzero first coordinate -/
def kDense : Set (Fin 4 → ℝ) :=
  {q | q 0 ≠ 0 ∧ ∀ i, q i ∈ Set.range ((↑) : ℚ → ℝ)}

lemma kDense_countable : kDense.Countable := by
  have : kDense ⊆ Set.range (fun r : Fin 4 → ℚ => fun i => (r i : ℝ)) := by
    intro q hq
    choose r hr using hq.2
    exact ⟨r, funext hr⟩
  exact (Set.countable_range _).mono this

lemma dense_ratPoints : Dense {q : Fin 4 → ℝ | ∀ i, q i ∈ Set.range ((↑) : ℚ → ℝ)} := by
  have h : {q : Fin 4 → ℝ | ∀ i, q i ∈ Set.range ((↑) : ℚ → ℝ)} =
      Set.pi Set.univ fun _ => Set.range ((↑) : ℚ → ℝ) := by
    ext q; simp
  rw [h]
  exact dense_pi Set.univ fun _ _ => Rat.denseRange_cast

lemma subset_closure_kDense : {q : Fin 4 → ℝ | q 0 ≠ 0} ⊆ closure kDense := by
  have hopen : IsOpen {q : Fin 4 → ℝ | q 0 ≠ 0} :=
    isOpen_ne_fun (continuous_apply 0) continuous_const
  have := dense_ratPoints.open_subset_closure_inter hopen
  refine this.trans (closure_mono fun q hq => ⟨hq.1, hq.2⟩)

omit [MeasurableSpace Ω] in
lemma continuousOn_kProc (ω : Ω) :
    ContinuousOn (fun q => kProc X q ω) {q : Fin 4 → ℝ | q 0 ≠ 0} := by
  have hm := continuousOn_mollAvgS (X ω)
  have hφ : ContinuousOn (fun q : Fin 4 → ℝ => (kS q, kW q, kR q)) {q | q 0 ≠ 0} := by
    refine Continuous.continuousOn ?_
    unfold kS kW kR
    refine ((continuous_apply 0).abs).prodMk (Continuous.prodMk ?_
      (Real.continuous_exp.comp (continuous_apply 3)))
    have e : (fun q : Fin 4 → ℝ => (⟨q 1, q 2⟩ : ℂ)) =
        fun q => (q 1 : ℂ) + (q 2 : ℂ) * Complex.I := by
      funext q; exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  refine (hm.comp hφ fun q hq => ⟨kS_pos hq, mem_univ _⟩).congr fun q hq => ?_
  simp only [kProc, show q 0 ≠ 0 from hq, ↓reduceIte, Function.comp_apply]

/-- **Circle averages along every mollifier scale.** For a whole-plane GFF, almost surely,
`(ρ, w) ↦ circleAvg (X ω) ρ w` is continuous on `(0, ∞) × ℂ`, and for every `ρ > 0` and `w` the
scale-`s` mollified circle averages converge to `circleAvg (X ω) ρ w` as `s → 0⁺`. -/
theorem ae_tendsto_mollAvgS_circleAvg (hX : IsWholePlaneGFF X P) :
    ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℂ => circleAvg (X ω) p.1 p.2) (Ioi 0 ×ˢ univ) ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ w : ℂ,
        Tendsto (fun s => mollAvgS (X ω) s w ρ) (𝓝[>] 0) (𝓝 (circleAvg (X ω) ρ w)) := by
  have := hX.gaussian.isProbabilityMeasure
  obtain ⟨Y, hYc, hYZ, -⟩ := KolmN.exists_continuous_modification_N
    (Z := kProc X) (fun q => (measurable_kProc hX q).aemeasurable) (p := 2 * 5)
    (by norm_num) (a := 5) (by norm_num) (momentBound_kProc hX)
  have hcount : Countable kDense := kDense_countable.to_subtype
  have hagree : ∀ᵐ ω ∂P, ∀ q : kDense, Y q ω = kProc X q ω :=
    ae_all_iff.2 fun q => hYZ q
  filter_upwards [hagree] with ω hω
  -- `Y = kProc` on `{q₀ ≠ 0}`
  have heq : EqOn (fun q => Y q ω) (fun q => kProc X q ω) {q : Fin 4 → ℝ | q 0 ≠ 0} := by
    refine EqOn.of_subset_closure (s := kDense) (fun q hq => hω ⟨q, hq⟩)
      (hYc ω).continuousOn (continuousOn_kProc ω) (fun q hq => hq.1) subset_closure_kDense
  -- parametrization of a circle at scale `s`
  set pt : ℝ → ℝ → ℂ → Fin 4 → ℝ := fun s ρ w => ![s, w.re, w.im, Real.log ρ] with hpt
  have hkS : ∀ s ρ w, kS (pt s ρ w) = |s| := fun s ρ w => rfl
  have hkW : ∀ s ρ w, kW (pt s ρ w) = w := fun s ρ w => by simp [kW, hpt]
  have hkR : ∀ s ρ w, 0 < ρ → kR (pt s ρ w) = ρ := fun s ρ w hρ => by
    simp [kR, hpt, Real.exp_log hρ]
  have hval : ∀ s ρ w, 0 < s → 0 < ρ → mollAvgS (X ω) s w ρ = Y (pt s ρ w) ω := by
    intro s ρ w hs hρ
    have hne : pt s ρ w 0 ≠ 0 := by simp [hpt, hs.ne']
    have h1 := heq hne
    simp only at h1
    rw [h1]
    simp only [kProc, hne, ↓reduceIte, hkS, abs_of_pos hs, hkW, hkR s ρ w hρ]
  have hcs : ∀ ρ w, Continuous fun s => pt s ρ w := by
    intro ρ w
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [hpt] <;> fun_prop
  have hlimY : ∀ ρ w, Tendsto (fun s => Y (pt s ρ w) ω) (𝓝 0) (𝓝 (Y (pt 0 ρ w) ω)) :=
    fun ρ w => ((hYc ω).comp (hcs ρ w)).tendsto 0
  have hcirc : ∀ ρ : ℝ, 0 < ρ → ∀ w, circleAvg (X ω) ρ w = Y (pt 0 ρ w) ω := by
    intro ρ hρ w
    apply circleAvg_eq_of_tendsto
    have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity))
    refine ((hlimY ρ w).mono_left nhdsWithin_le_nhds |>.comp ht).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← hval _ ρ w (by positivity) hρ, mollAvgS_dyadic]
  refine ⟨?_, fun ρ hρ w => ?_⟩
  · have hc0 : ContinuousOn (fun p : ℝ × ℂ => pt 0 p.1 p.2) (Ioi 0 ×ˢ univ) := by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact continuousOn_const
      · exact (Complex.continuous_re.comp continuous_snd).continuousOn
      · exact (Complex.continuous_im.comp continuous_snd).continuousOn
      · exact (Real.continuousOn_log.comp continuous_fst.continuousOn fun p hp =>
          (ne_of_gt (show (0 : ℝ) < p.1 from hp.1))).congr fun p _ => rfl
    refine ((hYc ω).comp_continuousOn hc0).congr fun p hp => ?_
    exact hcirc p.1 hp.1 p.2
  · rw [hcirc ρ hρ w]
    refine ((hlimY ρ w).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hval s ρ w hs hρ).symm

end CriticalFK.P40.Scale
