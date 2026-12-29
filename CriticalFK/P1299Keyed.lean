import CriticalFK.P1299Main
import CriticalFK.P1299Keys

/-! The Gaussian fibre theorem for the law of a marked map which is seen through a countable key
and weighted by a function v of the payloads. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1299

variable {Z : Type*} [MeasurableSpace Z] {A : Type} [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {s : X → ι → ℝ}

/-- The law of the pair, weighted by v. -/
def weighted (μ : Measure Z) (v : Z → ℝ) (g : Z → X × (ι → ℝ)) : Measure (X × (ι → ℝ)) :=
  (μ.withDensity fun z => ENNReal.ofReal (v z)).map g

omit [Fintype ι] [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem weighted_integral [Countable ι] {μ : Measure Z} {v : Z → ℝ} {g : Z → X × (ι → ℝ)}
    (hv : Measurable v) (h0 : ∀ z, 0 ≤ v z) (hg : Measurable g) {f : X × (ι → ℝ) → ℝ}
    (hf : Measurable f) : ∫ p, f p ∂weighted μ v g = ∫ z, v z * f (g z) ∂μ := by
  unfold weighted
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hv.ennreal_ofReal
      (.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (h0 z), smul_eq_mul]

omit [Fintype ι] [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem weighted_le {μ : Measure Z} {v : Z → ℝ} {g : Z → X × (ι → ℝ)}
    (h1 : ∀ z, v z ≤ 1) (hg : Measurable g) : weighted μ v g ≤ μ.map g := by
  refine Measure.map_mono ?_ hg
  calc _ ≤ μ.withDensity 1 := withDensity_mono (.of_forall fun z => by
          simpa using ENNReal.ofReal_le_one.2 (h1 z))
    _ = μ := withDensity_one

variable {μ : ℕ → Measure Z} {key : ℕ → Z → A} {R : ℕ → Measure A}
  {pair : ℕ → A → X × (ι → ℝ)} {v : ℕ → Z → ℝ} {w : ℕ → A → ℝ}

theorem keyed_fibres (hs : Continuous s) [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (R j)]
    (hkey : ∀ j, Measurable (key j)) {B : ℝ} (hB : ∀ j, (μ j).real univ ≤ B)
    (hv : ∀ j, Measurable (v j)) (hv0 : ∀ j z, 0 ≤ v j z) (hv1 : ∀ j z, v j z ≤ 1)
    (hw0 : ∀ j k, 0 ≤ w j k) (hw1 : ∀ j k, w j k ≤ 1)
    (hF : ∀ (C : ℝ) (G : ℕ → A → ℝ), (∀ j k, |G j k| ≤ C) → Tendsto (fun j =>
      ∫ z, G j (key j z) * v j z ∂μ j - ∫ z, G j (key j z) * w j (key j z) ∂μ j) atTop (𝓝 0))
    (hL : ∀ K > 0, ∀ M > 0, ∀ ε > 0, ∃ G : X →ᵇ ℝ, (∀ x, 0 ≤ G x) ∧ ∀ᶠ j in atTop,
      ∫ k in {k | pair j k ∈ tube s K}, |(cap ((μ j).map (key j)) (R j) M k).toReal -
        min (G (pair j k).1 * gaussRatio (s (pair j k).1) (pair j k).2) M| ∂R j ≤ ε)
    (hE : ∀ ε > 0, ∃ M > 0, ∀ᶠ j in atTop,
      ((μ j).map (key j)).real {k | ENNReal.ofReal M < (μ j).map (key j) {k} / R j {k}} ≤ ε)
    (hR : ∀ (h : ι → ℝ) (q : (X × (ι → ℝ)) →ᵇ ℝ) (K : ℝ),
      (∀ p : X × (ι → ℝ), (∃ i, K < |p.2 i|) → q p = 0) → Tendsto (fun j =>
        ∫ k, w j k * q (pair j k) ∂R j - ∫ k, w j k * (q ((pair j k).1, (pair j k).2 + h) *
          stdRatio h (pair j k).2) ∂R j) atTop (𝓝 0))
    (hT : ∀ ε > 0, ∃ K > 0, ∀ᶠ j in atTop,
      ((μ j).map (key j)).real {k | pair j k ∉ tube s K} ≤ ε)
    {f : X × (ι → ℝ) → ℝ} (hf : Continuous f) (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1) :
    Tendsto (fun j => ∫ z, v j z * (f (pair j (key j z)) -
      mean (s (pair j (key j z)).1) fun y => f ((pair j (key j z)).1, y)) ∂μ j) atTop (𝓝 0) := by
  have hpk : ∀ j, Measurable fun z => pair j (key j z) := fun j =>
    (measurable_of_countable (pair j)).comp (hkey j)
  let m : ℕ → Measure (X × (ι → ℝ)) := fun j => weighted (μ j) (v j) fun z => pair j (key j z)
  have hle : ∀ j, m j ≤ (μ j).map fun z => pair j (key j z) := fun j => weighted_le (hv1 j) (hpk j)
  have hfin : ∀ j, IsFiniteMeasure (m j) := fun j => isFiniteMeasure_of_le _ (hle j)
  have hαf : ∀ j, IsFiniteMeasure ((μ j).map (key j)) := fun j => inferInstance
  have hint : ∀ j {g : X × (ι → ℝ) → ℝ}, Measurable g →
      ∫ p, g p ∂m j = ∫ z, v j z * g (pair j (key j z)) ∂μ j := fun j g hg =>
    weighted_integral (hv j) (hv0 j) (hpk j) hg
  have hreal : ∀ j {S : Set (X × (ι → ℝ))}, MeasurableSet S →
      (m j).real S ≤ ((μ j).map (key j)).real {k | pair j k ∈ S} := by
    intro j S hS
    refine ENNReal.toReal_mono (measure_ne_top _ _) ((hle j S).trans ?_)
    rw [Measure.map_apply (hpk j) hS, Measure.map_apply (hkey j) (to_countable _).measurableSet]
    exact le_rfl
  have htube : ∀ K, MeasurableSet (tube s K) := by
    intro K
    have hsi : ∀ i, Measurable fun p : X × (ι → ℝ) => s p.1 i := fun i =>
      (((continuous_apply i).comp hs).comp continuous_fst).measurable
    have hzi : ∀ i, Measurable fun p : X × (ι → ℝ) => |p.2 i| := fun i =>
      (((continuous_apply i).comp continuous_snd).abs).measurable
    have e : tube s K = ⋂ i, {p | K⁻¹ ≤ s p.1 i} ∩ ({p | s p.1 i ≤ K} ∩ {p | |p.2 i| ≤ K}) := by
      ext p; simp [tube]
    rw [e]
    exact MeasurableSet.iInter fun i => (measurableSet_le measurable_const (hsi i)).inter
      ((measurableSet_le (hsi i) measurable_const).inter
        (measurableSet_le (hzi i) measurable_const))
  have hQ : ShiftBound s m := by
    intro K hK h q hc hq0 hq ⟨C, hC⟩ ε hε
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · refine .of_forall fun j => ?_
      simp only [integral_of_isEmpty, zero_add]
      exact hε.le
    have hC0 : 0 ≤ C := (hq0 (x, 0)).trans (hC _)
    let D := C * Real.exp (∑ i, (K + ‖h‖) * (K + ‖h‖) * |h i|)
    have hq' : ∀ p : X × (ι → ℝ), 0 ≤ q (p.1, p.2 + h) * ratio (s p.1) h p.2 := fun p =>
      mul_nonneg (hq0 _) (ratio_pos _ _ _).le
    have hqD : ∀ p : X × (ι → ℝ), q (p.1, p.2 + h) * ratio (s p.1) h p.2 ≤ D := shifted_bound hK h hq0 hq hC
    have a1 := hF D (fun j k => q ((pair j k).1, (pair j k).2 + h) *
      ratio (s (pair j k).1) h (pair j k).2) fun j k => by
        rw [abs_of_nonneg (hq' _)]; exact hqD _
    have a2 := hF C (fun j k => q (pair j k)) fun j k => by
        rw [abs_of_nonneg (hq0 _)]; exact hC _
    have a3 := key_shift (α := fun j => (μ j).map (key j)) (R := R) (pair := pair) (w := w) hs
      hw0 hw1 hL hE hR hK h hc hq0 hq hC0 hC (ε := ε / 3) (by positivity)
    have e : ∀ j (g : A → ℝ), ∫ k, w j k * g k ∂(μ j).map (key j) =
        ∫ z, g (key j z) * w j (key j z) ∂μ j := fun j g => by
      rw [integral_map (hkey j).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun z => mul_comm _ _)
    filter_upwards [a3, Metric.tendsto_nhds.1 a1 (ε / 3) (by positivity),
      Metric.tendsto_nhds.1 a2 (ε / 3) (by positivity)] with j b3 b1 b2
    have hrc : Measurable fun p : X × (ι → ℝ) => q (p.1, p.2 + h) * ratio (s p.1) h p.2 := by
      refine (hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).measurable.mul ?_
      unfold ratio
      refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_).neg
      exact (((measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)).mul
        measurable_const).add measurable_const).div (measurable_const.mul
        (((continuous_apply i).comp hs).measurable.comp measurable_fst))
    rw [hint j hrc, hint j hc.measurable]
    rw [e j fun k => q ((pair j k).1, (pair j k).2 + h) * ratio (s (pair j k).1) h (pair j k).2,
      e j fun k => q (pair j k)] at b3
    rw [Real.dist_eq, sub_zero] at b1 b2
    have c1 := (abs_lt.1 b1).2
    have c2 := (abs_lt.1 b2).1
    simp only [mul_comm (v j _)]
    linarith
  have hm := gaussian_fibres (m := m) hs (B := B) (fun j => ?_) (fun ε hε => ?_) hQ hf h0 h1
  · refine hm.congr fun j => hint j ?_
    exact (hf.sub ((mean_continuous hs hf (C := 1) fun p => by
      rw [abs_of_nonneg (h0 p)]; exact h1 p).comp continuous_fst)).measurable
  · refine (hreal j MeasurableSet.univ).trans ?_
    simp only [mem_univ, ofPred_true, map_measureReal_apply (hkey j) MeasurableSet.univ,
      preimage_univ]
    exact hB j
  · obtain ⟨K, hK, h⟩ := hT ε hε
    exact ⟨K, hK, h.mono fun j hj => (hreal j (htube K).compl).trans hj⟩

#print axioms keyed_fibres
end CriticalFK.P1299
