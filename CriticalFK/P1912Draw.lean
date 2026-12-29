import CriticalFK.P1640Pick
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! P1912: **redraw by total variation.** Random variables whose laws are bounded by given laws up to summable errors can be changed at finitely many
places (almost surely) so that they have exactly the given laws. No density of the given law is needed (compare `P1640.pick_law`). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P1912

/-- One place: a common part of the two laws and the rest. -/
theorem common_part {E : Type*} [MeasurableSpace E] (ν l : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure l] {ε : ℝ≥0∞}
    (h : ∀ A, MeasurableSet A → ν A ≤ l A + ε) :
    ∃ (D : E → ℝ≥0∞) (ρ : Measure E), Measurable D ∧ (∀ e, D e ≤ 1) ∧ IsProbabilityMeasure ρ ∧
      (∀ A, MeasurableSet A → ∫⁻ e in A, D e ∂ν + (∫⁻ e, (1 - D e) ∂ν) * ρ A = l A) ∧ ∫⁻ e, (1 - D e) ∂ν ≤ ε := by
  classical
  let q := l.rnDeriv ν
  have hq : Measurable q := Measure.measurable_rnDeriv l ν
  let D : E → ℝ≥0∞ := fun e => min 1 (q e)
  have hD : Measurable D := measurable_const.min hq
  have hD1 : ∀ e, D e ≤ 1 := fun e => min_le_left _ _
  have hdec : l = l.singularPart ν + ν.withDensity q := Measure.haveLebesgueDecomposition_add l ν
  -- the rest
  let rs : Measure E := l.singularPart ν + ν.withDensity fun e => q e - 1
  have hsum : ∀ A, MeasurableSet A → ∫⁻ e in A, D e ∂ν + rs A = l A := by
    intro A hA
    conv_rhs => rw [hdec]
    simp only [rs, Measure.add_apply, withDensity_apply _ hA]
    rw [add_left_comm, ← lintegral_add_left hD]
    congr 1
    refine lintegral_congr fun e => ?_
    simp only [D]
    rcases le_total 1 (q e) with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
  have hDu : ∫⁻ e, D e ∂ν + ∫⁻ e, (1 - D e) ∂ν = 1 := by
    rw [← lintegral_add_left hD]
    simp [add_tsub_cancel_of_le (hD1 _)]
  have hDt : ∫⁻ e, D e ∂ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hDu.le)
  have hrs : rs univ = ∫⁻ e, (1 - D e) ∂ν := by
    have h1 := hsum univ .univ
    rw [Measure.restrict_univ, measure_univ (μ := l)] at h1
    exact (ENNReal.add_right_inj hDt).1 (h1.trans hDu.symm)
  have hrst : rs univ ≠ ⊤ := by
    rw [hrs]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hDu.le)
  -- its mass is small
  have hsmall : ∫⁻ e, (1 - D e) ∂ν ≤ ε := by
    obtain ⟨S, hS, h1, h2⟩ := Measure.mutuallySingular_singularPart l ν
    let A := S ∩ {e | q e < 1}
    have hA : MeasurableSet A := hS.inter (measurableSet_lt hq measurable_const)
    have e1 : l A = ∫⁻ e in A, q e ∂ν := by
      conv_lhs => rw [hdec]
      rw [Measure.add_apply, measure_mono_null inter_subset_left h1, zero_add, withDensity_apply _ hA]
    have e2 : ∫⁻ e, (1 - D e) ∂ν = ∫⁻ e in A, (1 - q e) ∂ν := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr_ae ?_
      have h3 : ∀ᵐ e ∂ν, e ∈ S := by rw [ae_iff]; exact h2
      filter_upwards [h3] with e he
      by_cases h : q e < 1
      · rw [indicator_of_mem (show e ∈ A from ⟨he, h⟩)]; simp only [D, min_eq_right h.le]
      · rw [indicator_of_notMem fun h' => h h'.2]; simp only [D, min_eq_left (not_lt.1 h), tsub_self]
    have e3 : ∫⁻ e in A, q e ∂ν + ∫⁻ e in A, (1 - q e) ∂ν = ν A := by
      rw [← lintegral_add_left hq, ← setLIntegral_one]
      exact setLIntegral_congr_fun hA fun e he => add_tsub_cancel_of_le he.2.le
    have h4 := h A hA
    rw [← e3, e1] at h4
    rw [e2]
    refine (ENNReal.add_le_add_iff_left ?_).1 h4
    rw [← e1]; exact measure_ne_top _ _
  by_cases h0 : rs univ = 0
  · refine ⟨D, ν, hD, hD1, inferInstance, fun A hA => ?_, hsmall⟩
    rw [← hrs, h0, zero_mul, ← hsum A hA, measure_mono_null (subset_univ A) h0]
  · refine ⟨D, (rs univ)⁻¹ • rs, hD, hD1, IsProbabilityMeasure.mk ?_, fun A hA => ?_, hsmall⟩
    · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hrst]
    · rw [← hrs, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 hrst, one_mul, hsum A hA]

/-- One place: the variable is kept below the level, else replaced. -/
theorem redraw_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → E} (hY : Measurable Y)
    (l : Measure E) [IsProbabilityMeasure l] {ε : ℝ≥0∞} (h : ∀ A, MeasurableSet A → μ (Y ⁻¹' A) ≤ l A + ε) :
    ∃ (K : Set (Ω × E × I)) (ρ : Measure E), MeasurableSet K ∧ IsProbabilityMeasure ρ ∧ (μ.prod (ρ.prod (volume : Measure I))) Kᶜ ≤ ε ∧
      ∀ X : Ω × E × I → E, Measurable X → (∀ t ∈ K, X t = Y t.1) → (∀ t ∉ K, X t = t.2.1) →
        (μ.prod (ρ.prod (volume : Measure I))).map X = l := by
  have pY : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  obtain ⟨D, ρ, hD, hD1, hρ, h1, h2⟩ := common_part (μ.map Y) l (ε := ε) fun A hA => by rw [Measure.map_apply hY hA]; exact h A hA
  have hDY : Measurable fun w => D (Y w) := hD.comp hY
  let K : Set (Ω × E × I) := {t | ENNReal.ofReal t.2.2 < D (Y t.1)}
  have hK : MeasurableSet K :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd.snd)) (hDY.comp measurable_fst)
  have mS : ∀ w, MeasurableSet {u : I | ENNReal.ofReal u < D (Y w)} := fun w =>
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_subtype_coe) measurable_const
  have hb : ∀ w, (volume : Measure I) {u : I | ENNReal.ofReal u < D (Y w)} = D (Y w) := fun w => by
    rw [P1640.below, min_eq_right (hD1 _)]
  have hb' : ∀ w, (volume : Measure I) {u : I | ENNReal.ofReal u < D (Y w)}ᶜ = 1 - D (Y w) := fun w => by
    rw [prob_compl_eq_one_sub (mS w), hb]
  have e0 : ∫⁻ e, (1 - D e) ∂μ.map Y = ∫⁻ w, (1 - D (Y w)) ∂μ :=
    lintegral_map (show Measurable fun e => 1 - D e from measurable_const.sub hD) hY
  refine ⟨K, ρ, hK, hρ, ?_, fun X hX hX1 hX2 => ?_⟩
  · rw [Measure.prod_apply hK.compl]
    refine le_trans (le_of_eq ?_) h2
    rw [e0]
    refine lintegral_congr fun w => ?_
    have e : Prod.mk w ⁻¹' Kᶜ = univ ×ˢ {u : I | ENNReal.ofReal u < D (Y w)}ᶜ := by ext ⟨a, u⟩; simp [K]
    rw [e, Measure.prod_prod, measure_univ, one_mul, hb']
  · ext A hA
    rw [Measure.map_apply hX hA, Measure.prod_apply (hX hA), ← h1 A hA, setLIntegral_map hA hD hY, ← lintegral_indicator (hY hA),
      e0, ← lintegral_mul_const _ (show Measurable fun w => 1 - D (Y w) from measurable_const.sub hDY),
      ← lintegral_add_left (hDY.indicator (hY hA))]
    refine lintegral_congr fun w => ?_
    have e : Prod.mk w ⁻¹' (X ⁻¹' A) = ({a | Y w ∈ A} ×ˢ {u : I | ENNReal.ofReal u < D (Y w)}) ∪ (A ×ˢ {u : I | ENNReal.ofReal u < D (Y w)}ᶜ) := by
      ext ⟨a, u⟩
      by_cases hu : ENNReal.ofReal u < D (Y w)
      · have := hX1 (w, a, u) hu
        simp [this, hu]
      · have := hX2 (w, a, u) hu
        simp [this, hu]
    rw [e, measure_union ?_ (hA.prod (mS w).compl), Measure.prod_prod, Measure.prod_prod, hb, hb', mul_comm (ρ A)]
    · congr 1
      by_cases hw : Y w ∈ A <;> simp [hw]
    · rw [Set.disjoint_left]
      rintro ⟨a, b⟩ ⟨-, h1⟩ ⟨-, h2⟩
      exact h2 h1

/-- **Redraw at all places.** -/
theorem redraw_all {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → E}
    (hY : ∀ j, Measurable (Y j)) (l : ℕ → Measure E) (hl : ∀ j, IsProbabilityMeasure (l j)) {ε : ℕ → ℝ≥0∞} (hε : ∑' j, ε j ≠ ⊤)
    (h : ∀ j A, MeasurableSet A → μ (Y j ⁻¹' A) ≤ l j A + ε j) :
    ∃ (W : Type) (_ : MeasurableSpace W) (ρ : Measure W) (K : ℕ → Set (Ω × W)) (X : ℕ → Ω × W → E), IsProbabilityMeasure ρ ∧
      (∀ j, MeasurableSet (K j)) ∧ (∀ j, Measurable (X j)) ∧ (∀ j, (μ.prod ρ).map (X j) = l j) ∧ (∀ j, ∀ t ∈ K j, X j t = Y j t.1) ∧
      ∀ᵐ t ∂μ.prod ρ, ∀ᶠ j in atTop, t ∈ K j := by
  classical
  choose K ρ hK hρ h1 h2 using fun j => redraw_one (hY j) (l j) (h j)
  let P : Measure (ℕ → E × I) := Measure.infinitePi fun j => (ρ j).prod (volume : Measure I)
  have hp : ∀ j, MeasurePreserving (fun t : Ω × (ℕ → E × I) => (t.1, t.2 j)) (μ.prod P) (μ.prod ((ρ j).prod (volume : Measure I))) := fun j =>
    (MeasurePreserving.id μ).prod (measurePreserving_eval_infinitePi (fun j => (ρ j).prod (volume : Measure I)) j)
  let X : ℕ → Ω × E × I → E := fun j t => if t ∈ K j then Y j t.1 else t.2.1
  have hX : ∀ j, Measurable (X j) := fun j => Measurable.ite (hK j) ((hY j).comp measurable_fst) measurable_snd.fst
  refine ⟨ℕ → E × I, inferInstance, P, fun j => (fun t => (t.1, t.2 j)) ⁻¹' K j, fun j t => X j (t.1, t.2 j), inferInstance,
    fun j => (hp j).measurable (hK j), fun j => (hX j).comp (hp j).measurable, fun j => ?_, fun j t ht => ite_eq_left ht, ?_⟩
  · have e := h2 j (X j) (hX j) (fun t ht => ite_eq_left ht) (fun t ht => ite_eq_right ht)
    rw [← e, ← (hp j).map_eq, Measure.map_map (hX j) (hp j).measurable]
    rfl
  · have hs : ∑' j, (μ.prod P) ((fun t : Ω × (ℕ → E × I) => (t.1, t.2 j)) ⁻¹' (K j)ᶜ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hε (ENNReal.tsum_le_tsum fun j => ?_)
      rw [(hp j).measure_preimage (hK j).compl.nullMeasurableSet]
      exact h1 j
    filter_upwards [ae_eventually_notMem hs] with t ht
    filter_upwards [ht] with j hj
    exact not_not.1 hj

end CriticalFK.P1912
#print axioms CriticalFK.P1912.redraw_all
