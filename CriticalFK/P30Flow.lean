import CriticalFK.P30Clock
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Count

/-! P30: the arclength measure is a measurable function of a rectifiable curve; traffic. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem measurable_variation (S : Set Time) : Measurable (fun γ : Curve X => eVariationOn γ S) := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun p => Continuous.lowerSemicontinuous ?_
  refine continuous_finsetSum _ fun i _ => ?_
  exact (ContinuousEvalConst.continuous_eval_const _).edist
    (ContinuousEvalConst.continuous_eval_const _)

/-- Closed dyadic cells. -/
def ccell (n k : ℕ) : Set Time := {t | (k : ℝ) / 2 ^ n ≤ t ∧ (t : ℝ) ≤ (k + 1) / 2 ^ n}

theorem isCompact_ccell (n k : ℕ) : IsCompact (ccell n k) :=
  IsClosed.isCompact ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const))

open Classical in
/-- The union of the cells whose closure is mapped into `B`. -/
def good (γ : Curve X) (B : Set X) (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n + 1)).filter fun k => MapsTo γ (ccell n k) B

omit [MeasurableSpace X] [BorelSpace X] in
theorem count_mono_lim (γ : Curve X) {G : ℕ → Set Time} (hG : Monotone G) (x : X) :
    multOn γ (⋃ n, G n) x = ⨆ n, multOn γ (G n) x := by
  let _ : MeasurableSpace Time := ⊤
  have h : ∀ S : Set Time, multOn γ S x = Measure.count (S ∩ γ ⁻¹' {x}) := fun S => by
    rw [Measure.count_apply (MeasurableSpace.measurableSet_top)]; rfl
  simp_rw [h]
  rw [iUnion_inter, Monotone.measure_iUnion]
  exact fun m n hmn => inter_subset_inter_left _ (hG hmn)

theorem idx_mem_ccell (n : ℕ) (t : Time) : t ∈ ccell n (idx n t) := by
  have := (idx_eq_iff n _ t).1 rfl; exact ⟨this.1, this.2.le⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem good_union (γ : Curve X) (B : Set X) (n : ℕ) :
    (⋃ k ∈ good γ B n, cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) =
      {t | MapsTo γ (ccell n (idx n t)) B} := by
  ext t
  simp only [mem_iUnion, good, Finset.mem_filter, exists_prop, mem_ofPred_eq, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨-, h1⟩, h2⟩; rw [(idx_eq_iff n k t).2 h2]; exact h1
  · intro h; exact ⟨idx n t, ⟨idx_lt n t, h⟩, (idx_eq_iff n _ t).1 rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem good_mono (γ : Curve X) (B : Set X) :
    Monotone fun n => {t : Time | MapsTo γ (ccell n (idx n t)) B} := by
  refine monotone_nat_of_le_succ fun n t ht s hs => ht ?_
  rw [idx_succ n t]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : 2 * ((idx (n + 1) t / 2 : ℕ) : ℝ) ≤ idx (n + 1) t := by
    exact_mod_cast (by omega : 2 * (idx (n + 1) t / 2) ≤ idx (n + 1) t)
  have h2 : (idx (n + 1) t : ℝ) + 1 ≤ 2 * ((idx (n + 1) t / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (by omega : idx (n + 1) t + 1 ≤ 2 * (idx (n + 1) t / 2) + 2)
  obtain ⟨h3, h4⟩ := hs
  rw [pow_succ, div_le_iff₀ (by positivity)] at h3
  rw [pow_succ, le_div_iff₀ (by positivity)] at h4
  constructor
  · rw [div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith

omit [MeasurableSpace X] [BorelSpace X] in
theorem good_iUnion (γ : Curve X) {B : Set X} (hB : IsOpen B) :
    (⋃ n, {t : Time | MapsTo γ (ccell n (idx n t)) B}) = γ ⁻¹' B := by
  ext t
  simp only [mem_iUnion, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨n, h⟩; exact h (idx_mem_ccell n t)
  · intro h
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hB.preimage γ.continuous) t h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, fun s hs => hb ?_⟩
    have h1 := idx_mem_ccell n t
    have e2 : ((idx n t : ℝ) + 1) / 2 ^ n = (idx n t : ℝ) / 2 ^ n + (1 / 2) ^ n := by
      rw [add_div, one_div_pow]
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have := h1.1; have := h1.2; have := hs.1; have := hs.2
    constructor <;> linarith

omit [MeasurableSpace X] [BorelSpace X] in
theorem multOn_good (γ : Curve X) (B : Set X) (n : ℕ) (x : X) :
    multOn γ {t | MapsTo γ (ccell n (idx n t)) B} x =
      ∑ k ∈ good γ B n, multOn γ (cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) x := by
  let _ : MeasurableSpace Time := ⊤
  have h : ∀ S : Set Time, multOn γ S x = Measure.count (S ∩ γ ⁻¹' {x}) := fun S => by
    rw [Measure.count_apply (MeasurableSpace.measurableSet_top)]; rfl
  simp_rw [h]
  rw [← good_union, iUnion₂_inter]
  refine measure_biUnion_finset (fun k _ l _ hkl => ?_) fun _ _ =>
    MeasurableSpace.measurableSet_top
  rw [Function.onFun, disjoint_left]
  rintro t ⟨h1, -⟩ ⟨h2, -⟩
  exact hkl (((idx_eq_iff n k t).2 h1).symm.trans ((idx_eq_iff n l t).2 h2))

theorem arcMeasure_open (γ : Curve X) {B : Set X} (hB : IsOpen B) :
    arcMeasure γ B = ⨆ n, ∑ k ∈ Finset.range (2 ^ n + 1),
      {γ : Curve X | MapsTo γ (ccell n k) B}.indicator
        (fun γ => eVariationOn γ (cell (k / 2 ^ n) ((k + 1) / 2 ^ n))) γ := by
  classical
  have h1 : arcMeasure γ B = ∫⁻ x, multOn γ (γ ⁻¹' B) x ∂Measure.hausdorffMeasure 1 := by
    rw [arcMeasure, withDensity_apply _ hB.measurableSet, ← lintegral_indicator hB.measurableSet]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      simp only [S15.multiplicity, multOn]
      congr 2; ext t; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff]
      exact ⟨fun h => ⟨h ▸ hx, h⟩, fun h => h.2⟩
    · rw [indicator_of_notMem hx]
      have : γ ⁻¹' B ∩ γ ⁻¹' {x} = ∅ := by
        ext t; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_empty_iff_false,
          iff_false]
        rintro ⟨h, rfl⟩; exact hx h
      simp [multOn, this]
  have hm : ∀ n, Measurable (multOn γ {t | MapsTo γ (ccell n (idx n t)) B}) := fun n => by
    have : multOn γ {t | MapsTo γ (ccell n (idx n t)) B} = fun x =>
        ∑ k ∈ good γ B n, multOn γ (cell (k / 2 ^ n) ((k + 1) / 2 ^ n)) x :=
      funext fun x => multOn_good γ B n x
    rw [this]; exact Finset.measurable_sum _ fun k _ => measurable_multOn γ _ _
  rw [h1, ← good_iUnion γ hB]
  simp_rw [count_mono_lim γ (good_mono γ B)]
  rw [lintegral_iSup hm fun m n hmn x => multOn_mono γ (good_mono γ B hmn) x]
  congr 1; ext n
  simp_rw [multOn_good]
  rw [lintegral_finsetSum _ fun k _ => measurable_multOn γ _ _, good, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [indicator_apply]
  simp only [mem_ofPred_eq]
  refine if_congr Iff.rfl ?_ rfl
  rw [← arcOn_univ_eq, arcOn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem measurable_arcMeasure_open {B : Set X} (hB : IsOpen B) :
    Measurable fun γ : Curve X => arcMeasure γ B := by
  simp_rw [arcMeasure_open _ hB]
  refine Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_variation _).indicator
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_ccell n k) hB).measurableSet

/-- The arclength measure is a measurable function of a rectifiable curve. -/
theorem measurable_arcMeasure :
    Measurable (fun γ : {γ : Curve X // eVariationOn γ univ < ∞} => arcMeasure γ.1) := by
  have : ∀ γ : {γ : Curve X // eVariationOn γ univ < ∞}, IsFiniteMeasure (arcMeasure γ.1) :=
    fun γ => ⟨by rw [arcMeasure_univ_eq]; exact γ.2⟩
  refine Measurable.measure_of_isPiSystem (S := {B : Set X | IsOpen B})
    BorelSpace.measurable_eq isPiSystem_isOpen
    (fun B hB => (measurable_arcMeasure_open hB).comp measurable_subtype_coe)
    ((measurable_arcMeasure_open isOpen_univ).comp measurable_subtype_coe)

theorem aemeasurable_arcMeasure (Q : Measure (Curve X))
    (h : ∀ᵐ γ : Curve X ∂Q, eVariationOn γ univ < ∞) : AEMeasurable arcMeasure Q := by
  have hR : MeasurableSet {γ : Curve X | eVariationOn γ univ < ∞} :=
    measurable_variation univ measurableSet_Iio
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact aemeasurable_restrict_of_measurable_subtype hR measurable_arcMeasure

omit [MetricSpace X] [BorelSpace X] in
theorem cauchy_schwarz (A : Measure X) {ρ σ : X → ℝ≥0∞} (hρ : Measurable ρ) (hσ : Measurable σ) :
    (∫⁻ x, ρ x * σ x ∂A) ^ 2 ≤ energy A ρ * energy A σ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq A Real.HolderConjugate.two_two hρ.aemeasurable
    hσ.aemeasurable
  simp only [ENNReal.rpow_two, Pi.mul_apply] at h
  calc _ ≤ ((energy A ρ) ^ (1 / 2 : ℝ) * (energy A σ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr; exact h
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-- **Traffic bound.** -/
theorem extremalLength_le_of_traffic {A : Measure X} {Q : Measure (Curve X)}
    [IsProbabilityMeasure Q] {Γ : Set (Curve X)} {τ : X → ℝ≥0∞} (hτ : Measurable τ)
    (hQ : AEMeasurable arcMeasure Q) (hΓ : ∀ᵐ γ ∂Q, γ ∈ Γ) (ht : traffic Q ≤ A.withDensity τ) :
    extremalLength A Γ ≤ energy A τ := by
  refine extremalLength_le fun ρ hρ => ?_
  refine le_trans ?_ (mul_comm (energy A ρ) _ ▸ cauchy_schwarz A hρ.1 hτ)
  gcongr
  calc (⨅ γ ∈ Γ, lineIntegral ρ γ) = ∫⁻ _γ, (⨅ γ ∈ Γ, lineIntegral ρ γ) ∂Q := by simp
    _ ≤ ∫⁻ γ, lineIntegral ρ γ ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [hΓ] with γ hγ using iInf₂_le γ hγ
    _ = ∫⁻ x, ρ x ∂traffic Q := (Measure.lintegral_bind hQ hρ.1.aemeasurable).symm
    _ ≤ ∫⁻ x, ρ x ∂A.withDensity τ := lintegral_mono' ht le_rfl
    _ = ∫⁻ x, ρ x * τ x ∂A := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hτ hρ.1]
        exact lintegral_congr fun x => mul_comm _ _

end CriticalFK.P30
