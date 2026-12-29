import CriticalFK.S49Statements2
import CriticalFK.P170Nest
import CriticalFK.P170Count

/-! P613: measurability of loop counts and depth classes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P613
open ST3 S49

/-- A measurable predicate on a collection and a loop gives a measurable counting measure. -/
theorem measurable_counting {N : Set (LoopCollection × Loop)} (hN : MeasurableSet N) :
    Measurable (counting N) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h := Kernel.measurable_kernel_prodMk_left (κ := P170.countingKernel)
    (hN.inter (measurable_snd hA))
  convert h using 1
  funext Γ
  rw [counting, Measure.restrict_apply hA]
  congr 1
  ext L
  simp [and_comm]

theorem measurableSet_around : MeasurableSet around :=
  P170.measurableSet_surrounds.preimage measurable_snd

theorem measurable_counting_around : Measurable (counting around) :=
  measurable_counting measurableSet_around

/-- A loop containing the second loop and surrounding the distinguished point. -/
def ancestors : Set (Loop × Loop) :=
  {p | S08.surroundsZero p.1 ∧ p.2.trace ⊆ loopInterior p.1}

theorem measurableSet_ancestors : MeasurableSet ancestors :=
  (P170.measurableSet_surrounds.preimage measurable_fst).inter
    P170.measurableSet_insidePairs

theorem depth_integral (Γ : LoopCollection) (L : Loop) :
    (depth Γ L : ℝ≥0∞) =
      ∫⁻ K, ancestors.indicator (1 : Loop × Loop → ℝ≥0∞) (K, L) ∂S08.loopCounting Γ := by
  have hm : Measurable (fun K : Loop =>
      ancestors.indicator (1 : Loop × Loop → ℝ≥0∞) (K, L)) :=
    (measurable_one.indicator measurableSet_ancestors).comp
      (measurable_id.prodMk measurable_const)
  rw [P170.count_sum hm]
  change (({i : Occurrence Γ | S08.surroundsZero (occurrenceLoop i) ∧
    L.trace ⊆ loopInterior (occurrenceLoop i)}.encard : ℝ≥0∞)) = _
  rw [← ENNReal.tsum_set_one]
  exact tsum_subtype _ (fun _ : Occurrence Γ => (1 : ℝ≥0∞))

theorem measurable_depth : Measurable (fun p : LoopCollection × Loop =>
    (depth p.1 p.2 : ℝ≥0∞)) := by
  simp_rw [depth_integral]
  exact Measurable.lintegral_kernel_prod_right'
    (κ := P170.countingKernel.comap Prod.fst measurable_fst)
    ((measurable_one.indicator measurableSet_ancestors).comp
      (measurable_snd.prodMk measurable_fst.snd))

theorem measurableSet_aroundAt (n : ℕ) : MeasurableSet (aroundAt n) := by
  have h := measurableSet_eq_fun measurable_depth (measurable_const (a := (n : ℝ≥0∞)))
  have he : {p : LoopCollection × Loop | (depth p.1 p.2 : ℝ≥0∞) = (n : ℝ≥0∞)} =
      {p | depth p.1 p.2 = n} := by
    ext p
    simpa using (ENat.toENNReal_strictMono.injective.eq_iff
      (a := depth p.1 p.2) (b := (n : ℕ∞)))
  rw [he] at h
  exact measurableSet_around.inter h

theorem measurable_counting_aroundAt (n : ℕ) : Measurable (counting (aroundAt n)) :=
  measurable_counting (measurableSet_aroundAt n)

theorem counting_apply {N : Set (LoopCollection × Loop)} (hN : MeasurableSet N)
    (Γ : LoopCollection) {A : Set Loop} (hA : MeasurableSet A) :
    counting N Γ A = ∑' i : Occurrence Γ,
      if (Γ, occurrenceLoop i) ∈ N ∧ occurrenceLoop i ∈ A then (1 : ℝ≥0∞) else 0 := by
  have hsect : MeasurableSet {L : Loop | (Γ, L) ∈ N} :=
    hN.preimage (show Measurable (fun L : Loop => (Γ, L)) from measurable_prodMk_left)
  rw [counting, Measure.restrict_apply hA, S08.loopCounting,
    Measure.sum_apply _ (hA.inter hsect)]
  apply tsum_congr
  intro i
  rw [Measure.dirac_apply' _ (hA.inter hsect)]
  simp [Set.indicator_apply, and_comm]

/-- The finite-depth classes partition the counting measure whenever all
surrounding occurrences have finite depth. -/
theorem counting_partition (Γ : LoopCollection)
    (hf : ∀ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) →
      depth Γ (occurrenceLoop i) ≠ ⊤) :
    counting around Γ = Measure.sum (fun n => counting (aroundAt n) Γ) := by
  apply Measure.ext
  intro A hA
  rw [counting_apply measurableSet_around Γ hA, Measure.sum_apply _ hA]
  simp_rw [counting_apply (measurableSet_aroundAt _) Γ hA]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  by_cases hi : S08.surroundsZero (occurrenceLoop i)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hf i hi)
    by_cases hia : occurrenceLoop i ∈ A <;> simp [around, aroundAt, hi, ← hn, hia, eq_comm]
  · simp [around, aroundAt, hi]

end CriticalFK.P613
