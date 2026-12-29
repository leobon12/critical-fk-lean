import CriticalFK.P966Tail
import CriticalFK.P966Sweeps
import CriticalFK.P966Actual

/-! P966: the reference atom: first stage, rows and terminal degrees at the order of the scale. -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P966
open I01 S08

/-! ### Two stages -/

section stages
variable {A O D : Type} [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace D]
  [Countable A] [Countable O] [Countable D] [MeasurableSingletonClass A] [MeasurableSingletonClass O]
  [MeasurableSingletonClass D]

theorem two_stage (μ : Measure A) [IsProbabilityMeasure μ] (f : A → Measure O) (hf : ∀ a, IsProbabilityMeasure (f a))
    (B : Set (A × O)) (G : Set A) {δ ε : ℝ≥0∞} (h1 : μ Gᶜ ≤ δ) (h2 : ∀ a ∈ G, f a {o | (a, o) ∈ B} ≤ ε) :
    (μ ⊗ₘ S13.kernelOrZero f) B ≤ δ + ε := by
  have hm : Measurable f := measurable_of_countable f
  have := S13.kernelOrZero_markov f hm hf
  rw [Measure.compProd_apply B.to_countable.measurableSet]
  have hp : ∀ a, S13.kernelOrZero f a (Prod.mk a ⁻¹' B) ≤ Gᶜ.indicator (fun _ => 1) a + ε := fun a => by
    by_cases h : a ∈ G
    · rw [S13.kernelOrZero_apply f hm]; exact (h2 a h).trans le_add_self
    · rw [indicator_of_mem (show a ∈ Gᶜ from h)]; exact prob_le_one.trans le_self_add
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_const Gᶜ.to_countable.measurableSet, lintegral_const,
    measure_univ, mul_one, one_mul]
  exact add_le_add h1 le_rfl

/-- Three stages: the first, the second given the first, the third almost surely. -/
theorem three_stage (r : S13.ReferenceRecipe A O D) (P : ℝ) (B : Set ((A × O) × D)) (G : Set A) (H : A → Set O) {δ ε : ℝ≥0∞}
    (h1 : S13.firstLaw r P Gᶜ ≤ δ) (h2 : ∀ a ∈ G, S13.completionLaw r P a (H a)ᶜ ≤ ε)
    (h3 : ∀ a ∈ G, ∀ o ∈ H a, S13.terminalLaw r o {d | ((a, o), d) ∈ B} = 0) :
    S13.referenceExperiment r P B ≤ δ + ε := by
  have ha : IsProbabilityMeasure (S13.firstLaw r P) := S13.normalizeOr_probability _ _
  have ho : ∀ a, IsProbabilityMeasure (S13.completionLaw r P a) := fun a => S13.normalizeOr_probability _ _
  have hd : ∀ z : A × O, IsProbabilityMeasure (S13.terminalLaw r z.2) := fun a => S13.normalizeOr_probability _ _
  have := S13.kernelOrZero_markov (S13.completionLaw r P) (measurable_of_countable _) ho
  unfold S13.referenceExperiment
  have h := two_stage (S13.firstLaw r P ⊗ₘ S13.kernelOrZero (S13.completionLaw r P)) (fun z : A × O => S13.terminalLaw r z.2) hd B
    {z | z.1 ∈ G ∧ z.2 ∈ H z.1} (δ := δ + ε) (ε := 0)
    (two_stage _ _ ho _ G h1 fun a hG => (measure_mono fun o (ho' : ¬ (a ∈ G ∧ o ∈ H a)) hoH => ho' ⟨hG, hoH⟩).trans (h2 a hG))
    fun z hz => (h3 z.1 hz.1 z.2 hz.2).le
  rwa [add_zero] at h

end stages

/-! ### Terminal degrees are rows -/

theorem terminal_null {A : Type} {n t : ℕ} (deg : (Fin n → ℤ) → Fin t → Option ℕ)
    (r : S13.ReferenceRecipe A (Fin n → ℤ) (Fin t → S13.TaggedDisk))
    (h1 : r.terminalMass = fun o ds => ∏ j, S13.terminalAtomMass (deg o j) (ds j))
    (h2 : r.cemeteryTerminal = fun _ => ⟨0, S03.pointDisk⟩) (o : Fin n → ℤ) (j : Fin t) :
    S13.terminalLaw r o {d | ¬ ((d j).1 = 0 ∨ deg o j = some (d j).1)} = 0 := by
  have hz : S13.atomicLaw (r.terminalMass o) {d | ¬ ((d j).1 = 0 ∨ deg o j = some (d j).1)} = 0 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine ENNReal.tsum_eq_zero.2 fun d => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
    by_cases h : deg o j = some (d j).1
    · rw [indicator_of_notMem (show d ∉ {d : Fin t → S13.TaggedDisk | ¬ ((d j).1 = 0 ∨ deg o j = some (d j).1)} from
        fun h' => h' (.inr h)), mul_zero]
    · have : r.terminalMass o d = 0 := by
        rw [h1]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by unfold S13.terminalAtomMass; rw [ite_eq_right h])
      rw [this, zero_mul]
  unfold S13.terminalLaw S13.normalizeOr
  split_ifs
  · rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet, indicator_of_notMem]
    exact fun h => h (.inl (by rw [h2]))
  · rw [Measure.smul_apply, hz, smul_zero]

theorem degree_row {d c B : ℕ} {dim : Fin B → ℕ} (p : S12.LocalProjection d c B dim) (b : Fin B) (o : F07.IntVec (dim b))
    {t k : ℕ} (h : terminalDegree p b o t = some k) : ∃ i, o i = k := by
  unfold terminalDegree at h
  split_ifs at h with h1 h2
  refine ⟨h1.exists.choose, ?_⟩
  have := Option.some.inj h
  omega

/-! ### Data of the fibre -/

theorem raw_endpoint {s t : ℕ} (a : ReferenceRaw s t) (i : Fin s) :
    rawEndpoint a i = I01.wordEndpoint ((List.ofFn (a.1.2 i)).map Prod.fst) := by
  unfold rawEndpoint S12.integerEndpoint I01.wordEndpoint
  rw [List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp]
    rcases h : (a.1.2 i k).1.1 with _ | _ <;> simp
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp]
    rcases h : (a.1.2 i k).1.1 with _ | _ <;> simp

/-- The first stage is of the order of the scale. -/
def Fit {s t : ℕ} (M P : ℝ) (a : ReferenceRaw s t) : Prop :=
  (∀ i, |((rawEndpoint a i).1 : ℝ)| ≤ M * P ∧ |((rawEndpoint a i).2 : ℝ)| ≤ M * P) ∧
    ∀ i, (a.2.1 i : ℝ) ≤ M * P ∧ ((a.2.2 i).sum : ℝ) ≤ M * P

theorem Fit.discrepancy {c : ℕ} {l : ReferenceLayout c} {a : ReferenceRaw l.sweeps.length l.chunks.length} {M P : ℝ}
    (h : Fit M P a) (hMP : 0 ≤ M * P) (j : Fin c) : |(localDiscrepancy l a j : ℝ)| ≤ l.chunks.length * (2 * (M * P)) := by
  unfold localDiscrepancy
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 2 * (M * P)) fun i _ => ?_).trans (by simp)
  split_ifs
  · have e : ((rawDiscrepancy a i : ℤ) : ℝ) = ((a.2.2 i).sum : ℝ) - (a.2.1 i : ℝ) := by
      unfold rawDiscrepancy; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [(h.2 i).1, (h.2 i).2]
  · simpa using hMP

theorem Fit.row {c : ℕ} {l : ReferenceLayout c} {a : ReferenceRaw l.sweeps.length l.chunks.length} {M P : ℝ}
    (h : Fit M P a) {q : S12.LocalRowKind} {z : ℤ} (hz : localRetainedRow l a q = some z) : |(z : ℝ)| ≤ M * P := by
  cases q with
  | outerSize j =>
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hz
    push_cast; rw [abs_of_nonneg (by positivity)]; exact (h.2 i).1
  | sweepLeft j => obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hz; exact (h.1 i).1
  | sweepRight j => obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hz; exact (h.1 i).2
  | _ => exact absurd hz (by simp [localRetainedRow])

/-- Rows have uniform tails given a fitting first stage. -/
theorem rows_given {d c B : ℕ} {dim : Fin B → ℕ} (p : S12.LocalProjection d c B dim) (b : Fin B) (l : ReferenceLayout c)
    {M : ℝ} (hM : 0 < M) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ P : ℝ, 1 ≤ P →
      ∀ a : ReferenceRaw l.sweeps.length l.chunks.length, Fit M P a →
        S13.fiberLaw (localReferenceFiber p b l a) P 1 0 {o | ∃ i, R * P < |(o i : ℝ)|} ≤ ε := by
  obtain ⟨S, hS, hC⟩ := lin_bound ((LinearMap.proj b : ((b : Fin B) → F07.IntVec (dim b)) →ₗ[ℤ] _) ∘ₗ p.C)
  set D : ℝ := S * (l.chunks.length * (2 * M)) + (∑ i, |(p.c b i : ℝ)|) + M
  choose R hR using fun I : Set (Fin (dim b)) => completion_tail (p.lattice b) I D hε
  obtain ⟨R₀, hR₀⟩ := (Set.finite_range R).bddAbove
  refine ⟨max R₀ 1, by positivity, fun P hP a ha => ?_⟩
  have hP0 : 0 < P := by linarith
  have hsum : 0 ≤ ∑ i, |(p.c b i : ℝ)| := by positivity
  let I : Set (Fin (dim b)) := {i | (localRetainedRow l a (p.rowKind b i)).isSome}
  let z : Fin (dim b) → ℤ := fun i => (localRetainedRow l a (p.rowKind b i)).getD 0
  have hF : localReferenceFiber p b l a =
      {o | o - (p.C (localDiscrepancy l a) b + p.c b) ∈ p.lattice b ∧ ∀ i ∈ I, o i = z i} := by
    ext o
    refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i y hy => ?_⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hi
      rw [h i y hy]; simp [z, hy]
    · rw [h i (by simp [I, hy])]; simp [z, hy]
  rw [hF]
  refine hR I (max R₀ 1) ((hR₀ ⟨I, rfl⟩).trans (le_max_left _ _)) P hP _ z (fun i => ?_) fun i hi => ?_
  · have h1 : |(p.C (localDiscrepancy l a) b i : ℝ)| ≤ S * (l.chunks.length * (2 * (M * P))) :=
      hC _ _ (ha.discrepancy (by positivity)) i
    have h2 : |(p.c b i : ℝ)| ≤ ∑ i, |(p.c b i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(p.c b i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [Pi.add_apply]; push_cast
    refine (abs_add_le _ _).trans ?_
    have h3 : (∑ i, |(p.c b i : ℝ)|) ≤ (∑ i, |(p.c b i : ℝ)|) * P := le_mul_of_one_le_right hsum hP
    have h4 : 0 ≤ M * P := by positivity
    simp only [D]
    linarith
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hi
    have h1 : z i = y := by simp [z, hy]
    rw [h1]
    refine (ha.row hy).trans (mul_le_mul_of_nonneg_right ?_ hP0.le)
    have : 0 ≤ S * (l.chunks.length * (2 * M)) := by positivity
    simp only [D]
    linarith

end CriticalFK.P966
