import CriticalFK.P1506Stop
import CriticalFK.P1333Bridge
import CriticalFK.P1331Nuisance
import CriticalFK.P1431Sums
import CriticalFK.P443Limit

/-! Raw words of length at most A times the peeling time: their paths lie in one compact set
up to a small probability, uniformly in the length. A finite word is the infinite raw walk
stopped at its end. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1506
open I01
attribute [local instance] P1331.pathMetric

theorem wordVector_prefix (w : S08.RawSequence) (n k : ℕ) :
    S08.wordVector (fun i : Fin n => w i) k =
      ∑ i ∈ Finset.range (min k n), S08.rawVector (w i) := by
  unfold S08.wordVector
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then S08.rawVector (w i) else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, and_comm]

/-- The path of a prefix is the walk stopped at the end of the prefix. -/
theorem prefix_path {P : ℝ} (hP : 1 < P) (w : S08.RawSequence) (n : ℕ) :
    stepWordPath P (List.ofFn fun i : Fin n => w i) =
      stop (Real.toNNReal (n / F05.peelingTime P)) (S08.rawSequencePath P 0 w) := by
  have hT := P1298.peelingTime_pos hP
  have h1 : 0 < Real.toNNReal (1 / F05.peelingTime P) := Real.toNNReal_pos.2 (by positivity)
  refine P574.path_ext fun u => ?_
  rw [stop_apply]
  unfold stepWordPath S08.rawSequencePath GMCTilings.stepPath
  rw [dite_eq_left h1, dite_eq_left h1]
  dsimp only
  unfold GMCTilings.stepFun
  set t := Real.toNNReal (1 / F05.peelingTime P) with ht
  have e1 : Real.toNNReal (n / F05.peelingTime P) = n * t := by
    apply NNReal.coe_injective
    push_cast
    rw [ht, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  have e2 : min u (n * t) / t = min (u / t) n := by
    rcases le_total u (n * t) with h | h
    · rw [min_eq_left h, min_eq_left ((div_le_iff₀ h1).2 h)]
    · rw [min_eq_right h, min_eq_right ((le_div_iff₀ h1).2 h), mul_div_cancel_right₀ _ h1.ne']
  have e3 : ⌊min (u / t) (n : ℝ≥0)⌋₊ = min ⌊u / t⌋₊ n := by
    rw [Nat.floor_mono.map_min, Nat.floor_natCast]
  have h2 := P1333.word_take (fun i : Fin n => w i) ⌊u / t⌋₊
  rw [wordVector_prefix] at h2
  rw [e1, e2, e3]
  dsimp only
  rw [h2]
  simp

/-- Compact containment of the unconditioned walk, for one sequence of scales. -/
theorem walk_tight {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ K : Set S12.SidePath, IsCompact K ∧ ∀ᶠ j in atTop,
      S08.rawSequenceLaw {w | S08.rawSequencePath (P j) 0 w ∉ K} ≤ η := by
  have h5 := P162.L5_10e_of P73.E3_3_of
  have hseq := h5.1
  obtain ⟨N, hN⟩ := (hP.eventually_gt_atTop 1).exists_forall_of_atTop
  let Q : ℕ → ℝ := fun j => P (j + N)
  have hQ1 : ∀ j, 1 < Q j := fun j => hN _ (Nat.le_add_left _ _)
  have hQ : Tendsto Q atTop atTop := (tendsto_add_atTop_iff_nat N).2 hP
  have hm := fun j => P162.measurable_rawSequencePath (Q j) 0
  let μ : ℕ → ProbabilityMeasure S12.SidePath := fun j =>
    ⟨S08.rawSequenceLaw.map (S08.rawSequencePath (Q j) 0),
      (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).2 hseq⟩
  let ν : ProbabilityMeasure S12.SidePath := ⟨S08.rawVectorLaw, P162.rawVector_probability⟩
  have hlim : Tendsto μ cofinite (𝓝 ν) := by
    rw [Nat.cofinite_eq_atTop, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact (P443.raw_weak h5 hQ1 hQ).2.2
  have ht := P574.tight_of_tendsto μ ν hlim (fun j => P1331.path_tight _) (P1331.path_tight _)
  obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have := hKm _ ⟨i, rfl⟩
  change (S08.rawSequenceLaw.map (S08.rawSequencePath (Q i) 0)) Kᶜ ≤ η at this
  rwa [Measure.map_apply (hm i) hK.measurableSet.compl] at this

/-- The same for all finite words of bounded physical duration. -/
theorem words_tight {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (A : ℝ) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ K : Set S12.SidePath, IsCompact K ∧ ∀ᶠ j in atTop, ∀ n : ℕ,
      (n : ℝ) / F05.peelingTime (P j) ≤ A →
      S08.rawWordLaw S03.cStar S03.f S03.gTilde n
        {w | stepWordPath (P j) (List.ofFn w) ∉ K} ≤ η := by
  obtain ⟨K, hK, h⟩ := walk_tight hP η hη
  refine ⟨closure (stops K (Real.toNNReal A)), stops_compact hK _, ?_⟩
  filter_upwards [h, hP.eventually_gt_atTop 1] with j hj h1 n hn
  have hm : Measurable fun (w : S08.RawSequence) (i : Fin n) => w i :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [← (P162.L5_10e_of P73.E3_3_of).2.1 n, Measure.map_apply hm
    (Set.to_countable _).measurableSet]
  refine (measure_mono fun w hw => ?_).trans hj
  intro hwK
  refine hw (subset_closure ⟨_, hwK, _, Real.toNNReal_le_toNNReal hn, ?_⟩)
  exact prefix_path h1 w n

theorem word_event_sum (n : ℕ) (E : Set (List S08.RawMove)) :
    (∑' w : List S08.RawMove, if w.length = n ∧ w ∈ E then P1297.rawWordWeight w else 0) =
      S08.rawWordLaw S03.cStar S03.f S03.gTilde n {w | List.ofFn w ∈ E} := by
  have hsupp : Function.support (fun w : List S08.RawMove =>
      if w.length = n ∧ w ∈ E then P1297.rawWordWeight w else 0) ⊆
      range (List.ofFn : (Fin n → S08.RawMove) → List S08.RawMove) := by
    intro w hw
    have hl : w.length = n := by
      by_contra hn
      exact hw (by simp [hn])
    subst n
    exact ⟨w.get, List.ofFn_get w⟩
  rw [← List.ofFn_injective.tsum_eq hsupp]
  simp only [List.length_ofFn, true_and]
  simp_rw [← P1297.rawWord_singleton P1298.raw_law]
  simpa [Set.indicator_apply] using
    Measure.tsum_indicator_apply_singleton
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde n)
      {w | List.ofFn w ∈ E} (Set.to_countable _).measurableSet

/-- Free count mass of a set of words which is unlikely at every length. -/
theorem event_count {T η : ℝ} (hT : 1 ≤ T) (E : Set (List S08.RawMove))
    (h : ∀ n, S08.rawWordLaw S03.cStar S03.f S03.gTilde n {w | List.ofFn w ∈ E} ≤
      ENNReal.ofReal η) :
    ∑' w : List S08.RawMove, (if w ∈ E then
        S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0) ≤
      ENNReal.ofReal (2 * Real.exp 2 * η * T) := by
  have h1 : ∀ w : List S08.RawMove, (if w ∈ E then
      S13.positiveCountMass T w.length * P1297.rawWordWeight w else 0) =
      ∑' n, S13.positiveCountMass T n *
        if w.length = n ∧ w ∈ E then P1297.rawWordWeight w else 0 := by
    intro w
    rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
    simp
  rw [tsum_congr h1, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, word_event_sum]
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (h n) _).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (P1431.count_upper T hT) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end CriticalFK.P1506
