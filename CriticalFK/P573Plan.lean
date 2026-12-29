import CriticalFK.P573Mixing
import CriticalFK.P572

/-! Independent probability calculations left in the actual helper experiment.
The assembly retains the original law and a single raw-domination constant. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P573
open I01

/-- Prove the initial singleton-disk invariant and its one-prescription update.
Use P504.StoppedFreshness_of/P504.decoded_law for the selected disk;
P587.same_before, same_words and same_after make the selected slot predictable.
P574.segmentFrom_congr and P587.before_weight justify the finite coin prefixes.
Split skipped prescriptions from successful runs and sum the latter over words. -/
def Gap1 : Prop :=
  (∀ d q seed, LocalFresh d q seed 0) ∧
  (∀ d q seed k, k+1 < 2*d → LocalFresh d q seed k → LocalFresh d q seed (k+1))

/-- Identify one available augmented run under the local fresh-fillings invariant.
Use P587.run_key to select its polygon from the prior, P503Reroot for root rotation,
and P509.read_word/law_eq for the balanced word with an independent raw tail.
P574.segmentFrom_congr and P587.before_weight remove excess finite tape coordinates.
This takes LocalFresh as a premise and does not use Gap1 or Gap3.
Estimated 300--450 lines, including the fresh current tape calculation. -/
def Gap2 : Prop :=
  ∀ d q seed k, k < 2*d → LocalFresh d q seed k →
    ∀ (h : S20.HelperHistory) (w : List S08.RawMove), h.available = true →
      localLaw d q {x | localHistory x seed k = h ∧ localAugmented x seed k = w} =
        localLaw d q {x | localHistory x seed k = h} * balancedWordLaw h.startingPerimeter {w}

/-- Disintegrate the main disk and replace just child u by a fresh critical disk.
P504.decoded_law gives the main word and independent child fillings, including the
survivor; integrate out the selected child, retaining the others in decorateHistory.
Use P574.run_withTapes, history_congr, P587.run_tape and finite product marginals
to identify local tapes. For absent/out-of-range seeds all prescriptions are skipped.
No helper freshness or word-law hypothesis is used. -/
def Gap3 : Prop :=
  ∀ (d p : ℕ) (t : Fin d → ℤ) (u : ℕ) (k : Fin (2*d)), 0 < p →
    (∀ h, helperLaw d p {z | helperHistory z t u k = h} =
      mixAt p t u h (fun z η => localLaw d (outerPerimeter z u)
        {x | localHistory x (outerSeed z t u) k = η})) ∧
    (∀ h F, helperLaw d p
        {z | helperHistory z t u k = h ∧ fillingState (unusedPolygons z t u k) = F} =
      mixAt p t u h (fun z η => localLaw d (outerPerimeter z u)
        {x | localHistory x (outerSeed z t u) k = η ∧
          localUnused x (outerSeed z t u) k = F})) ∧
    (∀ h w, helperLaw d p
        {z | helperHistory z t u k = h ∧ helperAugmentedWord z t u k = w} =
      mixAt p t u h (fun z η => localLaw d (outerPerimeter z u)
        {x | localHistory x (outerSeed z t u) k = η ∧
          localAugmented x (outerSeed z t u) k = w}))

theorem localFresh_of (h1 : Gap1) (d q : ℕ) (seed : ℕ → Option ℕ)
    (k : ℕ) (hk : k < 2*d) : LocalFresh d q seed k := by
  induction k with
  | zero => exact h1.1 d q seed
  | succ k ih => exact h1.2 d q seed k hk (ih (by omega))

theorem actual_fresh_atoms (h1 : Gap1) (h3 : Gap3)
    (d p : ℕ) (t : Fin d → ℤ) (u : ℕ) (k : Fin (2*d)) (hp : 0 < p)
    (h : S20.HelperHistory) (F : S19.FillingState) :
    helperLaw d p
      {z | helperHistory z t u k = h ∧ fillingState (unusedPolygons z t u k) = F} =
      helperLaw d p {z | helperHistory z t u k = h} *
        S19.freshFillingState h.unusedPerimeters {F} := by
  obtain ⟨hm,hf,_⟩ := h3 d p t u k hp
  rw [hf, hm]
  calc
    _ = mixAt p t u h (fun z η =>
        localLaw d (outerPerimeter z u) {x | localHistory x (outerSeed z t u) k = η} *
          S19.freshFillingState h.unusedPerimeters {F}) := by
      apply mixAt_congr
      intro z η he
      rw [localFresh_of h1 d (outerPerimeter z u) (outerSeed z t u) k k.isLt η F]
      have hs : η.unusedPerimeters = h.unusedPerimeters := by
        simpa only [decorateHistory] using congrArg S20.HelperHistory.unusedPerimeters he
      rw [hs]
    _ = _ := mixAt_mul _ _ _ _ _ _

theorem actual_word_atoms (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (C : ℝ≥0∞) (q₀ : ℕ)
    (hdom : ∀ q ≥ q₀, balancedWordLaw q ≤ C •
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget q)).map List.ofFn)
    (d p : ℕ) (t : Fin d → ℤ) (u : ℕ) (k : Fin (2*d)) (hp : 0 < p)
    (h : S20.HelperHistory) (w : List S08.RawMove)
    (ha : h.available = true) (hq : q₀ ≤ h.startingPerimeter) :
    helperLaw d p {z | helperHistory z t u k = h ∧ helperAugmentedWord z t u k = w} ≤
      C * (helperLaw d p {z | helperHistory z t u k = h} * S20.helperRawKernel h {w}) := by
  obtain ⟨hm,_,hw⟩ := h3 d p t u k hp
  rw [hw, hm]
  calc
    _ ≤ mixAt p t u h (fun z η =>
        localLaw d (outerPerimeter z u) {x | localHistory x (outerSeed z t u) k = η} *
          (C * S20.helperRawKernel h {w})) := by
      apply mixAt_mono
      intro z η he
      have hs : η.startingPerimeter = h.startingPerimeter := by
        simpa only [decorateHistory] using congrArg S20.HelperHistory.startingPerimeter he
      have hav : η.available = h.available := by
        simpa only [decorateHistory] using congrArg S20.HelperHistory.available he
      rw [h2 d (outerPerimeter z u) (outerSeed z t u) k k.isLt
        (localFresh_of h1 _ _ _ _ k.isLt) η w (hav.trans ha), hs]
      apply mul_le_mul_right
      have hbound := hdom h.startingPerimeter hq {w}
      simpa only [Measure.smul_apply, smul_eq_mul, (P397.HelperKernelFacts_of.2 h).1]
        using hbound
    _ = _ := by rw [mixAt_mul]; ac_rfl

theorem U10_3_helpers_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) :
    CriticalFK.I01.U10_3_helpers_actual := by
  obtain ⟨C,q₀,hC,hdom⟩ := balancedWord_domination P509.MainRawDomination_of
  refine ⟨C,q₀,hC,fun d p t u hp k => ?_⟩
  have hprob := history_probability P572.HelperProbability_of d p t u k
  let _ := hprob
  refine ⟨hprob, ?_, ?_⟩
  · apply Measure.ext_of_singleton
    rintro ⟨h,F⟩
    rw [compProd_atom, (P397.HelperKernelFacts_of.1 h).1]
    change ((helperLaw d p).map _) {(h,F)} =
      ((helperLaw d p).map _) {h} * S19.freshFillingState h.unusedPerimeters {F}
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    simpa only [preimage, mem_singleton_iff, Prod.mk.injEq] using
      actual_fresh_atoms h1 h3 d p t u k hp h F
  · apply measure_le_of_atoms
    rintro ⟨h,w⟩
    rw [restrict_atom, Measure.smul_apply, smul_eq_mul, compProd_atom, restrict_atom]
    by_cases ha : h.available = true ∧ q₀ ≤ h.startingPerimeter
    · simp only [mem_ofPred_eq, ha]
      change ((helperLaw d p).map _) {(h,w)} ≤
        C * (((helperLaw d p).map _) {h} * S20.helperRawKernel h {w})
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      simpa only [preimage, mem_singleton_iff, Prod.mk.injEq] using
        actual_word_atoms h1 h2 h3 C q₀ hdom d p t u k hp h w ha.1 ha.2
    · simp [ha]

end CriticalFK.P573
