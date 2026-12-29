import CriticalFK.S08DefsConvergence
import Mathlib.Probability.ProductMeasure

/-! The law of the marked peeling sequence with an absorbing absent step, built from
independent choices at every pair (time, side lengths). -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P160
open S08 F14

/-- One transition; the defect of the total mass is put on the absent step. -/
def stepOption (b : SideLengths) : Measure (Option Step) :=
  (peelStepLaw b).map some + (1 - peelStepLaw b univ) • Measure.dirac none

theorem stepOption_prob (b : SideLengths) (h : peelStepLaw b univ ≤ 1) :
    IsProbabilityMeasure (stepOption b) := ⟨by
  rw [stepOption, Measure.add_apply, Measure.map_apply (measurable_of_countable _) .univ,
    Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    preimage_univ, add_tsub_cancel_of_le h]⟩

theorem peelStep_atom (b : SideLengths) (a : Step) : peelStepLaw b {a} = peelStepMass b a := by
  rw [peelStepLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a]
  · simp
  · intro c hc
    simp [hc]

theorem stepOption_atom (b : SideLengths) (a : Step) :
    stepOption b {some a} = peelStepMass b a := by
  have : some ⁻¹' {some a} = {a} := by ext; simp
  rw [stepOption, Measure.add_apply, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), this, peelStep_atom]
  simp

abbrev Choices := ℕ × SideLengths → Option Step

/-- The sequence read from the choices, started at time `m` with side lengths `b`. -/
def walk (ω : Choices) : ℕ → ℕ → SideLengths → Option Step
  | 0, m, b => ω (m, b)
  | n + 1, m, b => match (ω (m, b)).bind (lengthStep b) with
      | none => none
      | some c => walk ω n (m + 1) c

theorem walk_absorb (ω : Choices) (i j m : ℕ) (b : SideLengths) (h : i ≤ j)
    (hi : walk ω i m b = none) : walk ω j m b = none := by
  induction j generalizing i m b with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact hi
  | succ j ih =>
    cases i with
    | zero =>
      have : ω (m, b) = none := hi
      simp [walk, this]
    | succ i =>
      simp only [walk] at hi ⊢
      split at hi
      · rfl
      · exact ih i _ _ (by omega) hi

theorem walk_measurable (n m : ℕ) (b : SideLengths) :
    Measurable (fun ω : Choices => walk ω n m b) := by
  induction n generalizing m b with
  | zero => exact measurable_pi_apply _
  | succ n ih =>
    have h : Measurable (fun q : Option Step × Choices =>
        match q.1.bind (lengthStep b) with
        | none => (none : Option Step)
        | some c => walk q.2 n (m + 1) c) := by
      refine measurable_from_prod_countable_right fun o => ?_
      dsimp only
      cases o.bind (lengthStep b) with
      | none => exact measurable_const
      | some c => exact ih _ _
    have h2 : Measurable fun ω : Choices => (ω (m, b), ω) :=
      (measurable_pi_apply (m, b)).prodMk measurable_id
    exact h.comp h2

/-- The choices prescribed by a word. -/
def keys : ℕ → SideLengths → List Step → List ((ℕ × SideLengths) × Step)
  | _, _, [] => []
  | m, b, a :: w => ((m, b), a) :: match lengthStep b a with
      | none => []
      | some c => keys (m + 1) c w

theorem keys_time (w : List Step) (m : ℕ) (b : SideLengths) :
    ∀ q ∈ keys m b w, m ≤ q.1.1 := by
  induction w generalizing m b with
  | nil => simp [keys]
  | cons a w ih =>
    intro q hq
    simp only [keys, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact le_rfl
    · split at hq
      · simp at hq
      · exact (Nat.le_succ m).trans (ih _ _ q hq)

theorem keys_nodup (w : List Step) (m : ℕ) (b : SideLengths) :
    ((keys m b w).map Prod.fst).Nodup := by
  induction w generalizing m b with
  | nil => simp [keys]
  | cons a w ih =>
    simp only [keys, List.map_cons, List.nodup_cons]
    split
    · simp
    · refine ⟨fun h => ?_, ih _ _⟩
      obtain ⟨q, hq, he⟩ := List.mem_map.1 h
      have := keys_time _ _ _ q hq
      rw [he] at this
      simp at this

theorem mass_none {b : SideLengths} {a : Step} (h : lengthStep b a = none) :
    peelStepMass b a = 0 := by simp [peelStepMass, h]

theorem keys_prod (w : List Step) (m : ℕ) (b : SideLengths) :
    ((keys m b w).map fun q => peelStepMass q.1.2 q.2).prod = peelWordMass b w := by
  induction w generalizing m b with
  | nil => simp [keys, peelWordMass]
  | cons a w ih =>
    simp only [keys, peelWordMass]
    cases h : lengthStep b a with
    | none => simp [mass_none h]
    | some c => simp only [List.map_cons, List.prod_cons, ih]

/-- The walk follows an admissible word exactly if all its choices are prescribed. -/
theorem walk_word (ω : Choices) (w : List Step) (m : ℕ) (b : SideLengths)
    (hw : (runLengths b w).isSome) :
    (∀ i (h : i < w.length), walk ω i m b = some w[i]) ↔
      ∀ q ∈ keys m b w, ω q.1 = some q.2 := by
  induction w generalizing m b with
  | nil => simp [keys]
  | cons a w ih =>
    simp only [runLengths] at hw
    cases h : lengthStep b a with
    | none => simp [h] at hw
    | some c =>
      simp only [h, Option.bind_some] at hw
      simp only [keys, h, List.forall_mem_cons, ← ih (m + 1) c hw]
      constructor
      · intro hi
        have h0 : ω (m, b) = some a := hi 0 (by simp)
        refine ⟨h0, fun i hl => ?_⟩
        have := hi (i + 1) (by simpa using hl)
        simpa [walk, h0, h] using this
      · rintro ⟨h0, hi⟩ i hl
        cases i with
        | zero => exact h0
        | succ i => simpa [walk, h0, h] using hi i (by simpa using hl)

/-- A word which cannot be performed prescribes a choice of mass zero. -/
theorem walk_word_sub (ω : Choices) (w : List Step) (m : ℕ) (b : SideLengths)
    (hi : ∀ i (h : i < w.length), walk ω i m b = some w[i]) :
    ∀ q ∈ keys m b w, ω q.1 = some q.2 := by
  induction w generalizing m b with
  | nil => simp [keys]
  | cons a w ih =>
    have h0 : ω (m, b) = some a := hi 0 (by simp)
    simp only [keys, List.forall_mem_cons]
    refine ⟨h0, ?_⟩
    cases h : lengthStep b a with
    | none => simp
    | some c =>
      refine ih (m + 1) c fun i hl => ?_
      have := hi (i + 1) (by simpa using hl)
      simpa [walk, h0, h] using this

theorem mass_inadmissible (w : List Step) (b : SideLengths)
    (hw : ¬ (runLengths b w).isSome) : peelWordMass b w = 0 := by
  induction w generalizing b with
  | nil => simp [runLengths] at hw
  | cons a w ih =>
    simp only [runLengths] at hw
    simp only [peelWordMass]
    cases h : lengthStep b a with
    | none => rfl
    | some c =>
      simp only [h, Option.bind_some] at hw
      simp [ih c hw]

theorem sequence_law (hs : ∀ b, peelStepLaw b univ ≤ 1) (b : SideLengths) :
    ∃ μ, IsPeelingSequenceLaw b μ := by
  have : ∀ q : ℕ × SideLengths, IsProbabilityMeasure (stepOption q.2) :=
    fun q => stepOption_prob q.2 (hs q.2)
  let Q : Measure Choices := Measure.infinitePi fun q : ℕ × SideLengths => stepOption q.2
  have hm : Measurable fun (ω : Choices) (i : ℕ) => walk ω i 0 b :=
    measurable_pi_iff.2 fun i => walk_measurable i 0 b
  have cyl : ∀ L : List ((ℕ × SideLengths) × Step), (L.map Prod.fst).Nodup →
      Q {ω | ∀ q ∈ L, ω q.1 = some q.2} = (L.map fun q => peelStepMass q.1.2 q.2).prod := by
    intro L hL
    let t : ∀ i : ℕ × SideLengths, Set (Option Step) := fun i => {o | ∀ q ∈ L, q.1 = i → o = some q.2}
    have he : {ω : Choices | ∀ q ∈ L, ω q.1 = some q.2} =
        Set.pi ((L.map Prod.fst).toFinset : Set (ℕ × SideLengths)) t := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, List.mem_toFinset, t]
      constructor
      · rintro h i _ q hq rfl
        exact h q hq
      · intro h q hq
        exact h q.1 (List.mem_map_of_mem hq) q hq rfl
    rw [he]
    refine (Measure.infinitePi_pi _ fun i _ => MeasurableSet.of_discrete).trans ?_
    rw [List.prod_toFinset _ hL, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
    have : t q.1 = {some q.2} := by
      ext o
      simp only [t, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun h => h q hq rfl, fun h r hr hrq => ?_⟩
      rw [h, List.inj_on_of_nodup_map hL hr hq hrq]
    simp only [Function.comp, this, stepOption_atom]
  refine ⟨Q.map fun ω i => walk ω i 0 b, ⟨by
    rw [Measure.map_apply hm .univ, preimage_univ]; exact measure_univ⟩, ?_, ?_⟩
  · have hset : MeasurableSet {w : PeelingSequence | ∀ i j : ℕ, i ≤ j → w i = none → w j = none} := by
      have : {w : PeelingSequence | ∀ i j : ℕ, i ≤ j → w i = none → w j = none} =
          ⋂ i : ℕ, ⋂ j : ℕ, {w | i ≤ j → w i = none → w j = none} := by ext; simp
      rw [this]
      refine .iInter fun i => .iInter fun j => ?_
      have hf : Measurable fun w : PeelingSequence => (w i, w j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hf (MeasurableSet.of_discrete (s := {q : Option Step × Option Step |
        i ≤ j → q.1 = none → q.2 = none}))
    rw [ae_map_iff hm.aemeasurable hset]
    exact .of_forall fun ω i j h => walk_absorb ω i j 0 b h
  · intro n a
    have hset : MeasurableSet {w : PeelingSequence | ∀ i : Fin n, w i = some (a i)} := by
      have : {w : PeelingSequence | ∀ i : Fin n, w i = some (a i)} =
          ⋂ i : Fin n, (fun w : PeelingSequence => w i) ⁻¹' {some (a i)} := by ext; simp
      rw [this]
      exact .iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)
    rw [Measure.map_apply hm hset]
    have hl : ∀ ω : Choices, (∀ i : Fin n, walk ω i 0 b = some (a i)) ↔
        ∀ i (h : i < (List.ofFn a).length), walk ω i 0 b = some (List.ofFn a)[i] := by
      intro ω
      constructor
      · intro h i hi
        have := h ⟨i, by simpa using hi⟩
        simpa using this
      · intro h i
        have := h i (by simp)
        simpa using this
    have hc := cyl (keys 0 b (List.ofFn a)) (keys_nodup _ _ _)
    rw [keys_prod] at hc
    by_cases hw : (runLengths b (List.ofFn a)).isSome
    · rw [← hc]
      refine congrArg Q (Set.ext fun ω => ?_)
      exact (hl ω).trans (walk_word ω _ 0 b hw)
    · rw [mass_inadmissible _ _ hw] at hc ⊢
      exact measure_mono_null (fun ω h => walk_word_sub ω _ 0 b ((hl ω).1 h)) hc

theorem peelingSequenceLaw_spec (hs : ∀ b, peelStepLaw b univ ≤ 1) (b : SideLengths) :
    IsPeelingSequenceLaw b (peelingSequenceLaw b) := by
  have H := sequence_law hs b
  rw [peelingSequenceLaw, dite_eq_left H]
  exact H.choose_spec

end CriticalFK.P160
