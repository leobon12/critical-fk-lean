import CriticalFK.P480Halt

/-! P480: the stopped peeling word. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14

theorem seqSpec (b : S08.SideLengths) : S08.IsPeelingSequenceLaw b (S08.peelingSequenceLaw b) :=
  P160.peelingSequenceLaw_spec (P160.peelStep_le_one P73.E3_3_of) b

instance (b) : IsProbabilityMeasure (S08.peelingSequenceLaw b) := (seqSpec b).1

theorem stopWord_of {s : S08.PeelingSequence} {n : ℕ} (h : s n = none) (h' : ∀ m < n, s m ≠ none) :
    stopWord s = (List.ofFn fun i : Fin n => s i).reduceOption := by
  have hx : ∃ n, s n = none := ⟨n, h⟩
  rw [stopWord, dite_eq_left hx]
  have : Nat.find hx = n := (Nat.find_eq_iff hx).mpr ⟨h, fun m hm => h' m hm⟩
  rw [this]

theorem at_measurable (n : ℕ) : Measurable fun s : S08.PeelingSequence => s n := measurable_pi_apply n

theorem reduce_some (w : List Step) : (w.map some).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]

theorem stopWord_measurable : Measurable stopWord := by
  refine measurable_to_countable' fun w => ?_
  let P : ℕ → Set S08.PeelingSequence := fun n => {s | s n = none} ∩ ⋂ m : Fin n, {s | s m ≠ none}
  have hP : ∀ n, MeasurableSet (P n) := fun n =>
    MeasurableSet.inter ((at_measurable n) (t := {none}) .of_discrete)
      (.iInter fun m => (at_measurable m) (t := {none}ᶜ) .of_discrete)
  let g : (n : ℕ) → S08.PeelingSequence → List Step := fun n s => (List.ofFn fun i : Fin n => s i).reduceOption
  have hg : ∀ n, Measurable (g n) := fun n =>
    (measurable_of_countable fun f : Fin n → Option Step => (List.ofFn f).reduceOption).comp
      (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply (i : ℕ))
  have : stopWord ⁻¹' {w} = (⋃ n, P n ∩ g n ⁻¹' {w}) ∪ ((⋃ n, P n)ᶜ ∩ {_s | [] = w}) := by
    ext s
    by_cases h : ∃ n, s n = none
    · have h0 : s ∈ P (Nat.find h) := ⟨Nat.find_spec h, mem_iInter.mpr fun m => Nat.find_min h m.2⟩
      constructor
      · intro hs
        exact .inl (mem_iUnion.mpr ⟨_, h0, (stopWord_of h0.1 fun m hm => Nat.find_min h hm).symm.trans hs⟩)
      · rintro (hs | ⟨hs, -⟩)
        · obtain ⟨n, h1, h2⟩ := mem_iUnion.mp hs
          exact (stopWord_of h1.1 fun m hm => mem_iInter.mp h1.2 ⟨m, hm⟩).trans h2
        · exact (hs (mem_iUnion.mpr ⟨_, h0⟩)).elim
    · have h1 : stopWord s = [] := by rw [stopWord, dite_eq_right h]
      have h2 : s ∉ ⋃ n, P n := fun hs => by
        obtain ⟨n, h3⟩ := mem_iUnion.mp hs; exact h ⟨n, h3.1⟩
      constructor
      · intro hs; exact .inr ⟨h2, h1.symm.trans hs⟩
      · rintro (hs | ⟨-, hs⟩)
        · obtain ⟨n, h3, -⟩ := mem_iUnion.mp hs; exact (h2 (mem_iUnion.mpr ⟨n, h3⟩)).elim
        · exact h1.trans hs
  rw [this]
  exact (MeasurableSet.iUnion fun n => (hP n).inter (hg n (measurableSet_singleton w))).union
    ((MeasurableSet.iUnion hP).compl.inter (.const _))

/-- The law of the word. -/
def stopLaw (b : S08.SideLengths) : Measure (List Step) := (S08.peelingSequenceLaw b).map stopWord

instance (b) : IsProbabilityMeasure (stopLaw b) := ⟨by
  rw [stopLaw, Measure.map_apply stopWord_measurable .univ, preimage_univ]; exact measure_univ⟩

def cyl (w : List Step) : Set S08.PeelingSequence := {s | ∀ i : Fin w.length, s i = some (w.get i)}

theorem cyl_measurable (w) : MeasurableSet (cyl w) := by
  have : cyl w = ⋂ i : Fin w.length, {s | s i = some (w.get i)} := by ext; simp [cyl]
  rw [this]
  exact .iInter fun i => (at_measurable i) (t := {some (w.get i)}) .of_discrete

theorem cyl_mass (b : S08.SideLengths) (w : List Step) : S08.peelingSequenceLaw b (cyl w) = S08.peelWordMass b w := by
  have h := (seqSpec b).2.2 w.length w.get
  rw [List.ofFn_get] at h
  exact h

theorem mass_append (w : List Step) (a : Step) : ∀ (b c : S08.SideLengths), S08.runLengths b w = some c →
    S08.peelWordMass b (w ++ [a]) = S08.peelWordMass b w * S08.peelStepMass c a := by
  induction w with
  | nil =>
    intro b c h
    obtain rfl : b = c := Option.some.inj h
    simp only [List.nil_append, S08.peelWordMass, one_mul]
    cases h : S08.lengthStep b a with
    | none => rw [P160.mass_none h]
    | some d => simp
  | cons a' w ih =>
    intro b c h
    rw [S08.runLengths] at h
    cases h' : S08.lengthStep b a' with
    | none => rw [h'] at h; simp at h
    | some d =>
      rw [h'] at h
      simp only [List.cons_append, S08.peelWordMass, h', ih d c h, mul_assoc]

theorem stop_atom (b : S08.SideLengths) (w : List Step) :
    S08.peelWordMass b w * (1 - S08.peelStepLaw ((S08.runLengths b w).getD ⟨0, 0⟩) univ) ≤ stopLaw b {w} := by
  cases hr : S08.runLengths b w with
  | none => rw [P160.mass_inadmissible w b (by simp [hr]), zero_mul]; exact bot_le
  | some c =>
    have hm : S08.peelWordMass b w ≠ ⊤ := by rw [← cyl_mass]; exact measure_ne_top _ _
    have h1 : cyl w \ ⋃ a, cyl (w ++ [a]) ⊆ stopWord ⁻¹' {w} := by
      rintro s ⟨h, h'⟩
      have h2 : s w.length = none := by
        by_contra hne
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
        refine h' (mem_iUnion.mpr ⟨a, fun ⟨i, hi⟩ => ?_⟩)
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hi' : i < w.length
        · simpa [List.getElem_append_left hi'] using h ⟨i, hi'⟩
        · obtain rfl : i = w.length := by omega
          simpa using ha
      have h3 : (fun i : Fin w.length => s i) = fun i => some (w.get i) := funext h
      refine (stopWord_of h2 fun m hm => by rw [h ⟨m, hm⟩]; exact Option.some_ne_none _).trans ?_
      rw [h3, show (fun i => some (w.get i)) = some ∘ w.get from rfl, ← List.map_ofFn, List.ofFn_get]
      exact reduce_some w
    rw [stopLaw, Measure.map_apply stopWord_measurable (measurableSet_singleton _)]
    refine le_trans ?_ (measure_mono h1)
    refine le_trans ?_ le_measure_sdiff
    rw [cyl_mass, Option.getD_some, ENNReal.mul_sub fun _ _ => hm, mul_one]
    refine tsub_le_tsub_left ((measure_iUnion_le _).trans (le_of_eq ?_)) _
    simp only [cyl_mass, mass_append w _ b c hr]
    rw [ENNReal.tsum_mul_left, stepLaw_univ]

end CriticalFK.P480
