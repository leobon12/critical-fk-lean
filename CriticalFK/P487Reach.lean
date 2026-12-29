import CriticalFK.P487Mass

/-! The law of the survivor after a given word, with the sides read from the tape. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set
namespace CriticalFK.P487
open S08 S48 F14

/-- `F` is what survives of `D` after the word `w`. -/
def Reach : Filling → List Step → Filling → Prop
  | D, [], F => D = F
  | D, a :: w, F => ∃ C E : Piece D, Attach D a C E ∧ Reach E.filling w F

theorem reach_snoc {D F : Filling} {w : List Step} (h : Reach D w F) {a : Step} {C E : Piece F}
    (ha : Attach F a C E) : Reach D (w ++ [a]) E.filling := by
  induction w generalizing D with
  | nil => obtain rfl : D = F := h; exact ⟨C, E, ha, rfl⟩
  | cons x w ih =>
    obtain ⟨C', E', h1, h2⟩ := h
    exact ⟨C', E', h1, ih h2⟩

/-- The probability of the sides of the rings of a word. -/
def coins (w : List Step) : ℝ≥0∞ := (w.map coin).prod

theorem reach_law (w : List Step) : ∀ {b c : SideLengths}, runLengths b w = some c →
    ∀ S : Set Filling, coins w * crit b.perimeter {T | ∃ F ∈ S, Reach T w F} ≤
      peelWordMass b w * crit c.perimeter S := by
  induction w with
  | nil =>
    intro b c h S
    obtain rfl : b = c := Option.some.inj h
    simp only [coins, List.map_nil, List.prod_nil, peelWordMass, one_mul]
    refine measure_mono ?_
    rintro T ⟨F, hF, h⟩
    obtain rfl : T = F := h
    exact hF
  | cons a w ih =>
    intro b c h S
    cases hd : lengthStep b a with
    | none => simp [runLengths, hd] at h
    | some d =>
      have h' : runLengths d w = some c := by simpa [runLengths, hd] using h
      have h1 := ih h' S
      have h2 := one_step hd univ {R | ∃ F ∈ S, Reach R w F}
      simp only [measure_univ, one_mul] at h2
      have e : peelWordMass b (a :: w) = peelStepMass b a * peelWordMass d w := by
        simp [peelWordMass, hd]
      have e1 : {T | ∃ F ∈ S, Reach T (a :: w) F} ⊆ {T : Filling | ∃ C E : Piece T,
          Attach T a C E ∧ C.filling ∈ (univ : Set Filling) ∧
            E.filling ∈ {R | ∃ F ∈ S, Reach R w F}} := by
        rintro T ⟨F, hF, C, E, h3, h4⟩
        exact ⟨C, E, h3, trivial, F, hF, h4⟩
      calc coins (a :: w) * crit b.perimeter {T | ∃ F ∈ S, Reach T (a :: w) F}
          ≤ coins w * (coin a * crit b.perimeter {T : Filling | ∃ C E : Piece T,
              Attach T a C E ∧ C.filling ∈ (univ : Set Filling) ∧
                E.filling ∈ {R | ∃ F ∈ S, Reach R w F}}) := by
            simp only [coins, List.map_cons, List.prod_cons]
            rw [mul_comm (coin a), mul_assoc]
            gcongr
        _ ≤ coins w * (peelStepMass b a * crit d.perimeter {R | ∃ F ∈ S, Reach R w F}) := by
            gcongr
        _ = peelStepMass b a * (coins w * crit d.perimeter {R | ∃ F ∈ S, Reach R w F}) := by ring
        _ ≤ peelStepMass b a * (peelWordMass d w * crit c.perimeter S) := by gcongr
        _ = _ := by rw [e, mul_assoc]

theorem mass_snoc (w : List Step) (a : Step) : ∀ {b c : SideLengths}, runLengths b w = some c →
    peelWordMass b (w ++ [a]) = peelWordMass b w * peelStepMass c a := by
  induction w with
  | nil =>
    intro b c h
    obtain rfl : b = c := Option.some.inj h
    simp only [List.nil_append, peelWordMass, one_mul]
    cases hd : lengthStep b a with
    | none => simp [peelStepMass, hd]
    | some d => simp
  | cons x w ih =>
    intro b c h
    cases hd : lengthStep b x with
    | none => simp [runLengths, hd] at h
    | some d =>
      have h' : runLengths d w = some c := by simpa [runLengths, hd] using h
      simp only [List.cons_append, peelWordMass, hd, ih h', mul_assoc]

/-- The detached disk of the last step. -/
theorem detach_law {w : List Step} {a : Step} {b c d : SideLengths} (h : runLengths b w = some c)
    (ha : lengthStep c a = some d) (S : Set Filling) :
    coins (w ++ [a]) * crit b.perimeter {T | ∃ F, Reach T w F ∧ ∃ C E : Piece F,
      Attach F a C E ∧ C.filling ∈ S} ≤ peelWordMass b (w ++ [a]) * crit a.child S := by
  have h1 := reach_law w h {F | ∃ C E : Piece F, Attach F a C E ∧ C.filling ∈ S ∧
    E.filling ∈ (univ : Set Filling)}
  have h2 := one_step ha S univ
  simp only [measure_univ, mul_one] at h2
  have e1 : {T | ∃ F, Reach T w F ∧ ∃ C E : Piece F, Attach F a C E ∧ C.filling ∈ S} ⊆
      {T | ∃ F ∈ {F | ∃ C E : Piece F, Attach F a C E ∧ C.filling ∈ S ∧
        E.filling ∈ (univ : Set Filling)}, Reach T w F} := by
    rintro T ⟨F, h3, C, E, h4, h5⟩
    exact ⟨F, ⟨C, E, h4, h5, trivial⟩, h3⟩
  have e2 : coins (w ++ [a]) = coin a * coins w := by simp [coins, mul_comm]
  rw [e2, mass_snoc w a h, mul_assoc]
  refine (mul_le_mul' le_rfl ((mul_le_mul' le_rfl (measure_mono e1)).trans h1)).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul' le_rfl h2

/-! ### The tape -/

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

theorem half_volume : (volume : Measure unitInterval) {u | (u : ℝ) < 1 / 2} = 1 / 2 ∧
    (volume : Measure unitInterval) {u | ¬ (u : ℝ) < 1 / 2} = 1 / 2 := by
  have h1 : (volume : Measure unitInterval) {u | (u : ℝ) < 1 / 2} = 1 / 2 := by
    have : {u : unitInterval | (u : ℝ) < 1 / 2} = Iio ⟨1 / 2, by norm_num, by norm_num⟩ := by
      ext u; exact Iff.rfl
    rw [this, unitInterval.volume_Iio]
    simp
  refine ⟨h1, ?_⟩
  have h2 : {u : unitInterval | ¬ (u : ℝ) < 1 / 2} = {u : unitInterval | (u : ℝ) < 1 / 2}ᶜ := rfl
  rw [h2, prob_compl_eq_one_sub (measurableSet_lt measurable_subtype_coe measurable_const), h1]
  exact ENNReal.sub_half ENNReal.one_ne_top

/-- The event for the number `i + 1`. -/
def sideSet : Option Step → Set unitInterval
  | some (.face .left _) => {u | (u : ℝ) < 1 / 2}
  | some (.face .right _) => {u | ¬ (u : ℝ) < 1 / 2}
  | _ => univ

theorem sideSet_measurable (a : Option Step) : MeasurableSet (sideSet a) := by
  have h : MeasurableSet {u : unitInterval | (u : ℝ) < 1 / 2} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  rcases a with _ | ⟨s, j⟩ | ⟨_ | _, r⟩
  exacts [.univ, .univ, h, h.compl]

theorem sideSet_volume (a : Step) : (volume : Measure unitInterval) (sideSet (some a)) = coin a := by
  rcases a with ⟨s, j⟩ | ⟨_ | _, r⟩
  exacts [measure_univ, half_volume.1, half_volume.2]

theorem fair_mem {τ : Tape} {w : List Step} (h : FairWord τ w) (i : ℕ) :
    τ [] (i + 1) ∈ sideSet w[i]? := by
  rcases hw : w[i]? with _ | ⟨s, j⟩ | ⟨s, r⟩
  · trivial
  · trivial
  · have := h i s r hw
    cases s
    · exact this.1 rfl
    · exact fun h9 => by have := this.2 h9; cases this

/-- The first numbers of the tape: the split and the sides. -/
theorem tape_law (B : Set unitInterval) (hB : MeasurableSet B) (w : List Step) :
    tapeLaw {τ | τ [] 0 ∈ B ∧ FairWord τ w} ≤ volume B * coins w := by
  let t : ℕ → Set unitInterval := fun i => match i with | 0 => B | i + 1 => sideSet w[i]?
  have ht : ∀ i, MeasurableSet (t i) := by
    rintro (_ | i)
    · exact hB
    · exact sideSet_measurable _
  have h1 : {τ : Tape | τ [] 0 ∈ B ∧ FairWord τ w} ⊆
      (fun τ : Tape => τ []) ⁻¹' Set.pi (Finset.range (w.length + 1)) t := by
    rintro τ ⟨h1, h2⟩ (_ | i) -
    · exact h1
    · exact fair_mem h2 i
  have hm : MeasurableSet (Set.pi (Finset.range (w.length + 1)) t) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun i _ => ht i
  refine (measure_mono h1).trans (le_of_eq ?_)
  have h2 : tapeLaw.map (fun τ : Tape => τ []) = Measure.infinitePi fun _ : ℕ => volume :=
    (measurePreserving_eval_infinitePi (fun _ : List ℕ =>
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))) []).map_eq
  have h4 : Measurable fun τ : Tape => τ [] := measurable_pi_apply ([] : List ℕ)
  rw [← Measure.map_apply h4 hm, h2, Measure.infinitePi_pi _ fun i _ => ht i,
    Finset.prod_range_succ', mul_comm]
  congr 1
  have h3 : ∀ w : List Step, ∏ i ∈ Finset.range w.length, volume (sideSet w[i]?) = coins w := by
    intro w
    induction w with
    | nil => simp [coins]
    | cons a w ih =>
      rw [List.length_cons, Finset.prod_range_succ']
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ih, sideSet_volume]
      simp [coins, mul_comm]
  exact h3 w

/-- The law of the split. -/
def splitLaw (k : ℕ) : Measure SideLengths := (volume : Measure unitInterval).map (splitOf k)

theorem splitOf_measurable (k : ℕ) : Measurable (splitOf k) := by
  have h : Measurable fun u : unitInterval => ⌊(u : ℝ) * ((k - 1 : ℕ) : ℝ)⌋₊ :=
    Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  exact (Measurable.of_discrete (f := fun m : ℕ =>
    (⟨min m (k - 2), k - 2 - min m (k - 2)⟩ : SideLengths))).comp h

instance (k : ℕ) : IsProbabilityMeasure (splitLaw k) :=
  (Measure.isProbabilityMeasure_map_iff (splitOf_measurable k).aemeasurable).2 inferInstance

theorem finite_law (k : ℕ) (b : SideLengths) (w : List Step) (S : Set Filling) :
    finiteLaw k {x | x.1 ∈ S ∧ splitOf k (x.2 [] 0) = b ∧ FairWord x.2 w} ≤
      splitLaw k {b} * (coins w * crit k S) := by
  have h1 : {x : FDisk | x.1 ∈ S ∧ splitOf k (x.2 [] 0) = b ∧ FairWord x.2 w} =
      S ×ˢ {τ : Tape | τ [] 0 ∈ splitOf k ⁻¹' {b} ∧ FairWord τ w} := by
    ext x; exact Iff.rfl
  have h2 := tape_law (splitOf k ⁻¹' {b}) (splitOf_measurable k (measurableSet_singleton b)) w
  rw [h1, finiteLaw, Measure.prod_prod, splitLaw, Measure.map_apply (splitOf_measurable k)
    (measurableSet_singleton b), ← mul_assoc, mul_comm]
  exact mul_le_mul_left h2 _

#print axioms finite_law
end CriticalFK.P487
