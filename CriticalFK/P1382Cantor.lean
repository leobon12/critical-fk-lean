import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Kernel.Basic

/-! P1382: an explicit reader of a uniform variable which represents every law on sequences of bits.
If the masses of all finite words converge, the readings converge bit by bit, for almost every uniform value. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1382

/-- Sequences of bits. -/
abbrev Bits := ℕ → Bool

/-- The first n bits, the last one in front. -/
def pre : ℕ → Bits → List Bool
  | 0, _ => []
  | n + 1, x => x n :: pre n x

@[simp] theorem pre_length (n : ℕ) (x : Bits) : (pre n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

/-- Left end of the interval of a word. -/
def low (m : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | false :: s => low m s
  | true :: s => low m s + m (false :: s)

def word (m : List Bool → ℝ) (u : ℝ) : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (low m (true :: word m u n) ≤ u) :: word m u n

/-- The reader. -/
def rep (m : List Bool → ℝ) (u : ℝ) : Bits := fun n => decide (low m (true :: word m u n) ≤ u)

theorem pre_rep (m : List Bool → ℝ) (u : ℝ) (n : ℕ) : pre n (rep m u) = word m u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, word, ih, rep]

structure Masses (m : List Bool → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ m s
  one : m [] = 1
  add : ∀ s, m s = m (false :: s) + m (true :: s)

theorem low_nonneg {m} (h : Masses m) : ∀ s, 0 ≤ low m s
  | [] => le_rfl
  | false :: s => low_nonneg h s
  | true :: s => add_nonneg (low_nonneg h s) (h.nonneg _)

theorem low_le {m} (h : Masses m) : ∀ s, low m s + m s ≤ 1
  | [] => by simp [low, h.one]
  | false :: s => by
    have := low_le h s; have := h.add s; have := h.nonneg (true :: s)
    simp only [low]; linarith
  | true :: s => by
    have := low_le h s; have := h.add s
    simp only [low]; linarith

theorem word_mem {m} (h : Masses m) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    low m (word m u n) ≤ u ∧ u < low m (word m u n) + m (word m u n) := by
  induction n with
  | zero => simpa [word, low, h.one] using ⟨h0, h1⟩
  | succ n ih =>
    have ha := h.add (word m u n)
    by_cases hc : low m (true :: word m u n) ≤ u
    · have e : word m u (n + 1) = true :: word m u n := by simp [word, hc]
      rw [e]
      refine ⟨hc, ?_⟩
      simp only [low]; linarith [ih.2]
    · have e : word m u (n + 1) = false :: word m u n := by simp [word, hc]
      rw [e]
      refine ⟨ih.1, ?_⟩
      simp only [low, not_le] at hc ⊢
      exact hc

theorem word_unique {m} (h : Masses m) {u : ℝ} : ∀ s : List Bool,
    low m s ≤ u → u < low m s + m s → word m u s.length = s
  | [], _, _ => rfl
  | false :: s, a, b => by
    simp only [low] at a b
    have e := word_unique h s a (by have := h.add s; have := h.nonneg (true :: s); linarith)
    simp only [List.length_cons, word, e]
    have : ¬ low m (true :: s) ≤ u := by simp only [low, not_le]; exact b
    simp [this]
  | true :: s, a, b => by
    have a' : low m s + m (false :: s) ≤ u := a
    have b' : u < low m s + m (false :: s) + m (true :: s) := b
    have p1 := h.nonneg (false :: s)
    have p2 := h.add s
    have e := word_unique (u := u) h s (by linarith) (by linarith)
    simp only [List.length_cons, word, e]
    simp [a]

theorem word_iff {m} (h : Masses m) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (s : List Bool) :
    word m u s.length = s ↔ low m s ≤ u ∧ u < low m s + m s := by
  refine ⟨fun e => ?_, fun e => word_unique h s e.1 e.2⟩
  have := word_mem h h0 h1 s.length
  rwa [e] at this

theorem volume_word {m} (h : Masses m) (s : List Bool) :
    (volume : Measure I) {u | word m u s.length = s} = ENNReal.ofReal (m s) := by
  have a0 := low_nonneg h s
  have a1 := low_le h s
  have a2 := h.nonneg s
  have e : (volume : Measure I) {u | word m u s.length = s} =
      volume (Ico (⟨low m s, a0, by linarith⟩ : I) ⟨low m s + m s, by linarith, a1⟩) := by
    refine measure_congr ?_
    have hn : ∀ᵐ u : I, u ≠ 1 := by simp [ae_iff]
    filter_upwards [hn] with u hu
    have h1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun e => hu (Subtype.ext e)
    exact propext (word_iff h u.2.1 h1 s)
  rw [e, unitInterval.volume_Ico]
  congr 1
  simp

theorem measurable_low (s : List Bool) : Measurable fun m : List Bool → ℝ => low m s := by
  induction s with
  | nil => exact measurable_const
  | cons b s ih =>
    cases b
    · exact ih
    · exact ih.add (measurable_pi_apply _)

instance : MeasurableSpace (List Bool) := ⊤
instance : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩

theorem measurable_pre (n : ℕ) : Measurable (pre n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable fun p : Bool × List Bool => p.1 :: p.2).comp
      ((measurable_pi_apply n).prodMk ih)

theorem measurable_bit (s : List Bool) :
    Measurable fun p : (List Bool → ℝ) × ℝ => decide (low p.1 (true :: s) ≤ p.2) :=
  measurable_to_bool (by
    have : (fun p : (List Bool → ℝ) × ℝ => decide (low p.1 (true :: s) ≤ p.2)) ⁻¹' {true} =
        {p | low p.1 (true :: s) ≤ p.2} := by ext; simp
    rw [this]
    exact measurableSet_le ((measurable_low (true :: s)).comp measurable_fst) measurable_snd)

theorem measurable_word (n : ℕ) : Measurable fun p : (List Bool → ℝ) × ℝ => word p.1 p.2 n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun q : List Bool × ((List Bool → ℝ) × ℝ) =>
        decide (low q.2.1 (true :: q.1) ≤ q.2.2) :=
      measurable_from_prod_countable_right fun s => measurable_bit s
    exact (measurable_of_countable fun p : Bool × List Bool => p.1 :: p.2).comp
      ((h.comp (ih.prodMk measurable_id)).prodMk ih)

theorem measurable_rep : Measurable fun p : (List Bool → ℝ) × ℝ => rep p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  have h : Measurable fun q : List Bool × ((List Bool → ℝ) × ℝ) =>
      decide (low q.2.1 (true :: q.1) ≤ q.2.2) :=
    measurable_from_prod_countable_right fun s => measurable_bit s
  exact h.comp ((measurable_word n).prodMk measurable_id)

/-- Two finite laws on sequences of bits with the same masses of words are equal. -/
theorem ext_words {μ ν : Measure Bits} [IsFiniteMeasure μ]
    (h : ∀ s : List Bool, μ {x | pre s.length x = s} = ν {x | pre s.length x = s}) : μ = ν := by
  let C : Set (Set Bits) := {A | A = ∅ ∨ ∃ s : List Bool, A = {x | pre s.length x = s}}
  have mono : ∀ (k n : ℕ) (x y : Bits), pre (n + k) x = pre (n + k) y → pre n x = pre n y := by
    intro k n x y
    induction k with
    | zero => exact id
    | succ k ih => exact fun e => ih (List.cons.inj e).2
  refine ext_of_generate_finite C ?_ ?_ ?_ ?_
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun n => ?_
      rintro _ ⟨B, -, rfl⟩
      have : (fun x : Bits => x n) ⁻¹' B =
          ⋃ s ∈ {s : List Bool | s.length = n + 1 ∧ s.headD false ∈ B}, {x | pre s.length x = s} := by
        ext x
        simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · intro hx
          exact ⟨pre (n + 1) x, ⟨by simp, by simpa [pre] using hx⟩, by simp⟩
        · rintro ⟨s, ⟨hs, hB⟩, e⟩
          rw [hs] at e
          rw [← e] at hB
          simpa [pre] using hB
      rw [this]
      exact MeasurableSet.biUnion (to_countable _) fun s _ =>
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨s, rfl⟩)
    · rintro A (rfl | ⟨s, rfl⟩)
      · exact MeasurableSet.empty
      · exact measurable_pre _ (measurableSet_singleton s)
  · rintro A (rfl | ⟨s, rfl⟩) B (rfl | ⟨t, rfl⟩) hn
    · simp at hn
    · simp at hn
    · simp at hn
    · obtain ⟨x, hx, hy⟩ := hn
      simp only [mem_ofPred_eq] at hx hy
      rcases le_total s.length t.length with hl | hl
      · refine Or.inr ⟨t, ?_⟩
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
        intro hz
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
        exact (mono k _ _ _ (by rw [← hk, hz, hy])).trans hx
      · refine Or.inr ⟨s, ?_⟩
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
        intro hz
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
        exact (mono k _ _ _ (by rw [← hk, hz, hx])).trans hy
  · rintro A (rfl | ⟨s, rfl⟩)
    · simp
    · exact h s
  · simpa [pre] using h []

/-- Masses of a law. -/
def mass (μ : Measure Bits) (s : List Bool) : ℝ := μ.real {x | pre s.length x = s}

theorem measurableSet_word (s : List Bool) : MeasurableSet {x | pre s.length x = s} :=
  measurable_pre _ (measurableSet_singleton s)

theorem masses_mass (μ : Measure Bits) [IsProbabilityMeasure μ] : Masses (mass μ) where
  nonneg _ := measureReal_nonneg
  one := by simp [mass, pre]
  add s := by
    unfold mass
    rw [← measureReal_union ?_ (measurableSet_word _)]
    · congr 1
      ext x
      simp only [List.length_cons, pre, mem_ofPred_eq, mem_union, List.cons.injEq]
      cases x s.length <;> simp
    · refine disjoint_left.2 fun x hx hy => ?_
      simp only [List.length_cons, pre, mem_ofPred_eq, List.cons.injEq] at hx hy
      simp [hx.1] at hy

/-- The law with given masses. -/
def lawOf (m : List Bool → ℝ) : Measure Bits := (volume : Measure I).map fun u : I => rep m u

theorem measurable_rep_right (m : List Bool → ℝ) : Measurable fun u : I => rep m u :=
  measurable_rep.comp (measurable_const.prodMk measurable_subtype_coe)

instance (m : List Bool → ℝ) : IsProbabilityMeasure (lawOf m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rep_right m).aemeasurable).2 inferInstance

theorem lawOf_word {m} (h : Masses m) (s : List Bool) :
    lawOf m {x | pre s.length x = s} = ENNReal.ofReal (m s) := by
  rw [lawOf, Measure.map_apply (measurable_rep_right m) (measurableSet_word s), ← volume_word h s]
  simp only [preimage_ofPred_eq, pre_rep]

theorem lawOf_mass (μ : Measure Bits) [IsProbabilityMeasure μ] : lawOf (mass μ) = μ :=
  ext_words fun s => by
    rw [lawOf_word (masses_mass μ), mass, ofReal_measureReal]

theorem mass_lawOf {m} (h : Masses m) : mass (lawOf m) = m := by
  ext s
  rw [mass, measureReal_def, lawOf_word h, ENNReal.toReal_ofReal (h.nonneg s)]

/-- **Convergence.** -/
theorem rep_eventually {m : ℕ → List Bool → ℝ} {m' : List Bool → ℝ}
    (h : ∀ s, Tendsto (fun j => m j s) atTop (𝓝 (m' s))) {u : ℝ} (hu : ∀ s, u ≠ low m' s) (n : ℕ) :
    ∀ᶠ j in atTop, rep (m j) u n = rep m' u n := by
  have hl : ∀ s, Tendsto (fun j => low (m j) s) atTop (𝓝 (low m' s)) := by
    intro s
    induction s with
    | nil => exact tendsto_const_nhds
    | cons b s ih =>
      cases b
      · exact ih
      · exact ih.add (h _)
  have bit : ∀ s, ∀ᶠ j in atTop, decide (low (m j) s ≤ u) = decide (low m' s ≤ u) := by
    intro s
    rcases (hu s).lt_or_gt with a | a
    · filter_upwards [(hl s).eventually_const_lt a] with j hj
      simp [not_le.2 hj, not_le.2 a]
    · filter_upwards [(hl s).eventually_lt_const a] with j hj
      simp [hj.le, a.le]
  have hw : ∀ n, ∀ᶠ j in atTop, word (m j) u n = word m' u n := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, bit (true :: word m' u n)] with j h1 h2
      simp only [word, h1, h2]
  filter_upwards [hw n, bit (true :: word m' u n)] with j h1 h2
  simp only [rep, h1, h2]

theorem ae_ne_low (m : List Bool → ℝ) : ∀ᵐ u : I, ∀ s, (u : ℝ) ≠ low m s := by
  refine ae_all_iff.2 fun s => ?_
  have : {u : I | ¬ (u : ℝ) ≠ low m s}.Subsingleton := fun a ha b hb => by
    simp only [ne_eq, not_not, mem_ofPred_eq] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  exact this.measure_zero _

theorem Masses.lim {m : ℕ → List Bool → ℝ} {m' : List Bool → ℝ} (h : ∀ j, Masses (m j))
    (hl : ∀ s, Tendsto (fun j => m j s) atTop (𝓝 (m' s))) : Masses m' where
  nonneg s := ge_of_tendsto' (hl s) fun j => (h j).nonneg s
  one := tendsto_nhds_unique (hl []) (by simp [(h _).one])
  add s := tendsto_nhds_unique (hl s) (by simpa only [(h _).add s] using (hl _).add (hl _))

end CriticalFK.P1382
