import CriticalFK.P480Mass
import CriticalFK.P348Seeds

/-! P480: upper bounds for the probabilities of finished explorations. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48 F14

/-- A sequence of independent uniform numbers. -/
def seqLaw : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure seqLaw := by unfold seqLaw; infer_instance

def coinsOf (u : ℕ → unitInterval) (i : ℕ) : Side := coin (u i)

theorem coinsOf_measurable : Measurable coinsOf :=
  measurable_pi_iff.2 fun i => coin_measurable.comp (measurable_pi_apply i)

theorem shift_measurable {X : Type*} [MeasurableSpace X] : Measurable fun (κ : ℕ → X) (i : ℕ) => κ (i + 1) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)

theorem head_measurable {X : Type*} [MeasurableSpace X] : Measurable fun κ : ℕ → X => κ 0 := measurable_pi_apply 0

theorem full_measurable (w : List Step) : ∀ (D : S08.Filling) (b : S08.SideLengths) (l : List S08.Filling),
    MeasurableSet {κ : ℕ → Side | Full κ D b w l} := by
  induction w with
  | nil =>
    intro D b l
    exact head_measurable (t := {s : Side | D.1 = b.perimeter ∧ l = [D] ∧ HaltS s b D}) .of_discrete
  | cons a w ih =>
    intro D b l
    have : {κ : ℕ → Side | Full κ D b (a :: w) l} = ⋃ (C : S08.Filling), ⋃ (E : S08.Filling), ⋃ (c : S08.SideLengths),
        {κ : ℕ → Side | κ 0 ∈ {s | D.1 = b.perimeter ∧ S08.lengthStep b a = some c ∧ Fits s a ∧ FAttach D a C E ∧ l = C :: l.tail}} ∩
          (fun κ i => κ (i + 1)) ⁻¹' {κ | Full κ E c w l.tail} := by
      ext κ
      simp only [mem_iUnion]
      constructor
      · rintro ⟨C, l', E, c, rfl, h1, h2, h3, h4, h5⟩
        exact ⟨C, E, c, ⟨h1, h2, h3, h4, rfl⟩, h5⟩
      · rintro ⟨C, E, c, ⟨h1, h2, h3, h4, h6⟩, h5⟩
        exact ⟨C, l.tail, E, c, h6, h1, h2, h3, h4, h5⟩
    rw [this]
    refine .iUnion fun C => .iUnion fun E => .iUnion fun c => .inter ?_ (shift_measurable (ih E c _))
    exact head_measurable .of_discrete

/-- The disk and the coins. -/
abbrev Sample := S08.Filling × (ℕ → unitInterval)
def sampleLaw (p : ℕ) : Measure Sample := (crit p).prod seqLaw
instance (p : ℕ) : IsProbabilityMeasure (sampleLaw p) := by unfold sampleLaw; infer_instance

def fullSet (b : S08.SideLengths) (w : List Step) (l : List S08.Filling) : Set Sample :=
  {x | Full (coinsOf x.2) x.1 b w l}

theorem countable_fst_measurable {Y : Type*} [MeasurableSpace Y] {S : Set (S08.Filling × Y)}
    (h : ∀ D, MeasurableSet {y | (D, y) ∈ S}) : MeasurableSet S := by
  have : S = ⋃ D, ({D} : Set S08.Filling) ×ˢ {y | (D, y) ∈ S} := by
    ext ⟨D, y⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨D, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  rw [this]
  exact .iUnion fun D => (measurableSet_singleton D).prod (h D)

theorem fullSet_measurable (b w l) : MeasurableSet (fullSet b w l) :=
  countable_fst_measurable fun D => coinsOf_measurable (full_measurable w D b l)

/-- The probability that there is no admissible step, and that the disk is `E`. -/
def haltMass (b : S08.SideLengths) (E : S08.Filling) : ℝ≥0∞ :=
  crit b.perimeter {E} * volume {u : unitInterval | HaltS (coin u) b E}

theorem haltS_measurable (b E) : MeasurableSet {u : unitInterval | HaltS (coin u) b E} :=
  coin_measurable (t := {s | HaltS s b E}) .of_discrete

theorem seq_head_tail {F : Set unitInterval} {G : Set (ℕ → unitInterval)} (hF : MeasurableSet F) (hG : MeasurableSet G) :
    seqLaw {u | u 0 ∈ F ∧ (fun i => u (i + 1)) ∈ G} = volume F * seqLaw G := by
  have h := P348.infinitePi_head_tail (volume : Measure unitInterval)
  have h2 := congrArg (fun m => m (F ×ˢ G)) h
  simp only [Measure.prod_prod] at h2
  rw [Measure.map_apply ((measurable_pi_apply 0).prodMk shift_measurable) (hF.prod hG)] at h2
  exact h2

/-- The bound for a finished exploration, step by step. -/
def bound : S08.SideLengths → List Step → List S08.Filling → ℝ≥0∞
  | b, [], [E] => haltMass b E
  | b, a :: w, C :: l => match S08.lengthStep b a with
    | none => 0
    | some c => S08.peelStepMass b a * (crit a.child {C} * bound c w l)
  | _, _, _ => 0

theorem fullSet_le (w : List Step) : ∀ (b : S08.SideLengths) (l : List S08.Filling),
    sampleLaw b.perimeter (fullSet b w l) ≤ bound b w l := by
  induction w with
  | nil =>
    intro b l
    rcases l with _ | ⟨E, _ | ⟨C, l⟩⟩
    · rw [show fullSet b [] [] = ∅ from eq_empty_of_forall_notMem fun x h => by simpa using h.2.1, measure_empty]
      exact bot_le
    · have h1 : fullSet b [] [E] ⊆ ({E} : Set S08.Filling) ×ˢ {u | u 0 ∈ {u : unitInterval | HaltS (coin u) b E} ∧
          (fun i => u (i + 1)) ∈ univ} := by
        rintro ⟨D, u⟩ ⟨-, h2, h3⟩
        obtain rfl : E = D := by simpa using h2
        exact ⟨rfl, h3, trivial⟩
      refine (measure_mono h1).trans ?_
      rw [sampleLaw, Measure.prod_prod, seq_head_tail (haltS_measurable b E) .univ, measure_univ, mul_one]
      exact le_rfl
    · rw [show fullSet b [] (E :: C :: l) = ∅ from eq_empty_of_forall_notMem fun x h => by simpa using h.2.1, measure_empty]
      exact bot_le
  | cons a w ih =>
    intro b l
    rcases l with _ | ⟨C, l⟩
    · rw [show fullSet b (a :: w) [] = ∅ from eq_empty_of_forall_notMem fun x h => by
        obtain ⟨_, _, _, _, h, -⟩ := h; simp at h, measure_empty]
      exact bot_le
    · cases hc : S08.lengthStep b a with
      | none =>
        rw [show fullSet b (a :: w) (C :: l) = ∅ from eq_empty_of_forall_notMem fun x h => by
          obtain ⟨_, _, _, _, _, _, h, -⟩ := h; simp [hc] at h, measure_empty]
        exact bot_le
      | some c =>
        rw [bound, hc]
        have h1 : fullSet b (a :: w) (C :: l) ⊆ ⋃ E : S08.Filling,
            {D | D.1 = b.perimeter ∧ FAttach D a C E} ×ˢ
              {u | u 0 ∈ fitSet a ∧ (fun i => u (i + 1)) ∈ {u | Full (coinsOf u) E c w l}} := by
          rintro ⟨D, u⟩ ⟨C', l', E, c', h0, h2, h3, h4, h5, h6⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj h0
          obtain rfl : c = c' := Option.some.inj (hc.symm.trans h3)
          exact mem_iUnion.mpr ⟨E, ⟨h2, h5⟩, h4, h6⟩
        refine (measure_mono h1).trans ((measure_iUnion_le _).trans ?_)
        have h2 : ∀ E : S08.Filling, sampleLaw b.perimeter ({D | D.1 = b.perimeter ∧ FAttach D a C E} ×ˢ
              {u | u 0 ∈ fitSet a ∧ (fun i => u (i + 1)) ∈ {u | Full (coinsOf u) E c w l}}) ≤
            S08.peelStepMass b a * (crit a.child {C} * (crit c.perimeter {E} * seqLaw {u | Full (coinsOf u) E c w l})) := by
          intro E
          have hG : MeasurableSet {u | Full (coinsOf u) E c w l} := coinsOf_measurable (full_measurable w E c l)
          rw [sampleLaw, Measure.prod_prod, seq_head_tail (fitSet_measurable a) hG, ← mul_assoc]
          by_cases hE : ∃ D : S08.Filling, D.1 = b.perimeter ∧ FAttach D a C E
          · obtain ⟨D, hD, hA⟩ := hE
            have : {D | D.1 = b.perimeter ∧ FAttach D a C E} = {D} := by
              ext D'
              exact ⟨fun h => h.2.source_unique (h.1.trans hD.symm) hA, by rintro rfl; exact ⟨hD, hA⟩⟩
            rw [this, step_atom hD hc hA]
            exact le_of_eq (by ring)
          · have : {D | D.1 = b.perimeter ∧ FAttach D a C E} = ∅ :=
              eq_empty_of_forall_notMem fun D h => hE ⟨D, h⟩
            rw [this, measure_empty, zero_mul, zero_mul]
            exact bot_le
        refine (ENNReal.tsum_le_tsum h2).trans ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        refine mul_le_mul_right (mul_le_mul_right (le_trans (le_of_eq ?_) (ih c l)) _) _
        rw [sampleLaw, Measure.prod_apply (fullSet_measurable c w l), lintegral_countable']
        exact tsum_congr fun E => mul_comm _ _

end CriticalFK.P480
