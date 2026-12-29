import CriticalFK.P1664Rules
import CriticalFK.P483Words
import CriticalFK.P480Stop

/-! P1594: probabilities of words of the peeling which are described through a stopping rule: the r-th large
jump is bad, or it is followed by many steps without a cut off boundary. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open F14 S08 S48 P1664

/-- Words at which the rule stops exactly. -/
def Stopped (g : Rule) (u : List Step) : Prop := g u = some u.length

theorem stopped_take {g : Rule} (hg : Stops g) {w : List Step} {l : ℕ} (h : g w = some l) :
    l ≤ w.length ∧ Stopped g (w.take l) := by
  obtain ⟨h1, h2⟩ := hg w l h
  refine ⟨h1, ?_⟩
  have h3 : (w.take l).length = l := by simp [h1]
  unfold Stopped
  rw [h3]
  exact h2 _ h3.ge (by simp)

theorem stopped_prefix {g : Rule} (hg : Stops g) {u v : List Step} (hu : Stopped g u) (hv : Stopped g v)
    (h : u <+: v) : u = v := by
  have h1 := (hg u _ hu).2 v h.length_le (by rw [List.take_length]; exact (List.prefix_iff_eq_take.1 h).symm)
  have h2 : u.length = v.length := Option.some.inj (h1.symm.trans hv)
  exact h.eq_of_length h2

/-- Sequences which begin with a given word. -/
def cyl (w : List Step) : Set PeelingSequence := {s | ∀ i a, w[i]? = some a → s i = some a}

theorem cyl_mass (b : SideLengths) (w : List Step) : peelingSequenceLaw b (cyl w) = peelWordMass b w := by
  have h1 := (P483.sequence_spec b).2.2 w.length w.get
  rw [List.ofFn_get] at h1
  rw [← h1]
  congr 1
  ext s
  constructor
  · intro hs i
    exact hs i _ (by rw [List.getElem?_eq_getElem i.2]; rfl)
  · intro hs i a h
    obtain ⟨hi, h2⟩ := List.getElem?_eq_some_iff.1 h
    rw [← h2]; exact hs ⟨i, hi⟩

theorem cyl_measurable (w : List Step) : MeasurableSet (cyl w) := by
  have e : cyl w = ⋂ i, ⋂ a, ⋂ _ : w[i]? = some a, {s : PeelingSequence | s i = some a} := by
    ext s; simp [cyl]
  rw [e]
  have := P163.countable_step
  exact .iInter fun i => .iInter fun a => .iInter fun _ => measurable_pi_apply i (measurableSet_singleton _)

theorem cyl_prefix {s : PeelingSequence} {u v : List Step} (hu : s ∈ cyl u) (hv : s ∈ cyl v)
    (h : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i u.length with hi | hi
  · rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hi.trans_le h)]
    exact (hu i _ (List.getElem?_eq_getElem hi)).symm.trans (hv i _ (List.getElem?_eq_getElem (hi.trans_le h)))
  · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (by simp [hi])]

/-- A stopping rule stops once. -/
theorem stopped_sum {g : Rule} (hg : Stops g) (b : SideLengths) :
    (∑' u, if Stopped g u then peelWordMass b u else 0) ≤ 1 := by
  have := P163.countable_step
  have : IsProbabilityMeasure (peelingSequenceLaw b) := (P483.sequence_spec b).1
  let A : List Step → Set PeelingSequence := fun u => if Stopped g u then cyl u else ∅
  have hA : ∀ u, MeasurableSet (A u) := fun u => by
    simp only [A]; split_ifs
    · exact cyl_measurable u
    · exact .empty
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro u v huv
    refine Set.disjoint_left.2 fun s hu hv => huv ?_
    simp only [A] at hu hv
    split_ifs at hu hv with h1 h2 h2
    · rcases le_total u.length v.length with h | h
      · exact stopped_prefix hg h1 h2 (cyl_prefix hu hv h)
      · exact (stopped_prefix hg h2 h1 (cyl_prefix hv hu h)).symm
    all_goals simp at hu hv
  have e : ∀ u, (if Stopped g u then peelWordMass b u else 0) = peelingSequenceLaw b (A u) := fun u => by
    simp only [A]; split_ifs
    · exact (cyl_mass b u).symm
    · simp
  rw [tsum_congr e, ← measure_iUnion hd hA]
  exact prob_le_one

/-- Union bound over beginnings of the word. -/
theorem begin_le {ι : Type} [Countable ι] (b : SideLengths) (W : ι → List Step) (Q : ι → Prop)
    {B : Set (List Step)} (h : ∀ w ∈ B, ∃ i, Q i ∧ W i <+: w) :
    peelingSequenceLaw b {s | stopWord s ∈ B} ≤ ∑' i, if Q i then peelWordMass b (W i) else 0 := by
  refine (measure_mono (t := ⋃ i, if Q i then cyl (W i) else ∅) fun s hs => ?_).trans
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_))
  · obtain ⟨i, hi, hp⟩ := h _ hs
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [ite_eq_left hi]
    intro j a hj
    refine P483.stopWord_get ?_
    obtain ⟨t, ht⟩ := hp
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1]
    exact hj
  · split_ifs
    · exact (cyl_mass b _).le
    · simp

theorem mass_append (b : SideLengths) (u v : List Step) : peelWordMass b (u ++ v) =
    match runLengths b u with | none => 0 | some c => peelWordMass b u * peelWordMass c v := by
  induction u generalizing b with
  | nil => simp [runLengths, peelWordMass]
  | cons a u ih =>
    rw [List.cons_append, P483.mass_cons, P483.mass_cons, runLengths]
    cases h : lengthStep b a with
    | none => simp
    | some c =>
      simp only [Option.bind_some]
      rw [ih]
      cases runLengths c u with
      | none => simp
      | some d => simp only [mul_assoc]

theorem mass_one (b : SideLengths) (a : Step) : peelWordMass b [a] = peelStepMass b a := by
  rw [P483.mass_cons]
  cases h : lengthStep b a with
  | none => simp [peelStepMass, h]
  | some c => simp [peelWordMass]

/-- Words of L steps which have only children without boundary. -/
def Bare (L : ℕ) (v : List Step) : Prop := v.length = L ∧ ∀ a ∈ v, a.child = 0

theorem bare_sum {θ : ℝ≥0∞} (hθ : ∀ b, (∑' a, if Step.child a = 0 then peelStepMass b a else 0) ≤ θ)
    (L : ℕ) (b : SideLengths) : (∑' v, if Bare L v then peelWordMass b v else 0) ≤ θ ^ L := by
  induction L generalizing b with
  | zero =>
    rw [tsum_eq_single []]
    · simp [Bare, peelWordMass]
    · intro v hv; exact ite_eq_right fun h => hv (List.length_eq_zero_iff.1 h.1)
  | succ L ih =>
    rw [P161.tsum_list_cons _ (by simp [Bare]), pow_succ, mul_comm]
    refine le_trans ?_ (mul_le_mul_left (hθ b) _)
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases ha : a.child = 0
    · rw [ite_eq_left ha]
      cases h : lengthStep b a with
      | none => simp [P483.mass_cons, h]
      | some c =>
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (ih c) _)
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun v => ?_
        have e : Bare (L+1) (a :: v) ↔ Bare L v := by simp [Bare, ha]
        by_cases hv : Bare L v
        · rw [ite_eq_left (e.2 hv), ite_eq_left hv, P483.mass_cons, h]
        · rw [ite_eq_right fun h => hv (e.1 h), ite_eq_right hv, mul_zero]
    · rw [ite_eq_right ha, zero_mul]
      refine le_of_eq (ENNReal.tsum_eq_zero.2 fun v => ite_eq_right fun h => ha (h.2 a (by simp)))

/-- **After a stopping rule** L bare steps are unlikely. -/
theorem bare_after {θ : ℝ≥0∞} (hθ : ∀ b, (∑' a, if Step.child a = 0 then peelStepMass b a else 0) ≤ θ)
    {g : Rule} (hg : Stops g) (L : ℕ) (b : SideLengths) {B : Set (List Step)}
    (hB : ∀ w ∈ B, ∃ l, g w = some l ∧ l + L ≤ w.length ∧ ∀ i a, l ≤ i → i < l + L → w[i]? = some a → a.child = 0) :
    peelingSequenceLaw b {s | stopWord s ∈ B} ≤ θ ^ L := by
  have := P163.countable_step
  refine (begin_le b (fun p : List Step × List Step => p.1 ++ p.2) (fun p => Stopped g p.1 ∧ Bare L p.2)
    fun w hw => ?_).trans ?_
  · obtain ⟨l, h1, h2, h3⟩ := hB w hw
    refine ⟨(w.take l, (w.drop l).take L), ⟨(stopped_take hg h1).2, ?_, ?_⟩, ?_⟩
    · simp; omega
    · intro a ha
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
      have hi' : i < L := by simp at hi; omega
      refine h3 (l+i) a (by omega) (by omega) ?_
      rw [← he, List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem]
    · dsimp only
      rw [← List.take_add]; exact List.take_prefix _ _
  · rw [ENNReal.tsum_prod']
    refine (ENNReal.tsum_le_tsum (g := fun u => (if Stopped g u then peelWordMass b u else 0) * θ ^ L)
      fun u => ?_).trans ?_
    · by_cases hu : Stopped g u
      · simp only [hu, true_and, ite_true]
        cases h : runLengths b u with
        | none =>
          refine (le_of_eq (ENNReal.tsum_eq_zero.2 fun v => ?_)).trans zero_le
          rw [mass_append, h]; simp
        | some c =>
          refine le_trans (le_of_eq ?_) (mul_le_mul_right (bare_sum hθ L c) _)
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun v => ?_
          rw [mass_append, h]; split_ifs <;> simp
      · simp [hu]
    · rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left' (stopped_sum hg b)

theorem jumps_snoc (L : ℝ) (f : Bool) (u : List Step) (a : Step) :
    jumps L f (u ++ [a]) = jumps L f u ++ if big L f (some a) then [u.length] else [] := by
  obtain ⟨t, -, h⟩ := jumps_split L f (u ++ [a]) (l := u.length) (by simp)
  unfold jumps
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · refine List.filter_congr fun i hi => ?_
    rw [List.getElem?_append_left (List.mem_range.1 hi)]
  · simp [List.filter_cons]

/-- Where the rule of the r-th large jump stops. -/
theorem stopped_snoc (L : ℝ) (f : Bool) (r : ℕ) (u : List Step) (a : Step) (ha : big L f (some a) = true) :
    Stopped (fun w => (jumpRule L f r w).map (· + 1)) (u ++ [a]) ↔ (jumps L f u).length = r := by
  unfold Stopped jumpRule
  dsimp only
  rw [jumps_snoc, ite_eq_left ha]
  have hlt : ∀ i ∈ jumps L f u, i < u.length := fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := Option.map_eq_some_iff.1 h
    have hj2 : j = u.length := by simpa using hj'
    subst hj2
    rcases lt_trichotomy r (jumps L f u).length with hr | hr | hr
    · rw [List.getElem?_append_left hr] at hj
      exact absurd (hlt _ (List.mem_of_getElem? hj)) (lt_irrefl _)
    · exact hr.symm
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · rintro rfl
    simp

/-- **The r-th large jump is bad** with a probability not above the worst conditional one. -/
theorem bad_jump {Bad : Set Step} {δ : ℝ≥0∞} (L : ℝ) (f : Bool) (hb : ∀ a ∈ Bad, big L f (some a) = true)
    (h : ∀ c, (∑' a, if a ∈ Bad then peelStepMass c a else 0) ≤
      δ * ∑' a, if big L f (some a) = true then peelStepMass c a else 0) (r : ℕ) (b : SideLengths)
    {B : Set (List Step)} (hB : ∀ w ∈ B, ∃ j a, jumpRule L f r w = some j ∧ w[j]? = some a ∧ a ∈ Bad) :
    peelingSequenceLaw b {s | stopWord s ∈ B} ≤ δ := by
  have := P163.countable_step
  have hg := jump_stops L f r
  have hi : Function.Injective fun p : List Step × Step => p.1 ++ [p.2] := by
    rintro ⟨u, a⟩ ⟨v, c⟩ h
    simpa using h
  refine (begin_le b (fun p : List Step × Step => p.1 ++ [p.2])
    (fun p => (jumps L f p.1).length = r ∧ p.2 ∈ Bad) fun w hw => ?_).trans ?_
  · obtain ⟨j, a, h1, h2, h3⟩ := hB w hw
    have h4 := (stopped_take (l := j+1) hg (by rw [h1]; rfl)).2
    have h5 : w.take (j+1) = w.take j ++ [a] := by
      rw [List.take_add_one, h2]; rfl
    refine ⟨(w.take j, a), ⟨?_, h3⟩, ?_⟩
    · rw [h5] at h4; exact (stopped_snoc L f r _ a (hb a h3)).1 h4
    · dsimp only; rw [← h5]; exact List.take_prefix _ _
  · calc _ ≤ ∑' p : List Step × Step, δ * (if (jumps L f p.1).length = r ∧ big L f (some p.2) = true then
          peelWordMass b (p.1 ++ [p.2]) else 0) := by
          rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
          refine ENNReal.tsum_le_tsum fun u => ?_
          by_cases hu : (jumps L f u).length = r
          · simp only [hu, true_and]
            rw [ENNReal.tsum_mul_left]
            simp only [mass_append, mass_one]
            cases runLengths b u with
            | none => simp
            | some c =>
              have e : ∀ (S : Step → Prop) [DecidablePred S], (∑' a, if S a then peelWordMass b u * peelStepMass c a else 0) =
                  peelWordMass b u * ∑' a, if S a then peelStepMass c a else 0 := fun S _ => by
                rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by split_ifs <;> simp
              dsimp only
              rw [e, e, mul_left_comm]
              gcongr
              exact h c
          · simp [hu]
      _ = δ * ∑' p : List Step × Step, (if (jumps L f p.1).length = r ∧ big L f (some p.2) = true then
          peelWordMass b (p.1 ++ [p.2]) else 0) := ENNReal.tsum_mul_left
      _ ≤ δ * 1 := by
          gcongr
          refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ((ENNReal.tsum_comp_le_tsum_of_injective hi
            fun u => if Stopped (fun w => (jumpRule L f r w).map (· + 1)) u then peelWordMass b u else 0).trans
              (stopped_sum hg b))
          split_ifs with h1 h2 <;> try simp
          exact absurd ((stopped_snoc L f r _ _ h1.2).2 h1.1) h2
      _ = δ := mul_one _

end CriticalFK.P1594
