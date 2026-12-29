import CriticalFK.P587Skeleton
import CriticalFK.P574Levels

/-! The tests of the earlier runs are, for a given history of one run, functions of tapes which
this run does not read. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace CriticalFK.P587
open I01 S08 P574

variable {d : ℕ} {t : Fin d → ℤ}

/-- An event which reads the start of run `ρ` and its continued word only. -/
def Shared (T : Set HelperSample) (t : Fin d → ℤ) (w : F14.Word) (p : ℕ) (u k : ℕ) : Prop :=
  ∀ x x' : HelperSample, x.main.1 = p → x'.main.1 = p → x.main.word = w → x'.main.word = w →
    (∀ i < k, earlier x t u i = earlier x' t u i) →
    helperAugmentedWord x t u k = helperAugmentedWord x' t u k → (x ∈ T ↔ x' ∈ T)

lemma aug_congr {x x' : HelperSample} {u k : ℕ}
    (hk : (scheduledRun x t u k).map runKey = (scheduledRun x' t u k).map runKey)
    (hw : earlier x t u k = earlier x' t u k)
    (ht : ∀ r r', scheduledRun x t u k = some r → scheduledRun x' t u k = some r' →
      ∀ l < F14.segmentBudget r.filling.1, (runTape x d u k).tail[l]?.getD (.left,0) =
        (runTape x' d u k).tail[l]?.getD (.left,0)) :
    helperAugmentedWord x t u k = helperAugmentedWord x' t u k := by
  unfold helperAugmentedWord
  unfold earlier at hw
  cases hr : scheduledRun x t u k with
  | none =>
    cases hr' : scheduledRun x' t u k with
    | none => rfl
    | some r' => simp [hr, hr'] at hk
  | some r =>
    cases hr' : scheduledRun x' t u k with
    | none => simp [hr, hr'] at hk
    | some r' =>
      have ht := ht r r' hr hr'
      rw [hr, hr'] at hk hw
      have h1 : r.filling.1 = r'.filling.1 := congrArg (fun x => x.2.1) (Option.some.inj hk)
      have h2 : r.trace.steps.map Prod.fst = r'.trace.steps.map Prod.fst := Option.some.inj hw
      have h3 : r.trace.steps.length = r'.trace.steps.length := by
        simpa using congrArg List.length h2
      dsimp only
      rw [← h1]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have h4 : r.trace.steps[i]?.map Prod.fst = r'.trace.steps[i]?.map Prod.fst := by
        rw [← List.getElem?_map, ← List.getElem?_map, h2]
      unfold HelperRun.increment
      cases h5 : r.trace.steps[i]? with
      | some a =>
        cases h6 : r'.trace.steps[i]? with
        | some b =>
          rw [h5, h6] at h4
          have : a.1 = b.1 := Option.some.inj h4
          simp only [this]
        | none => simp [h5, h6] at h4
      | none =>
        cases h6 : r'.trace.steps[i]? with
        | some b => simp [h5, h6] at h4
        | none =>
          simp only
          rw [← h3]
          exact ht _ (lt_of_le_of_lt (Nat.sub_le _ _) hi)

/-! ### The coordinates which are read by one run -/

def own (d u k : ℕ) : Set Site :=
  {s | (s.2.1 = false ∧ ∃ i ≤ k, s.1 = u*(2*d)+i) ∨ (s.2.1 = true ∧ s.1 = u*(2*d)+k)}
/-- The own coordinates from the first array, all others from the second one. -/
def mix (d u k : ℕ) (ω₁ ω : Tapes) : Tapes := fun s => if s ∈ own d u k then ω₁ s else ω s

lemma tail_get (z : FiniteBalancedSample) (ω : Tapes) {u k l : ℕ} (hk : k < 2*d)
    (hu : u ≤ z.word.length) (hl : l < tapeLength z) :
    (runTape (withTapes d z ω) d u k).tail[l]?.getD (.left,0) = tailAt ω (u*(2*d)+k) l := by
  rw [tape_withTapes z ω hk hu]
  simp [hl]

lemma runs_eq {z z' : FiniteBalancedSample} (hp : z.1 = z'.1) (hw : z.word = z'.word)
    {u i : ℕ} (hi : i < 2*d) (hu : u ≤ z.word.length)
    (hF : (balancedTrace z.code).fillingAt u = (balancedTrace z'.code).fillingAt u) {ω ω' : Tapes}
    (h : ∀ j ≤ i, ∀ c, ω (u*(2*d)+j,false,c) = ω' (u*(2*d)+j,false,c)) :
    scheduledRun (withTapes d z ω) t u i = scheduledRun (withTapes d z' ω') t u i := by
  rw [run_withTapes z t ω hi hu ω, run_withTapes z' t ω' hi (hw ▸ hu) ω', hF,
    seed_eq (x := withTapes d z ω) (x' := withTapes d z' ω') hp hw]
  refine helperRun_congr _ _ i fun j hj l hl => ?_
  rw [coinsAt_get _ _ hl, coinsAt_get _ _ hl, h j hj]

lemma mix_coin {u k : ℕ} (ω₁ ω : Tapes) {i : ℕ} (hi : i ≤ k) (c : ℕ) :
    mix d u k ω₁ ω (u*(2*d)+i,false,c) = ω₁ (u*(2*d)+i,false,c) := by
  have h : ((u*(2*d)+i,false,c) : Site) ∈ own d u k := Or.inl ⟨rfl,i,hi,rfl⟩
  unfold mix
  rw [ite_eq_left h]

lemma mix_tail {u k j : ℕ} (ω₁ ω : Tapes) (hj : j < u*(2*d)+k) (l : ℕ) :
    tailAt (mix d u k ω₁ ω) j l = tailAt ω j l := by
  have h : ((j,true,l) : Site) ∉ own d u k := by
    rintro (⟨h,-⟩ | ⟨-,h⟩)
    · exact absurd h (by simp)
    · exact hj.ne h
  unfold tailAt mix
  rw [ite_eq_right h]

lemma mix_other {u k u' i : ℕ} (ω₁ ω : Tapes) (hk : k < 2*d) (hi : i < 2*d) (hu : u' ≠ u) (c : ℕ) :
    mix d u k ω₁ ω (u'*(2*d)+i,false,c) = ω (u'*(2*d)+i,false,c) := by
  have h : ((u'*(2*d)+i,false,c) : Site) ∉ own d u k := by
    rintro (⟨-,i',hi',h⟩ | ⟨h,-⟩)
    · exact hu (block_index hi (lt_of_le_of_lt hi' hk) h)
    · exact absurd h (by simp)
  unfold mix
  rw [ite_eq_right h]

lemma earlier_child {z z₁ : FiniteBalancedSample} (hz : z.1 = z₁.1) (hw : z.word = z₁.word)
    {u k u' i : ℕ} (hk : k < 2*d) (hi : i < 2*d) (hu : u ≤ z.word.length) (hlt : u' < u)
    {ω ω₁ : Tapes}
    (hH : helperHistory (withTapes d z ω) t u k = helperHistory (withTapes d z₁ ω₁) t u k) :
    earlier (withTapes d z ω) t u' i = earlier (withTapes d z₁ (mix d u k ω₁ ω)) t u' i := by
  have hF : (balancedTrace z.code).fillingAt u' = (balancedTrace z₁.code).fillingAt u' := by
    refine filling_of_others (m := u) ?_ hlt hu
    rw [← othersOf_history z t u k ω, ← othersOf_history z₁ t u k ω₁, hH]
  unfold earlier
  rw [runs_eq hz hw hi (hlt.le.trans hu) hF fun j hj c =>
    (mix_other ω₁ ω hk (lt_of_le_of_lt hj hi) hlt.ne c).symm]

lemma mix_history {z₁ : FiniteBalancedSample} {u k : ℕ} (hk : k < 2*d) (hu : u ≤ z₁.word.length)
    (ω₁ ω : Tapes) : helperHistory (withTapes d z₁ (mix d u k ω₁ ω)) t u k =
      helperHistory (withTapes d z₁ ω₁) t u k :=
  (history_congr z₁ t hk hu fun _ hi c _ => mix_coin ω₁ ω hi c).1

/-- The words of the runs up to an earlier one. -/
lemma earlier_all {z z₁ : FiniteBalancedSample} (hz : z.1 = z₁.1) (hw : z.word = z₁.word)
    {u k u' k' : ℕ} (hk : k < 2*d) (hk' : k' < 2*d) (hu : u ≤ z.word.length)
    (hlt : u'*(2*d)+k' < u*(2*d)+k) {ω ω₁ : Tapes}
    (hH : helperHistory (withTapes d z ω) t u k = helperHistory (withTapes d z₁ ω₁) t u k) :
    ∀ i ≤ k', earlier (withTapes d z ω) t u' i =
      earlier (withTapes d z₁ (mix d u k ω₁ ω)) t u' i := by
  intro i hi
  have huu : u' ≤ u := by
    by_contra hc
    have := Nat.mul_le_mul_right (2*d) (Nat.succ_le_of_lt (not_le.1 hc))
    rw [Nat.succ_mul] at this
    omega
  rcases huu.eq_or_lt with rfl | hlt'
  · have h1 : u' ≤ z₁.word.length := by rw [← hw]; exact hu
    exact (history_words (x := withTapes d z ω) (x' := withTapes d z₁ (mix d u' k ω₁ ω)) hz
      (hH.trans (mix_history hk h1 ω₁ ω).symm)).2 i (by omega)
  · exact earlier_child hz hw hk (lt_of_le_of_lt hi hk') hu hlt' hH

lemma main_withTapes (z : FiniteBalancedSample) (ω : Tapes) : (withTapes d z ω).main = z := rfl

lemma run_tape_with {z : FiniteBalancedSample} {ω : Tapes} {u k : ℕ} {r : HelperRun}
    (h : scheduledRun (withTapes d z ω) t u k = some r) :
    F14.segmentBudget r.filling.1 ≤ tapeLength z := by
  have h1 := run_tape h
  rwa [main_withTapes] at h1

lemma aug_transfer {z z₁ : FiniteBalancedSample} (hz : z.1 = z₁.1) (hw : z.word = z₁.word)
    {u k u' k' : ℕ} (hk : k < 2*d) (hk' : k' < 2*d) (hu : u ≤ z.word.length)
    (hu' : u' ≤ z.word.length) (hlt : u'*(2*d)+k' < u*(2*d)+k) {ω ω₁ : Tapes}
    (hH : helperHistory (withTapes d z ω) t u k = helperHistory (withTapes d z₁ ω₁) t u k) :
    helperAugmentedWord (withTapes d z ω) t u' k' =
      helperAugmentedWord (withTapes d z₁ (mix d u k ω₁ ω)) t u' k' := by
  have hul₁ : u' ≤ z₁.word.length := by rw [← hw]; exact hu'
  have hall := earlier_all hz hw hk hk' hu hlt hH
  have hstart := same_start (x := withTapes d z ω) (x' := withTapes d z₁ (mix d u k ω₁ ω))
    (t := t) (u := u') (k := k') hz hw fun i hi => hall i hi.le
  refine aug_congr hstart (hall k' le_rfl) ?_
  intro r r' hr hr' l hl
  have hr1 : r.filling.1 = r'.filling.1 := by
    rw [hr, hr'] at hstart
    exact congrArg (fun x => x.2.1) (Option.some.inj hstart)
  have hl' : l < F14.segmentBudget r'.filling.1 := by rw [← hr1]; exact hl
  have e1 := tail_get z ω hk' hu' (hl.trans_le (run_tape_with hr))
  have e2 := tail_get z₁ (mix d u k ω₁ ω) hk' hul₁ (hl'.trans_le (run_tape_with hr'))
  exact e1.trans ((mix_tail ω₁ ω hlt l).symm.trans e2.symm)

/-- For equal histories of run `(u,k)`, an event of an earlier run is read from the array in
which the own coordinates of `(u,k)` are replaced by fixed ones. -/
theorem transfer {w : F14.Word} {p u k u' k' : ℕ} {T : Set HelperSample}
    (hT : Shared T t w p u' k') {z z₁ : FiniteBalancedSample} (hz : z.1 = p) (hz₁ : z₁.1 = p)
    (hw : z.word = w) (hw₁ : z₁.word = w) (hk : k < 2*d) (hk' : k' < 2*d) (hu : u ≤ w.length)
    (hu' : u' ≤ w.length) (hlt : u'*(2*d)+k' < u*(2*d)+k) {ω ω₁ : Tapes}
    (hH : helperHistory (withTapes d z ω) t u k = helperHistory (withTapes d z₁ ω₁) t u k) :
    withTapes d z ω ∈ T ↔ withTapes d z₁ (mix d u k ω₁ ω) ∈ T := by
  have hzz : z.1 = z₁.1 := hz.trans hz₁.symm
  have hww : z.word = z₁.word := hw.trans hw₁.symm
  have hul : u ≤ z.word.length := by rw [hw]; exact hu
  have hul' : u' ≤ z.word.length := by rw [hw]; exact hu'
  exact hT (withTapes d z ω) (withTapes d z₁ (mix d u k ω₁ ω)) hz hz₁ hw hw₁
    (fun i hi => earlier_all hzz hww hk hk' hul hlt hH i hi.le)
    (aug_transfer hzz hww hk hk' hul hul' hlt hH)

end CriticalFK.P587
