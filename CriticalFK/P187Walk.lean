import CriticalFK.S09DefsOccurrences
import CriticalFK.S09DefsTracking
import CriticalFK.S09StatementsOccurrences
import CriticalFK.P165Walk

/-! Discrete part of Lemma 5.14: one vertex is followed by the rule "constant height
until a switch". Side lengths are read as integers from the word. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P187
open S08 F14 S09 P165

/-- Signed side length after `m` steps; the actual length as long as the word survives. -/
def ht (b : SideLengths) (w : PeelingSequence) (a : Side) (m : ℕ) : ℤ := b.get a + disp w a m

def Alive (b : SideLengths) (w : PeelingSequence) (m : ℕ) : Prop := (beforeLengths b w m).isSome

/-- Properties of almost every word: absorption, and only admissible steps. -/
def Legal (b : SideLengths) (w : PeelingSequence) : Prop :=
  (∀ i j : ℕ, i ≤ j → w i = none → w j = none) ∧
  ∀ i c a, beforeLengths b w i = some c → w i = some a → (lengthStep c a).isSome

variable {b : SideLengths} {w : PeelingSequence}

lemma ht_eq {m : ℕ} {c : SideLengths} (h : beforeLengths b w m = some c) (a : Side) :
    (c.get a : ℤ) = ht b w a m := before_get b w a m c h

lemma ht_nonneg {m : ℕ} (h : Alive b w m) (a : Side) : 0 ≤ ht b w a m := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [← ht_eq hc]; positivity

lemma alive_succ {m : ℕ} (h : Alive b w (m + 1)) : ∃ c c' a, beforeLengths b w m = some c ∧
    w m = some a ∧ beforeLengths b w (m + 1) = some c' ∧ lengthStep c a = some c' := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 h
  have h1 := hc'
  rw [before_succ, Option.bind_eq_some_iff] at h1
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨a, ha, h1⟩ := Option.bind_eq_some_iff.1 h1
  exact ⟨c, c', a, hc, ha, hc', h1⟩

lemma alive_mono {i j : ℕ} (hij : i ≤ j) (h : Alive b w j) : Alive b w i := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    obtain ⟨c, _, _, hc, _⟩ := alive_succ h
    exact ih (by simp [Alive, hc])

lemma valid_iff {r : OccurrenceReadout} {i : ℕ} {o : F14.Occurrence} :
    ValidOccurrence b r i o ↔ Alive b r.word i ∧ (o.height : ℤ) ≤ ht b r.word o.side i := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨by simp [Alive, hc], ?_⟩
    rw [← ht_eq hc]
    obtain ⟨s, k⟩ := o
    cases s <;> simpa [F14.Occurrence.Valid, SideLengths.get] using h
  · rintro ⟨h, h'⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
    refine ⟨c, hc, ?_⟩
    rw [← ht_eq hc] at h'
    obtain ⟨s, k⟩ := o
    cases s <;> simpa [F14.Occurrence.Valid, SideLengths.get] using h'

lemma valid_get {c : SideLengths} {o : F14.Occurrence} :
    o.Valid c.left c.right ↔ o.height ≤ c.get o.side := by
  obtain ⟨s, k⟩ := o
  cases s <;> simp [F14.Occurrence.Valid, SideLengths.get]

/-- One step of the rule. -/
lemma next_some {c c' : SideLengths} {a : F14.Step} {o q : F14.Occurrence}
    (hs : lengthStep c a = some c') (ho : o.height ≤ c.get o.side)
    (hq : nextOccurrence c a o = some q) :
    (q = o ∧ o.height ≤ c'.get o.side) ∨
      (q = ⟨o.side.other, c'.get o.side.other⟩ ∧ o.height = c'.get o.side + 1) := by
  obtain ⟨s, k⟩ := o
  obtain ⟨L, R⟩ := c
  cases a with
  | bridge t j =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    obtain rfl := Option.some.inj hs
    cases t <;> cases s <;>
      simp only [nextOccurrence, bridgeOccurrence, bridgeTrack, SideLengths.get, SideLengths.set,
        F14.Side.other, Option.map_some, Option.some.injEq] at * <;>
      (try split_ifs at hq) <;> simp_all <;> (try subst hq) <;> simp_all <;> omega
  | face t runs =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    obtain rfl := Option.some.inj hs
    simp only [nextOccurrence] at hq
    split_ifs at hq with h1
    · obtain ⟨h1, rfl, h3⟩ := h1
      obtain rfl := Option.some.inj hq
      right
      cases s <;> simp_all [SideLengths.get, SideLengths.set, F14.Side.other]
    · obtain rfl := Option.some.inj hq
      left
      refine ⟨rfl, ?_⟩
      cases t <;> cases s <;> simp_all [SideLengths.get, SideLengths.set] <;> omega

lemma next_keep {c c' : SideLengths} {a : F14.Step} {o : F14.Occurrence}
    (hs : lengthStep c a = some c') (ho' : o.height ≤ c'.get o.side) :
    nextOccurrence c a o = some o := by
  obtain ⟨s, k⟩ := o
  obtain ⟨L, R⟩ := c
  cases a with
  | bridge t j =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    obtain rfl := Option.some.inj hs
    cases t <;> cases s <;>
      simp_all [nextOccurrence, bridgeOccurrence, bridgeTrack, SideLengths.get, SideLengths.set,
        F14.Side.other]
  | face t runs =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    obtain rfl := Option.some.inj hs
    simp only [nextOccurrence]
    rw [ite_eq_right]
    rintro ⟨h1, rfl, h3⟩
    cases s <;> simp_all [SideLengths.get, SideLengths.set] <;> omega

lemma next_none {c c' : SideLengths} {a : F14.Step} {o : F14.Occurrence}
    (hs : lengthStep c a = some c') (hq : nextOccurrence c a o = none) :
    ∃ j, a = .bridge o.side j ∧ j + 2 ≤ c.get o.side ∧ c.get o.side - j ≤ o.height := by
  obtain ⟨s, k⟩ := o
  obtain ⟨L, R⟩ := c
  cases a with
  | bridge t j =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    cases t <;> cases s <;>
      simp only [nextOccurrence, bridgeOccurrence, bridgeTrack, SideLengths.get, F14.Side.other,
        Option.map_some, Option.map_eq_none_iff, reduceCtorEq] at * <;>
      (split_ifs at hq; exact ⟨j, rfl, hj, by omega⟩)
  | face t runs =>
    simp only [nextOccurrence] at hq
    split_ifs at hq

/-- A loss of at least two slots is a bridge on that side. -/
lemma drop_bridge {c c' : SideLengths} {a : F14.Step} {s : Side}
    (hs : lengthStep c a = some c') (h : c'.get s + 2 ≤ c.get s) :
    ∃ j, a = .bridge s j ∧ c.get s = c'.get s + j + 2 := by
  have h1 := step_get hs s
  cases a with
  | bridge t j =>
    by_cases hts : t = s
    · subst hts
      simp only [F14.Step.side, F14.Step.increment, ite_true] at h1
      exact ⟨j, rfl, by omega⟩
    · simp [F14.Step.side, hts] at h1; omega
  | face t runs =>
    by_cases hts : t = s
    · simp only [F14.Step.side, F14.Step.increment, hts, ite_true] at h1
      simp only [lengthStep] at hs
      split_ifs at hs with hj
      omega
    · simp [F14.Step.side, hts] at h1; omega

/-- Chains of completed switches, in terms of side lengths. -/
def Chain (g : Side → ℕ → ℤ) (s₀ s₁ : ℕ) (e : Side) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → Side) (t : Fin (k + 1) → ℕ),
    t 0 = s₀ ∧ t (Fin.last k) = s₁ ∧ a (Fin.last k) = e ∧ StrictMono t ∧
    ∀ i : Fin k, a i.succ = (a i.castSucc).other ∧
      g (a i.castSucc) (t i.succ) = g (a i.castSucc) (t i.castSucc) - 1 ∧
      ∀ m, t i.castSucc ≤ m → m < t i.succ → g (a i.castSucc) (t i.castSucc) ≤ g (a i.castSucc) m

lemma Chain.refl (g : Side → ℕ → ℤ) (s : ℕ) (e : Side) : Chain g s s e :=
  ⟨0, fun _ => e, fun _ => s, rfl, rfl, rfl, fun i j h => absurd h (by omega), fun i => i.elim0⟩

lemma Chain.snoc {g : Side → ℕ → ℤ} {s₀ s₁ s₂ : ℕ} {e : Side} (h : Chain g s₀ s₁ e)
    (h12 : s₁ < s₂) (h1 : g e s₂ = g e s₁ - 1) (h2 : ∀ m, s₁ ≤ m → m < s₂ → g e s₁ ≤ g e m) :
    Chain g s₀ s₂ e.other := by
  obtain ⟨k, a, t, h0, hl, he, ht, hi⟩ := h
  refine ⟨k + 1, Fin.snoc (α := fun _ => Side) a e.other, Fin.snoc (α := fun _ => ℕ) t s₂,
    ?_, by simp, by simp, ?_, ?_⟩
  · rw [← h0, ← Fin.castSucc_zero, Fin.snoc_castSucc]
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    rw [Fin.snoc_castSucc]
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_last, hl]; exact h12
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      exact ht (Fin.castSucc_lt_succ)
  · intro i
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last, hl, he]
      exact ⟨rfl, h1, h2⟩
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hi i

/-- `o'` at state `j` is the followed copy of `o` at state `i`. -/
def Track (b : SideLengths) (r : OccurrenceReadout) (i : ℕ) (o : F14.Occurrence)
    (j : ℕ) (o' : F14.Occurrence) : Prop :=
  ValidOccurrence b r j o' ∧ r.vertex j o' = r.vertex i o ∧
  ((o' = o ∧ ∀ m, i ≤ m → m ≤ j → (o.height : ℤ) ≤ ht b r.word o.side m) ∨
    ∃ s₀ s₁, i < s₀ ∧ s₀ ≤ s₁ ∧ s₁ ≤ j ∧
      (∀ m, i ≤ m → m < s₀ → (o.height : ℤ) ≤ ht b r.word o.side m) ∧
      (o.height : ℤ) = ht b r.word o.side s₀ + 1 ∧
      Chain (ht b r.word) s₀ s₁ o'.side ∧
      (o'.height : ℤ) = ht b r.word o'.side s₁ ∧
      ∀ m, s₁ ≤ m → m ≤ j → (o'.height : ℤ) ≤ ht b r.word o'.side m)

variable {r : OccurrenceReadout}

lemma track_step {i j : ℕ} {o o' q : F14.Occurrence} (hij : i ≤ j) (hr : IncidenceReadout b r)
    (h : Track b r i o j o') {c c' : SideLengths} {a : F14.Step}
    (hc : beforeLengths b r.word j = some c) (ha : r.word j = some a)
    (hc' : beforeLengths b r.word (j + 1) = some c') (hs : lengthStep c a = some c')
    (hq : nextOccurrence c a o' = some q) : Track b r i o (j + 1) q := by
  obtain ⟨hv, hx, h⟩ := h
  have hv' : o'.height ≤ c.get o'.side := by
    have := (valid_iff.1 hv).2; rw [← ht_eq hc] at this; exact_mod_cast this
  have hx' : r.vertex (j + 1) q = r.vertex i o := by
    rw [← hx]; exact (hr.2.1 j c a o' hc ha (valid_get.2 hv')).1 q hq
  have hal : Alive b r.word (j + 1) := by simp [Alive, hc']
  rcases next_some hs hv' hq with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · have hk' : (q.height : ℤ) ≤ ht b r.word q.side (j + 1) := by
      rw [← ht_eq hc']; exact_mod_cast hk
    refine ⟨valid_iff.2 ⟨hal, hk'⟩, hx', ?_⟩
    rcases h with ⟨rfl, h⟩ | ⟨s₀, s₁, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · refine Or.inl ⟨rfl, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge j m with h3 | h3
      · obtain rfl : m = j + 1 := by omega
        exact hk'
      · exact h m h1 h3
    · refine Or.inr ⟨s₀, s₁, h1, h2, by omega, h4, h5, h6, h7, fun m hm1 hm2 => ?_⟩
      rcases Nat.lt_or_ge j m with h3 | h3
      · obtain rfl : m = j + 1 := by omega
        exact hk'
      · exact h8 m hm1 h3
  · have hk' : (o'.height : ℤ) = ht b r.word o'.side (j + 1) + 1 := by
      rw [← ht_eq hc']; exact_mod_cast hk
    have htop : ((c'.get o'.side.other : ℕ) : ℤ) = ht b r.word o'.side.other (j + 1) :=
      ht_eq hc' _
    refine ⟨valid_iff.2 ⟨hal, htop.le⟩, hx', Or.inr ?_⟩
    have hend : ∀ m, j + 1 ≤ m → m ≤ j + 1 →
        ((c'.get o'.side.other : ℕ) : ℤ) ≤ ht b r.word o'.side.other m := by
      intro m h1 h2
      obtain rfl : m = j + 1 := by omega
      exact htop.le
    rcases h with ⟨rfl, h⟩ | ⟨s₀, s₁, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact ⟨j + 1, j + 1, by omega, le_rfl, le_rfl, fun m h1 h2 => h m h1 (by omega), hk',
        Chain.refl _ _ _, htop, hend⟩
    · refine ⟨s₀, j + 1, h1, by omega, le_rfl, h4, h5, h6.snoc (by omega) ?_ ?_, htop, hend⟩
      · rw [← h7]; omega
      · intro m hm1 hm2; rw [← h7]; exact h8 m hm1 (by omega)

/-- A vertex which is seen again later is followed up to there. -/
theorem exists_track (hr : IncidenceReadout b r) {i j : ℕ} {o q : F14.Occurrence} (hij : i ≤ j)
    (ho : ValidOccurrence b r i o) (hq : ValidOccurrence b r j q)
    (hx : r.vertex j q = r.vertex i o) : ∃ o', Track b r i o j o' := by
  have key : ∀ m, i ≤ m → (∃ o', Track b r i o m o') ∨
      ∀ l, m ≤ l → ∀ q, ValidOccurrence b r l q → r.vertex l q ≠ r.vertex i o := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine Or.inl ⟨o, ho, rfl, Or.inl ⟨rfl, fun m h1 h2 => ?_⟩⟩
      obtain rfl : m = i := le_antisymm h2 h1
      exact (valid_iff.1 ho).2
    | succ m hm ih =>
      rcases ih with ⟨o', h⟩ | h
      · by_cases hal : Alive b r.word (m + 1)
        · obtain ⟨c, c', a, hc, ha, hc', hs⟩ := alive_succ hal
          cases hn : nextOccurrence c a o' with
          | some q => exact Or.inl ⟨q, track_step hm hr h hc ha hc' hs hn⟩
          | none =>
            refine Or.inr fun l hl q hq => ?_
            have hv' : o'.Valid c.left c.right := by
              have := (valid_iff.1 h.1).2
              rw [← ht_eq hc] at this
              exact valid_get.2 (by exact_mod_cast this)
            rw [← h.2.1]
            exact (hr.2.1 m c a o' hc ha hv').2 hn l (by omega) q hq
        · exact Or.inr fun l hl q hq => absurd (alive_mono hl (valid_iff.1 hq).1) hal
      · exact Or.inr fun l hl => h l (by omega)
  rcases key j hij with h | h
  · exact h
  · exact absurd hx (h j le_rfl q hq)

/-- Constant height as long as the side is long enough. -/
theorem keep (hr : IncidenceReadout b r) {i j : ℕ} {o : F14.Occurrence} (hij : i ≤ j)
    (hal : Alive b r.word j) (h : ∀ m, i ≤ m → m ≤ j → (o.height : ℤ) ≤ ht b r.word o.side m) :
    ValidOccurrence b r j o ∧ r.vertex j o = r.vertex i o := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨valid_iff.2 ⟨hal, h i le_rfl le_rfl⟩, rfl⟩
  | succ j hij ih =>
    obtain ⟨c, c', a, hc, ha, hc', hs⟩ := alive_succ hal
    have h1 := ih (alive_mono (Nat.le_succ j) hal) fun m h1 h2 => h m h1 (by omega)
    have h2 := h (j + 1) (by omega) le_rfl
    refine ⟨valid_iff.2 ⟨hal, h2⟩, ?_⟩
    rw [← ht_eq hc'] at h2
    have hv := (valid_iff.1 h1.1).2
    rw [← ht_eq hc] at hv
    rw [← h1.2]
    exact (hr.2.1 j c a o hc ha (valid_get.2 (by exact_mod_cast hv))).1 o
      (next_keep hs (by exact_mod_cast h2))

end CriticalFK.P187
