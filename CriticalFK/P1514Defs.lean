import CriticalFK.P865Central
import CriticalFK.P1313

/-! P1514: the finite data of one realization of a request list. `Lab`: the step numbers of one caller which matter
(ends of its pieces, births of its named children). `Sit`: what is used of a late stage. `Same`: two realizations have
the same order of these steps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

/-- The two roots and all callers with a request at or below them. -/
def Named (q : MosaicRequests) (n : S12.Address) : Prop := n = [] ∨ n = [0] ∨ Occurs q n

/-- The request `i` works on the caller `n`. -/
def Works (q : MosaicRequests) (n : S12.Address) (i : ℕ) (r : MosaicRequest) : Prop :=
  q[i]? = some r ∧ r.address = n ∧ (r.isSweep = true ∨ r.isJump = true ∨ ∃ t, r = .terminal n t)

/-- Kind of a child, read from its number. -/
def OfKind (f : Bool) (s : ℕ) : Prop := ∃ κ ρ, Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, ρ)

inductive Lab where
  | zero
  | first (i : ℕ)
  | last (i : ℕ)
  | birth (s : ℕ)
  | after (s : ℕ)

/-- The step at which the child `s` of the caller `n` is cut off. -/
def birthStep (x : PalmSample) (n : S12.Address) (s : ℕ) : ℕ :=
  match Encodable.decode (α := Bool × ℚ × ℕ) s with
  | some (f, κ, r) => ((mosaicJumpIndices x n (palmBlue x) κ f)[r]?).getD 0
  | none => 0

def lastAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℕ :=
  ((pieceAt x P m q i).map (·.last)).getD 0

def val (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) : Lab → ℕ
  | .zero => 0
  | .first i => firstAt x P m q i
  | .last i => lastAt x P m q i
  | .birth s => birthStep x n s
  | .after s => birthStep x n s + 1

def IsLab (q : MosaicRequests) (n : S12.Address) : Lab → Prop
  | .zero => True
  | .first i | .last i => ∃ r, Works q n i r
  | .birth s | .after s => Occurs q (child n s)

/-- The places at which the requests cut an axis. -/
def Cut (m : MosaicMarks) (q : MosaicRequests) (θ : ℝ) : Prop :=
  θ = 0 ∨ θ = 1 ∨ ∃ r ∈ q, ∃ t ∈ r.times, θ = mosaicTime m t

/-- Different cuts of an axis of length `N` fall on different bases. -/
def Spread (m : MosaicMarks) (q : MosaicRequests) (N : ℕ) : Prop :=
  ∀ θ θ', Cut m q θ → Cut m q θ' → 0 ≤ θ → θ < θ' → ⌊(N : ℝ) * θ⌋₊ < ⌊(N : ℝ) * θ'⌋₊

/-- What is used of a late stage. `flag`: right after every listed step, before the next one, a disk with a triangle
is cut off, and not at the birth of a named child, unless the listed step itself is this birth. -/
structure Sit (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop where
  valid : ∀ i r, q[i]? = some r → (readMosaicPiece x P q m i r).Valid P q m
  flag : ∀ n, Named q n → ∀ u, IsLab q n u → ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (t : ST1.Flag (ST4.size x.1)),
    val x P m q n u ≤ l ∧ (mosaicTrace x n)[l]? = some e ∧ (.inl t) ∈ range e.child.dart ∧
    (∀ w, IsLab q n w → val x P m q n u < val x P m q n w → l < val x P m q n w) ∧
    ∀ s, Occurs q (child n s) → birthStep x n s = l → birthStep x n s = val x P m q n u
  ring : ∀ i r, q[i]? = some r → isRing r = true → ∀ e side runs,
    (mosaicTrace x r.address)[firstAt x P m q i]? = some e → e.step = .face side runs → Spread m q runs.length
  blue : Spread m q (palmBlue x)

/-- The same order of the listed steps. -/
def Same (x : PalmSample) (P : ℝ) (y : PalmSample) (P' : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  ∀ n, Named q n → ∀ u w, IsLab q n u → IsLab q n w →
    (val x P m q n u ≤ val x P m q n w ↔ val y P' m q n u ≤ val y P' m q n w)

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem Same.symm (h : Same x P y P' q m) : Same y P' x P q m := fun n hn u w hu hw => (h n hn u w hu hw).symm

theorem Same.lt (h : Same x P y P' q m) {n} (hn : Named q n) {u w} (hu : IsLab q n u) (hw : IsLab q n w) :
    val x P m q n u < val x P m q n w ↔ val y P' m q n u < val y P' m q n w := by
  have := h n hn w u hw hu
  omega

theorem Same.eq (h : Same x P y P' q m) {n} (hn : Named q n) {u w} (hu : IsLab q n u) (hw : IsLab q n w) :
    val x P m q n u = val x P m q n w ↔ val y P' m q n u = val y P' m q n w := by
  have h1 := h n hn w u hw hu
  have h2 := h n hn u w hu hw
  omega

theorem lastAt_eq {i : ℕ} {r : MosaicRequest} (h : q[i]? = some r) : lastAt x P m q i = (readMosaicPiece x P q m i r).last := by
  simp [lastAt, pieceAt, h]

theorem Sit.caller (S : Sit x P q m) {n} (hn : Named q n) : ∃ c, mosaicCaller x n = some c := by
  obtain ⟨l, e, t, -, he, -⟩ := S.flag n hn .zero trivial
  cases hc : mosaicCaller x n with
  | none => simp [mosaicTrace, hc] at he
  | some c => exact ⟨c, rfl⟩

theorem named_of_occurs {n} (h : Occurs q n) : Named q n := .inr (.inr h)

theorem occurs_of {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : ¬ IsCentral r) : Occurs q r.address :=
  ⟨r, List.mem_of_getElem? hi, hr, .refl⟩

theorem named_up {n a} (h : Under n a) (ha : Occurs q a) : Named q n := .inr (.inr (ha.up h))

theorem child_data {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (f : Bool) (κ : ℚ) (r l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)),
      Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r) ∧
      (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some l ∧ (mosaicTrace x n)[l]? = some e ∧
      d.disk = e.child ∧ (match e.step with | .bridge _ _ => f = false | .face _ _ => f = true) := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : callerTrace x.2.1 c = mosaicTrace x n := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hj' : (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some j := hj
  refine ⟨f, κ, r, j, e, h0, hj', he, P505.detachedCaller_disk _ _ _, ?_⟩
  have h4 := (List.mem_filter.mp (List.mem_of_getElem? hj')).2
  rw [he] at h4
  cases hs : e.step with
  | bridge s j => simp [hs] at h4; exact h4.1
  | face s runs => simp [hs] at h4; exact h4.1

/-- The event at a birth. -/
theorem birth_data {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (c : _), mosaicCaller x n = some c ∧
      (mosaicTrace x n)[birthStep x n s]? = some e ∧ d.disk = e.child ∧
      nameDarts x (child n s) = range e.child.dart ∧ range e.child.dart ⊆ At x n (birthStep x n s) ∧
      ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
  obtain ⟨f, κ, r, l, e, h0, h1, h2, h3, h4⟩ := child_data h
  obtain ⟨c, hc, -⟩ := under_some (.single ⟨s, rfl⟩) h
  have hb : birthStep x n s = l := by simp [birthStep, h0, h1]
  rw [hb]
  refine ⟨e, c, hc, h2, h3, by rw [nameDarts_eq h, h3], child_at hc h2, ?_⟩
  constructor
  · rintro ⟨a, b, hs⟩
    rw [hs] at h4
    exact ⟨κ, r, by rw [h0, h4]⟩
  · rintro ⟨κ', r', h5⟩
    rw [h0] at h5
    cases hs : e.step with
    | face a b => exact ⟨a, b, rfl⟩
    | bridge a b => rw [hs] at h4; subst h4; simp at h5

/-- A strict descendant lies below a child. -/
theorem under_strict {n a : S12.Address} (h : Under n a) : n = a ∨ ∃ s, Under (child n s) a := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
  · exact .inl h
  · exact .inr ⟨s, hw⟩

/-- Everything below the child `s` is cut off at the step of its birth. -/
theorem below_birth {n a : S12.Address} {s : ℕ} (h : Under (child n s) a) {d} (hd : mosaicCaller x a = some d) :
    ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (c : _), mosaicCaller x n = some c ∧
      (mosaicTrace x n)[birthStep x n s]? = some e ∧ nameDarts x a ⊆ range e.child.dart ∧
      range e.child.dart ⊆ At x n (birthStep x n s) := by
  obtain ⟨d', hd', hsub⟩ := under_some h hd
  obtain ⟨e, c, hc, he, -, h1, h2, -⟩ := birth_data hd'
  exact ⟨e, c, hc, he, h1 ▸ hsub, h2⟩

/-- Different children are born at different steps. -/
def Births (x : PalmSample) (q : MosaicRequests) : Prop :=
  ∀ b s s', Occurs q (child b s) → Occurs q (child b s') → birthStep x b s = birthStep x b s' → s = s'

theorem births_of (S : Sit x P q m) (U : Unique x q) : Births x q := by
  intro b s s' h h' hb
  obtain ⟨d, hd⟩ := S.caller (named_of_occurs h)
  obtain ⟨d', hd'⟩ := S.caller (named_of_occurs h')
  obtain ⟨e, -, -, he, h1, -⟩ := birth_data hd
  obtain ⟨e', -, -, he', h1', -⟩ := birth_data hd'
  rw [hb, he'] at he
  cases he
  exact child_inj (U _ _ h h' _ _ hd hd' (by rw [h1, h1']))

theorem Births.same (E : Same x P y P' q m) (B : Births x q) : Births y q := by
  intro b s s' h h' hb
  exact B b s s' h h' ((E.eq (named_up (.single ⟨s, rfl⟩) h) (u := .birth s) (w := .birth s') h h').2 hb)

theorem roots_disjoint (S : Sit x P q m) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨c, hc⟩ := S.caller (n := []) (.inl rfl)
  obtain ⟨pair, hp⟩ := cut_of hc
  rw [(root_darts hp).1, (root_darts hp).2]
  exact (P874.central_split x hp).1

/-- Two names: equal, one strictly below the other, or without a common dart. -/
theorem nest (S : Sit x P q m) (B : Births x q) {n n' : S12.Address} (h : Named q n) (h' : Named q n') :
    n = n' ∨ (∃ s, Under (child n s) n') ∨ (∃ s, Under (child n' s) n) ∨ Disjoint (nameDarts x n) (nameDarts x n') := by
  obtain ⟨c, hc⟩ := S.caller h
  obtain ⟨c', hc'⟩ := S.caller h'
  have occ : ∀ {b s k}, Named q k → Under (child b s) k → Occurs q (child b s) := by
    rintro b s k (rfl | rfl | hk) hu
    · have := hu.length.1; rw [child_length] at this; simp at this
    · have h1 := hu.length
      rw [child_length] at h1
      have hb : b = [] := List.length_eq_zero_iff.mp (by
        have h2 : b.length + 1 ≤ 1 := h1.1
        omega)
      subst hb
      have := h1.2
      simp [child] at this
    · exact hk.up hu
  have key : ∀ ρ, Under ρ n → Under ρ n' → n = n' ∨ (∃ s, Under (child n s) n') ∨ (∃ s, Under (child n' s) n) ∨
      Disjoint (nameDarts x n) (nameDarts x n') := by
    intro ρ h1 h2
    rcases under_cases h1 h2 with h3 | h3 | ⟨b, s, s', hs, h3, h4⟩
    · rcases under_strict h3 with h5 | h5
      · exact .inl h5
      · exact .inr (.inl h5)
    · rcases under_strict h3 with h5 | h5
      · exact .inl h5.symm
      · exact .inr (.inr (.inl h5))
    · obtain ⟨e, d, hd, -, k1, k2⟩ := below_birth h3 hc
      obtain ⟨e', -, -, -, k1', k2'⟩ := below_birth h4 hc'
      have hne : birthStep x b s ≠ birthStep x b s' := fun he => hs (B b s s' (occ h h3) (occ h' h4) he)
      exact .inr (.inr (.inr ((at_disj hd hne).mono (k1.trans k2) (k1'.trans k2'))))
  have hr := roots_disjoint S
  rcases under_root n with h1 | h1 <;> rcases under_root n' with h2 | h2
  · exact key _ h1 h2
  · exact .inr (.inr (.inr (hr.mono (under_some h1 hc).choose_spec.2 (under_some h2 hc').choose_spec.2)))
  · exact .inr (.inr (.inr (hr.symm.mono (under_some h1 hc).choose_spec.2 (under_some h2 hc').choose_spec.2)))
  · exact key _ h1 h2

end CriticalFK.P1514
