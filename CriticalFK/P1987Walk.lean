import CriticalFK.P1987Duo

/-! P1987: THE WALK OF ONE CALLER. A caller of the chart x_i and its twin run through the same pieces (a sweep, a designated bridge, a
designated ring) with numbers in one group T. If the frames behave alike at the start and all steps in x_i are legal, then for large i all steps of the
twin are legal, and the frames behave alike after each piece. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)

variable {T : Set Pair}

/-- The sides of the frames behave alike. -/
def Frames (T : Set Pair) (F F' : ℕ → SlotFrame) : Prop := ∀ s, Alike T (fun i => (F i).sideList s) fun i => (F' i).sideList s

/-- Least partial sum of the side s along the word l. -/
def dip (s : F14.Side) (l : List F14.Step) : ℤ := (Finset.range (l.length + 1)).inf' ⟨0, by simp⟩ fun t => part s (l.take t)

theorem dip_le (s : F14.Side) (l : List F14.Step) {t : ℕ} (h : t ≤ l.length) : dip s l ≤ part s (l.take t) :=
  Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le h))
theorem dip_ex (s : F14.Side) (l : List F14.Step) : ∃ t ≤ l.length, dip s l = part s (l.take t) := by
  obtain ⟨t, ht, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (l.length + 1)) ⟨0, by simp⟩ fun t => part s (l.take t)
  exact ⟨t, by have := Finset.mem_range.1 ht; omega, h⟩

/-- Proper steps: a ring has at least one outer edge. -/
def Real (l : List F14.Step) : Prop := ∀ e ∈ l, ∀ s runs, e = .face s runs → 0 < runs.length

/-- Two words with numbers in T: the changes of both sides and their least partial sums. -/
structure Words (T : Set Pair) (l l' : ℕ → List F14.Step) : Prop where
  real : ∀ᶠ i in atTop, Real (l' i)
  ends : ∀ s, (fun i => part s (l i), fun i => part s (l' i)) ∈ T
  dips : ∀ s, (fun i => dip s (l i), fun i => dip s (l' i)) ∈ T

/-- **One piece.** -/
theorem walk_piece (D : Duo T) {F F' : ℕ → SlotFrame} (hF : Frames T F F') {l l' : ℕ → List F14.Step} (hl : Words T l l')
    (h : ∀ᶠ i in atTop, ∀ t e, (l i)[t]? = some e → (lengthStep (runF (F i) ((l i).take t)).lengths e).isSome) :
    (∀ᶠ i in atTop, ∀ t e, (l' i)[t]? = some e → (lengthStep (runF (F' i) ((l' i).take t)).lengths e).isSome) ∧
      Frames T (fun i => runF (F i) (l i)) fun i => runF (F' i) (l' i) := by
  have hlow := fun s => D.add ((hF s).length D) (hl.dips s)
  have hx : ∀ᶠ i in atTop, Real (l i) ∧ ∀ s, ∀ t ≤ (l i).length, 0 ≤ (((F i).sideList s).length : ℤ) + part s ((l i).take t) :=
    h.mono fun i hi => run_legal _ _ hi
  have h0 : ∀ s, ∀ᶠ i in atTop, 0 ≤ (((F i).sideList s).length : ℤ) + dip s (l i) ∧ 0 ≤ (((F' i).sideList s).length : ℤ) + dip s (l' i) := fun s => by
    refine (D.sign (hlow s)).resolve_right fun hn => ?_
    obtain ⟨i, hi, hi'⟩ := (hn.and hx).exists
    obtain ⟨t, ht, e⟩ := dip_ex s (l i)
    have := hi'.2 s t ht
    omega
  have hy : ∀ᶠ i in atTop, Real (l' i) ∧ ∀ s, ∀ t ≤ (l' i).length, 0 ≤ (((F' i).sideList s).length : ℤ) + part s ((l' i).take t) := by
    filter_upwards [hl.real, h0 .left, h0 .right] with i h1 h2 h3
    refine ⟨h1, fun s t ht => ?_⟩
    have := dip_le s (l' i) ht
    cases s <;> omega
  refine ⟨hy.mono fun i hi => (run_word _ _ hi.1 hi.2).1, fun s => ?_⟩
  have key : ∀ (w : SlotFrame) (l : List F14.Step), Real l → (∀ s, ∀ t ≤ l.length, 0 ≤ ((w.sideList s).length : ℤ) + part s (l.take t)) →
      (w.sideList s).take (((w.sideList s).length : ℤ) + dip s l).toNat ++ zeroL (part s l - dip s l) = (runF w l).sideList s := by
    intro w l h1 h2
    obtain ⟨t, ht, e⟩ := dip_ex s l
    have h3 := h2 s t ht
    rw [((run_word w l h1 h2).2 s (((w.sideList s).length : ℤ) + dip s l).toNat ⟨fun u hu => ?_, t, ht, by omega⟩).2.2, zeroL]
    · congr 2; omega
    · have := dip_le s l hu; omega
  exact (((hF s).take D (hlow s)).append (.zeros (D.sub _ (hl.ends s) _ (hl.dips s)))).congr (hx.mono fun i hi => key _ _ hi.1 hi.2)
    (hy.mono fun i hi => key _ _ hi.1 hi.2)

/-- **The walk of one caller**: finitely many pieces, one after the other. -/
theorem walk (D : Duo T) (L : List ((ℕ → List F14.Step) × (ℕ → List F14.Step))) (hL : ∀ p ∈ L, Words T p.1 p.2) :
    ∀ {F F' : ℕ → SlotFrame}, Frames T F F' →
    (∀ᶠ i in atTop, ∀ t e, (L.flatMap fun p => p.1 i)[t]? = some e → (lengthStep (runF (F i) ((L.flatMap fun p => p.1 i).take t)).lengths e).isSome) →
    (∀ᶠ i in atTop, ∀ t e, (L.flatMap fun p => p.2 i)[t]? = some e → (lengthStep (runF (F' i) ((L.flatMap fun p => p.2 i).take t)).lengths e).isSome) ∧
      ∀ n ≤ L.length, Frames T (fun i => runF (F i) ((L.take n).flatMap fun p => p.1 i)) fun i => runF (F' i) ((L.take n).flatMap fun p => p.2 i) := by
  have cut : ∀ (w : SlotFrame) (a b : List F14.Step), (∀ t e, (a ++ b)[t]? = some e → (lengthStep (runF w ((a ++ b).take t)).lengths e).isSome) ↔
      (∀ t e, a[t]? = some e → (lengthStep (runF w (a.take t)).lengths e).isSome) ∧
        ∀ t e, b[t]? = some e → (lengthStep (runF (runF w a) (b.take t)).lengths e).isSome := by
    intro w a b
    refine ⟨fun h => ⟨fun t e he => ?_, fun t e he => ?_⟩, fun h t e he => ?_⟩
    · have ht := (List.getElem?_eq_some_iff.1 he).1
      have := h t e (by rw [List.getElem?_append_left ht]; exact he)
      rwa [List.take_append_of_le_length ht.le] at this
    · have := h (a.length + t) e (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact he)
      rwa [List.take_length_add_append, runF_append] at this
    · rcases Nat.lt_or_ge t a.length with ht | ht
      · rw [List.getElem?_append_left ht] at he
        rw [List.take_append_of_le_length ht.le]; exact h.1 t e he
      · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at he
        rw [List.take_length_add_append, runF_append]; exact h.2 u e he
  induction L with
  | nil =>
    intro F F' hF _
    exact ⟨.of_forall fun i t e he => by simp at he, fun n _ => by simpa [runF] using hF⟩
  | cons p L ih =>
    intro F F' hF h
    have h' := h.mono fun i hi => (cut _ _ _).1 (by simpa only [List.flatMap_cons] using hi)
    obtain ⟨h1, h2⟩ := walk_piece D hF (hL p (by simp)) (h'.mono fun i hi => hi.1)
    obtain ⟨h3, h4⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h2 (h'.mono fun i hi => hi.2)
    refine ⟨(h1.and h3).mono fun i hi => ?_, fun n hn => ?_⟩
    · simpa only [List.flatMap_cons] using (cut _ _ _).2 hi
    · cases n with
      | zero => simpa [runF] using hF
      | succ n => simpa only [List.take_succ_cons, List.flatMap_cons, runF_append] using h4 n (by simpa using hn)

end CriticalFK.P1987
