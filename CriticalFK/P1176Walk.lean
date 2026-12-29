import CriticalFK.P660Darts
import CriticalFK.P490Flag
import CriticalFK.P661Root

/-! P1176: the flags of a ring in the order of its word. They are determined by the start, and all flags of a run of red letters have
the same blue corner. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1176
open ST1 S03

variable {n : ℕ+} (M : Decorated n)

/-- The two flags `f i true`, `f i false` at the letter `i` of the cyclic word `w`. -/
structure Reads {N : ℕ} (w : Fin N → Bool) (f : Fin N → Bool → ST1.Flag n) : Prop where
  link : ∀ i, f (cyclicNext i) false = across M.1.val 1 (f i true)
  other : ∀ i b, f i (!b) = seam M (f i b)
  color : ∀ i b, (f i b).1.1 ∈ M.2 ↔ w i = true

theorem fin_ind {N : ℕ} {Q : Fin N → Prop} (h0 : ∀ h : 0 < N, Q ⟨0, h⟩) (h1 : ∀ i, Q i → Q (cyclicNext i)) (i : Fin N) : Q i := by
  obtain ⟨j, hj⟩ := i
  induction j with
  | zero => exact h0 hj
  | succ j ih =>
    have h2 := h1 _ (ih (by omega))
    have h3 : cyclicNext (⟨j, by omega⟩ : Fin N) = ⟨j + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    rwa [h3] at h2

theorem reads_unique {N : ℕ} {w w' : Fin N → Bool} {f f' : Fin N → Bool → ST1.Flag n} (h : Reads M w f) (h' : Reads M w' f')
    (h0 : ∀ hN : 0 < N, f ⟨0, hN⟩ true = f' ⟨0, hN⟩ true) : w = w' ∧ f = f' := by
  have h1 : ∀ i, f i true = f' i true := by
    refine fin_ind h0 fun i hi => ?_
    have h2 : f (cyclicNext i) false = f' (cyclicNext i) false := by rw [h.link, h'.link, hi]
    have h3 := h.other (cyclicNext i) false
    have h4 := h'.other (cyclicNext i) false
    rw [h2] at h3
    exact h3.trans h4.symm
  refine ⟨funext fun i => ?_, funext fun i => funext fun b => ?_⟩
  · have h2 := h.color i true
    have h3 := h'.color i true
    rw [h1 i] at h2
    exact Bool.eq_iff_iff.2 (h2.symm.trans h3)
  · cases b
    · have h3 := h.other i true
      have h4 := h'.other i true
      rw [h1 i] at h3
      exact h3.trans h4.symm
    · exact h1 i

/-- An identification of the darts with a ring reads the ring. -/
theorem reads_of {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} (e : TutteSide M ≃ RingDart D E) {t : ST1.Flag n}
    (ht : t.2 = false) (hf : ∀ a, e (tutteFlip M a) = ringFlip D E (e a)) (hn : ∀ a, e (tutteNext M a) = ringNext w D E (e a))
    (hc : ∀ a, (∃ s, a = Sum.inl s) ↔ ringCrossed D E (e a)) (h0 : ∃ i : Fin (k + l), i.val = 0 ∧ e (.inl t) = .inr (i, true)) :
    ∃ f : Fin (k + l) → Bool → ST1.Flag n, (∀ i b, e (.inl (f i b)) = .inr (i, b)) ∧ Reads M w.val f ∧ ∀ i, i.val = 0 → f i true = t := by
  have hex : ∀ (i : Fin (k + l)) (b : Bool), ∃ u, e (.inl u) = .inr (i, b) := fun i b => by
    obtain ⟨u, hu⟩ := (hc (e.symm (.inr (i, b)))).2 (by rw [e.apply_symm_apply]; trivial)
    exact ⟨u, by rw [← hu, e.apply_symm_apply]⟩
  choose f hF using hex
  have eq : ∀ {u i b}, e (.inl u) = .inr (i, b) → f i b = u := fun {u i b} h => Sum.inl.inj (e.injective ((hF i b).trans h.symm))
  have link : ∀ i, f (cyclicNext i) false = across M.1.val 1 (f i true) := fun i => eq (by
    have h := hf (.inl (f i true)); rw [hF] at h; exact h)
  have first : ∀ i, P70.firstFlag M (f i (w.val i)) ∧ f i (!(w.val i)) = seam M (f i (w.val i)) := by
    intro i
    have h := hn (.inl (f i (w.val i)))
    rw [hF] at h
    have h1 : ringNext w D E (.inr (i, w.val i)) = .inr (i, !(w.val i)) := ite_eq_left rfl
    rw [h1] at h
    by_cases h2 : P70.firstFlag M (f i (w.val i))
    · rw [P70.tutteNext_first M _ h2] at h; exact ⟨h2, eq h⟩
    · rw [P70.tutteNext_second M _ h2] at h
      obtain ⟨s, hs⟩ := (hc _).2 (show ringCrossed D E (e (.inr (triangleOf M (f i (w.val i))))) by rw [h]; trivial)
      cases hs
  have other : ∀ i b, f i (!b) = seam M (f i b) := by
    intro i b
    by_cases hb : b = w.val i
    · rw [hb]; exact (first i).2
    · have h1 : w.val i = !b := by cases b <;> cases h : w.val i <;> simp_all
      have h2 := (first i).2
      rw [h1, Bool.not_not] at h2
      rw [h2, P70.seam_involutive M]
  have start : ∀ i, i.val = 0 → f i true = t := fun i hi => by
    obtain ⟨j, hj, h⟩ := h0
    rw [show i = j from Fin.ext (hi.trans hj.symm)]; exact eq h
  have bit : ∀ i, (f i true).2 = false := by
    refine fin_ind (fun h => by rw [start _ rfl]; exact ht) fun i hi => ?_
    have h1 := other (cyclicNext i) false
    rw [Bool.not_false] at h1
    rw [h1, P70.seam_bit, link, P70.across_bit, hi]; rfl
  refine ⟨f, hF, ⟨link, other, fun i b => ?_⟩, start⟩
  have h1 : (f i b).1.1 = (f i true).1.1 := by
    cases b
    · have h := other i true
      rw [Bool.not_true] at h
      rw [h, P70.seam_edge]
    · rfl
  have h2 := (P490.first_iff M _).1 (first i).1
  rw [h1]
  cases hw : w.val i
  · rw [hw] at h2
    have h := other i true
    rw [Bool.not_true] at h
    rw [h, P70.seam_bit, bit, P70.seam_edge] at h2
    simpa using h2
  · rw [hw, bit] at h2; simpa using h2

/-- The number of blue letters before the place `m`. -/
def cnt {N : ℕ} (w : Fin N → Bool) (m : ℕ) : ℕ := (Finset.univ.filter fun j : Fin N => j.val < m ∧ w j = true).card

theorem cnt_zero {N : ℕ} (w : Fin N → Bool) : cnt w 0 = 0 := by simp [cnt]

theorem cnt_succ {N : ℕ} (w : Fin N → Bool) (i : Fin N) : cnt w (i.val + 1) = cnt w i.val + if w i = true then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (a := i) (by simp)]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : j.val = i.val
      · exact Or.inl h3
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨by omega, by rw [Fin.ext h1]; exact h⟩
      · exact ⟨by omega, h2⟩
  · rw [add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun h2 => ⟨fun h1 => ?_, fun h1 => by omega⟩
    have : j.val ≠ i.val := fun h3 => h (by rw [← Fin.ext h3]; exact h2)
    omega

theorem cnt_take {N : ℕ} (w : Fin N → Bool) : ∀ m ≤ N, ((List.ofFn w).take m).count true = cnt w m
  | 0, _ => by simp [cnt_zero]
  | m + 1, hm => by
    have h := cnt_succ w ⟨m, hm⟩
    rw [List.take_add_one, List.count_append, cnt_take w m (by omega)]
    simp only at h
    rw [h, List.getElem?_ofFn, dite_eq_left (show m < N from hm)]
    cases w ⟨m, hm⟩ <;> simp

variable {M}

/-- The blue corner of a flag. -/
abbrev blue (M : Decorated n) (t : ST1.Flag n) : FlagSphere M.1.val := flagInclusion M.1.val t (triangleCorner 0)

theorem blue_link {N : ℕ} {w : Fin N → Bool} {f} (h : Reads M w f) (i : Fin N) : blue M (f (cyclicNext i) false) = blue M (f i true) := by
  rw [h.link]; exact P490.corner_eq M _ (by decide)

theorem blue_red {N : ℕ} {w : Fin N → Bool} {f} (h : Reads M w f) {i : Fin N} (hi : w i = false) : blue M (f i false) = blue M (f i true) := by
  have h1 := h.other i true
  rw [Bool.not_true] at h1
  have h2 : ¬ (f i true).1.1 ∈ M.2 := fun h3 => by rw [(h.color i true).1 h3] at hi; cases hi
  rw [h1]; unfold blue seam
  rw [ite_eq_right h2]; exact P490.corner_eq M _ (by decide)

/-- Near each letter there is a blue letter with the number which `centralPanel` reads there, at the same blue vertex. -/
theorem partner {N : ℕ} {w : Fin N → Bool} {f} (h : Reads M w f) (hb : ∃ i, w i = true) (i : Fin N) :
    ∃ j b, w j = true ∧ cnt w j.val = cnt w (i.val + 1) - 1 ∧ blue M (f i (w i)) = blue M (f j b) := by
  have e1 : blue M (f i (w i)) = blue M (f i true) := by
    cases hw : w i
    · exact blue_red h hw
    · rfl
  rw [e1]
  have back : ∀ (m : ℕ) (hm : m < N), cnt w (m + 1) = 0 ∨
      ∃ j, w j = true ∧ cnt w j.val + 1 = cnt w (m + 1) ∧ blue M (f ⟨m, hm⟩ true) = blue M (f j true) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h1 := cnt_succ w ⟨0, hm⟩
      by_cases hw : w ⟨0, hm⟩ = true
      · rw [ite_eq_left hw] at h1; exact Or.inr ⟨_, hw, h1.symm, rfl⟩
      · rw [ite_eq_right hw] at h1; exact Or.inl (h1.trans (cnt_zero w))
    | succ m ih =>
      intro hm
      have h1 := cnt_succ w ⟨m + 1, hm⟩
      by_cases hw : w ⟨m + 1, hm⟩ = true
      · rw [ite_eq_left hw] at h1; exact Or.inr ⟨_, hw, h1.symm, rfl⟩
      · rw [ite_eq_right hw, add_zero] at h1
        rw [h1]
        refine (ih (by omega)).imp id ?_
        rintro ⟨j, h2, h3, h4⟩
        refine ⟨j, h2, h3, ?_⟩
        rw [← h4, ← blue_red h (Bool.eq_false_iff.2 hw), ← blue_link h ⟨m, by omega⟩]
        congr 2
        exact Fin.ext (Nat.mod_eq_of_lt hm).symm
  rcases back i.val i.isLt with h0 | ⟨j, h2, h3, h4⟩
  swap
  · exact ⟨j, true, h2, by omega, h4⟩
  obtain ⟨j, hj, hj0⟩ := P661.first_letter w true hb
  have red : ∀ m : Fin N, m.val < j.val → w m = false := fun m hm => by
    refine Bool.eq_false_iff.2 fun h1 => ?_
    exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hj0) (Finset.mem_univ m) ⟨hm, h1⟩
  have hij : i.val < j.val := by
    by_contra h1
    exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) (Finset.mem_univ j) ⟨by omega, hj⟩
  have forth : ∀ m, i.val < m → m ≤ j.val → ∀ hm : m < N, blue M (f i true) = blue M (f ⟨m, hm⟩ false) := by
    intro m him
    induction m, him using Nat.le_induction with
    | base =>
      intro _ hm
      rw [← blue_link h i]; congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hm)
    | succ m him ih =>
      intro hmj hm
      rw [ih (by omega) (by omega), blue_red h (red _ (by exact hmj)), ← blue_link h]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hm)
  exact ⟨j, false, hj, by rw [h0]; exact hj0, forth j.val hij le_rfl j.isLt⟩

end CriticalFK.P1176
#print axioms CriticalFK.P1176.partner
#print axioms CriticalFK.P1176.reads_of
#print axioms CriticalFK.P1176.reads_unique
