import CriticalFK.P160Ring

/-! Inverse ring additions identify no old vertices: from the bare dart identities of
`S03.RingAssembly`. No hypothesis. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P160
open S08 S03

variable {k l : ℕ} (w : RingWord k l) (D : Disk k) (E : Disk l)

/-- One turn around the origin of a dart. -/
def turn (x : RingDart D E) : RingDart D E := ringNext w D E (ringFlip D E x)

/-- The disk vertex at the origin of a dart of the glued map. -/
def originVertex : RingDart D E → FillingVertex ⟨k, D⟩ ⊕ FillingVertex ⟨l, E⟩
  | .inl (.inl a) => .inl (diskVertex D a)
  | .inl (.inr a) => .inr (diskVertex E a)
  | .inr (i, true) => .inl (boundaryVertex D (cnt w (i.val + 1) true))
  | .inr (i, false) => .inr (boundaryVertex E (l - cnt w i.val false + 1))

variable {w D E}

theorem base_true {i : Fin (k+l)} (h : w.val i = true) :
    ringBase w D E i = (boundaryDart D (cnt w i.val true)).map (Sum.inl ∘ Sum.inl) := by
  unfold ringBase; rw [ite_eq_left h]; rfl

theorem base_false {i : Fin (k+l)} (h : w.val i = false) :
    ringBase w D E i = (boundaryDart E (l - cnt w i.val false)).map (Sum.inl ∘ Sum.inr) := by
  unfold ringBase
  rw [ite_eq_right (by simp [h]), boundary_mod]; rfl

theorem turn_disk (y : DiskDart D ⊕ DiskDart E) :
    (∃ i, ringBase w D E i = some (ringFlip D E (.inl y)) ∧
      turn w D E (.inl y) = .inr (i, w.val i)) ∨
    ((¬ ∃ i, ringBase w D E i = some (ringFlip D E (.inl y))) ∧
      turn w D E (.inl y) = .inl (Sum.map (fun a => diskNext D (diskFlip D a))
        (fun a => diskNext E (diskFlip E a)) y)) := by
  rcases y with a | a
  · change (∃ i, _ ∧ ringNext w D E (.inl (.inl (diskFlip D a))) = _) ∨
      _ ∧ ringNext w D E (.inl (.inl (diskFlip D a))) = _
    by_cases H : ∃ i, ringBase w D E i = some (.inl (.inl (diskFlip D a)))
    · exact .inl ⟨H.choose, H.choose_spec, by simp only [ringNext]; rw [dite_eq_left H]⟩
    · exact .inr ⟨H, by simp only [ringNext]; rw [dite_eq_right H]; rfl⟩
  · change (∃ i, _ ∧ ringNext w D E (.inl (.inr (diskFlip E a))) = _) ∨
      _ ∧ ringNext w D E (.inl (.inr (diskFlip E a))) = _
    by_cases H : ∃ i, ringBase w D E i = some (.inl (.inr (diskFlip E a)))
    · exact .inl ⟨H.choose, H.choose_spec, by simp only [ringNext]; rw [dite_eq_left H]⟩
    · exact .inr ⟨H, by simp only [ringNext]; rw [dite_eq_right H]; rfl⟩

theorem base_left {i : Fin (k+l)} {a : DiskDart D}
    (h : ringBase w D E i = some (.inl (.inl a))) :
    w.val i = true ∧ boundaryDart D (cnt w i.val true) = some a := by
  cases hi : w.val i with
  | true =>
    rw [base_true hi] at h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact ⟨rfl, hc⟩
  | false =>
    rw [base_false hi] at h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 h
    cases he

theorem base_right {i : Fin (k+l)} {a : DiskDart E}
    (h : ringBase w D E i = some (.inl (.inr a))) :
    w.val i = false ∧ boundaryDart E (l - cnt w i.val false) = some a := by
  cases hi : w.val i with
  | false =>
    rw [base_false hi] at h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact ⟨rfl, hc⟩
  | true =>
    rw [base_true hi] at h
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 h
    cases he

theorem pos_true {i : Fin (k+l)} (h : w.val i = true) : 0 < k := by
  have := w.property
  rw [← this]
  exact Finset.card_pos.2 ⟨i, by simp [h]⟩

theorem cnt_false_le (n : ℕ) : cnt w n false ≤ l := by
  refine le_trans ?_ (cnt_total_false w).le
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨j.isLt, hj.2⟩

theorem cnt_false_lt {i : Fin (k+l)} (h : w.val i = false) : cnt w i.val false < l := by
  have h1 := cnt_succ w i false
  rw [ite_eq_left h] at h1
  have := cnt_false_le (w := w) (i.val + 1)
  omega

theorem turn_true (i : Fin (k+l)) :
    (w.val (cyclicNext i) = false ∧ turn w D E (.inr (i, true)) = .inr (cyclicNext i, true)) ∨
    ∃ a, w.val (cyclicNext i) = true ∧
      boundaryDart D (cnt w (cyclicNext i).val true) = some a ∧
      turn w D E (.inr (i, true)) = .inl (.inl a) := by
  change (_ ∧ ringNext w D E (.inr (cyclicNext i, false)) = _) ∨
    ∃ a, _ ∧ _ ∧ ringNext w D E (.inr (cyclicNext i, false)) = _
  cases h : w.val (cyclicNext i) with
  | false => exact .inl ⟨rfl, by simp [ringNext, h]⟩
  | true =>
    obtain ⟨a, ha⟩ := boundary_exists (pos_true h) D (cnt w (cyclicNext i).val true)
    refine .inr ⟨a, rfl, ha, ?_⟩
    simp only [ringNext, h, Bool.false_eq_true, ite_false, base_true h, ha]; rfl

theorem turn_false (i : Fin (k+l)) :
    (w.val (cyclicPrev i) = true ∧ turn w D E (.inr (i, false)) = .inr (cyclicPrev i, false)) ∨
    ∃ a, w.val (cyclicPrev i) = false ∧
      boundaryDart E (l - cnt w (cyclicPrev i).val false) = some a ∧
      turn w D E (.inr (i, false)) = .inl (.inr a) := by
  change (_ ∧ ringNext w D E (.inr (cyclicPrev i, true)) = _) ∨
    ∃ a, _ ∧ _ ∧ ringNext w D E (.inr (cyclicPrev i, true)) = _
  cases h : w.val (cyclicPrev i) with
  | true => exact .inl ⟨rfl, by simp [ringNext, h]⟩
  | false =>
    obtain ⟨a, ha⟩ := boundary_exists (Nat.zero_lt_of_lt (cnt_false_lt h)) E
      (l - cnt w (cyclicPrev i).val false)
    refine .inr ⟨a, rfl, ha, ?_⟩
    simp only [ringNext, h, Bool.true_eq_false, ite_false, base_false h, ha]; rfl

/-- Index bookkeeping at the cut of the cyclic word, blue side. -/
theorem vertex_next (i : Fin (k+l)) :
    boundaryVertex D (cnt w (cyclicNext i).val true) =
      boundaryVertex D (cnt w (i.val + 1) true) := by
  rcases next_cases i with h | ⟨h, h'⟩
  · rw [h]
  · rw [h, h', cnt_zero, cnt_total_true]
    simpa using (boundaryVertex_period D 0).symm

/-- The same on the red side, read backwards. -/
theorem vertex_prev (i : Fin (k+l)) :
    boundaryVertex E (l - cnt w ((cyclicPrev i).val + 1) false + 1) =
      boundaryVertex E (l - cnt w i.val false + 1) := by
  rcases prev_cases i with h | ⟨h, h'⟩
  · rw [← h]
  · rw [h, h', cnt_zero, cnt_total_false, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
      Nat.add_comm l 1]
    exact (boundaryVertex_period E 1).symm

theorem originVertex_turn (x : RingDart D E) :
    originVertex w D E (turn w D E x) = originVertex w D E x := by
  rcases x with y | ⟨i, _ | _⟩
  · rcases turn_disk (w := w) y with ⟨i, hi, ht⟩ | ⟨-, ht⟩ <;> rcases y with a | a
    · obtain ⟨h1, h2⟩ := base_left hi
      rw [ht, h1]
      change Sum.inl _ = Sum.inl _
      rw [cnt_succ, ite_eq_left h1, ← (boundary_some (boundary_some h2).2).1, disk_vertex_step]
    · obtain ⟨h1, h2⟩ := base_right hi
      rw [ht, h1]
      change Sum.inr _ = Sum.inr _
      rw [← (boundary_some (boundary_some h2).2).1, disk_vertex_step]
    · rw [ht]; exact congrArg Sum.inl (disk_vertex_step D a)
    · rw [ht]; exact congrArg Sum.inr (disk_vertex_step E a)
  · rcases turn_false (w := w) (D := D) (E := E) i with ⟨h, ht⟩ | ⟨a, h, ha, ht⟩
    · rw [ht]
      change Sum.inr _ = Sum.inr _
      rw [← vertex_prev i, cnt_succ, ite_eq_right (by simp [h])]; rfl
    · rw [ht]
      change Sum.inr _ = Sum.inr _
      have := cnt_false_lt h
      rw [← vertex_prev i, cnt_succ, ite_eq_left h, (boundary_some ha).1]
      congr 2; omega
  · rcases turn_true (w := w) (D := D) (E := E) i with ⟨h, ht⟩ | ⟨a, h, ha, ht⟩
    · rw [ht]
      change Sum.inl _ = Sum.inl _
      rw [cnt_succ, ite_eq_right (by simp [h]), Nat.add_zero, vertex_next]
    · rw [ht]
      change Sum.inl _ = Sum.inl _
      rw [(boundary_some ha).1, vertex_next]

section Descent
variable {β : Type} (s : RingDart D E → β) (hs : ∀ x, s (turn w D E x) = s x)
include hs

/-- Going forward over red bases, a link reaches the next blue occurrence. -/
theorem blue_link (hk : 0 < k) (i : Fin (k+l)) (n : ℕ) (a : DiskDart D)
    (hn : boundaryDart D n = some a)
    (hv : boundaryDart D (cnt w (i.val + 1) true) = boundaryDart D n) :
    s (.inr (i, true)) = s (.inl (.inl a)) := by
  have dn : ∀ i : Fin (k+l), boundaryDart D (cnt w (cyclicNext i).val true) =
      boundaryDart D (cnt w (i.val + 1) true) := by
    intro i
    rcases next_cases i with h | ⟨h, h'⟩
    · rw [h]
    · rw [h, h', cnt_zero, cnt_total_true]
      simpa using (boundary_period D 0).symm
  let C : Fin (k+l) → Prop := fun i => ∀ a, boundaryDart D (cnt w (i.val + 1) true) = some a →
    s (.inr (i, true)) = s (.inl (.inl a))
  have step : ∀ i, (w.val (cyclicNext i) = true ∨ C (cyclicNext i)) → C i := by
    intro i hc a ha
    rcases turn_true (w := w) (D := D) (E := E) i with ⟨h, ht⟩ | ⟨b, h, hb, ht⟩
    · rcases hc with hc | hc
      · rw [h] at hc; cases hc
      · rw [← hs, ht]
        refine hc a ?_
        rw [cnt_succ, ite_eq_right (by simp [h]), Nat.add_zero, dn, ha]
    · rw [← hs, ht]
      rw [dn, ha] at hb
      cases hb; rfl
  obtain ⟨j, hj⟩ : ∃ j, w.val j = true := by
    have h1 := w.property
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (h1.symm ▸ hk)
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  have nx : ∀ (m : ℕ) (h : m + 1 < k + l), cyclicNext (⟨m, by omega⟩ : Fin (k+l)) = ⟨m+1, h⟩ :=
    fun m h => Fin.ext (Nat.mod_eq_of_lt h)
  have down : ∀ m (hm : m < k + l), (w.val ⟨m, hm⟩ = true ∨ C ⟨m, hm⟩) →
      w.val ⟨0, by omega⟩ = true ∨ C ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => exact fun _ h => h
    | succ m ih =>
      intro hm h
      exact ih (by omega) (.inr (step _ (by rw [nx m hm]; exact h)))
  have h0 := down j.val j.isLt (Or.inl hj)
  have last : C ⟨k + l - 1, by omega⟩ := by
    refine step _ ?_
    have : cyclicNext (⟨k + l - 1, by omega⟩ : Fin (k+l)) = ⟨0, by omega⟩ := by
      refine Fin.ext ?_
      change (k + l - 1 + 1) % (k + l) = 0
      rw [show k + l - 1 + 1 = k + l by omega, Nat.mod_self]
    rw [this]; exact h0
  have all : ∀ q m (hm : m < k + l), m + q = k + l - 1 → C ⟨m, hm⟩ := by
    intro q
    induction q with
    | zero => intro m hm h; obtain rfl : m = k + l - 1 := by omega
              exact last
    | succ q ih =>
      intro m hm h
      exact step _ (.inr (by rw [nx m (by omega)]; exact ih _ _ (by omega)))
  exact all (k + l - 1 - i.val) i.val i.isLt (by have := i.isLt; omega) a (hv.trans hn)

/-- Going backward over blue bases, a link reaches the previous red occurrence. -/
theorem red_link (hl : 0 < l) (i : Fin (k+l)) (a : DiskDart E)
    (hn : boundaryDart E (l - cnt w i.val false + 1) = some a) :
    s (.inr (i, false)) = s (.inl (.inr a)) := by
  have dn : ∀ i : Fin (k+l), boundaryDart E (l - cnt w ((cyclicPrev i).val + 1) false + 1) =
      boundaryDart E (l - cnt w i.val false + 1) := by
    intro i
    rcases prev_cases i with h | ⟨h, h'⟩
    · rw [← h]
    · rw [h, h', cnt_zero, cnt_total_false, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
        Nat.add_comm l 1]
      exact (boundary_period E 1).symm
  let C : Fin (k+l) → Prop := fun i => ∀ a, boundaryDart E (l - cnt w i.val false + 1) = some a →
    s (.inr (i, false)) = s (.inl (.inr a))
  have step : ∀ i, (w.val (cyclicPrev i) = false ∨ C (cyclicPrev i)) → C i := by
    intro i hc a ha
    rcases turn_false (w := w) (D := D) (E := E) i with ⟨h, ht⟩ | ⟨b, h, hb, ht⟩
    · rcases hc with hc | hc
      · rw [h] at hc; cases hc
      · rw [← hs, ht]
        refine hc a ?_
        rw [← ha, ← dn i, cnt_succ w (cyclicPrev i), ite_eq_right (by simp [h])]; rfl
    · rw [← hs, ht]
      have := cnt_false_lt h
      rw [← dn, cnt_succ, ite_eq_left h, show l - (cnt w (cyclicPrev i).val false + 1) + 1 =
        l - cnt w (cyclicPrev i).val false by omega, hb] at ha
      cases ha; rfl
  obtain ⟨j, hj⟩ : ∃ j, w.val j = false := by
    by_contra h
    push Not at h
    have h1 := cnt_total_false w
    have : cnt w (k+l) false = 0 := Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 fun j _ hj => h j hj.2)
    omega
  have pv : ∀ (m : ℕ) (h : m + 1 < k + l), cyclicPrev (⟨m+1, h⟩ : Fin (k+l)) = ⟨m, by omega⟩ := by
    intro m h
    refine Fin.ext ?_
    change (m + 1 + (k + l) - 1) % (k + l) = m
    rw [show m + 1 + (k + l) - 1 = m + (k + l) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have up : ∀ q m (hm : m < k + l), (w.val ⟨m, hm⟩ = false ∨ C ⟨m, hm⟩) → m + q = k + l - 1 →
      w.val ⟨k + l - 1, by omega⟩ = false ∨ C ⟨k + l - 1, by omega⟩ := by
    intro q
    induction q with
    | zero => intro m hm h h'; obtain rfl : m = k + l - 1 := by omega
              exact h
    | succ q ih =>
      intro m hm h h'
      exact ih (m + 1) (by omega) (.inr (step _ (by rw [pv m (by omega)]; exact h))) (by omega)
  have hlast := up (k + l - 1 - j.val) j.val j.isLt (Or.inl hj) (by have := j.isLt; omega)
  have first : C ⟨0, by omega⟩ := by
    refine step _ ?_
    have : cyclicPrev (⟨0, by omega⟩ : Fin (k+l)) = ⟨k + l - 1, by omega⟩ := by
      refine Fin.ext ?_
      change (0 + (k + l) - 1) % (k + l) = k + l - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this]; exact hlast
  have all : ∀ m (hm : m < k + l), C ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => first
    | succ m ih => exact fun hm => step _ (.inr (by rw [pv m hm]; exact ih _))
  exact all i.val i.isLt a hn

theorem blue_descent (a : DiskDart D) :
    s (.inl (.inl (diskNext D (diskFlip D a)))) = s (.inl (.inl a)) := by
  rcases turn_disk (w := w) (E := E) (.inl a) with ⟨i, hi, ht⟩ | ⟨-, ht⟩
  · obtain ⟨h1, h2⟩ := base_left hi
    rw [← hs (.inl (.inl a)), ht, h1]
    have h3 := (boundary_some h2).2
    refine (blue_link s hs (pos_true h1) i _ _ h3 ?_).symm
    rw [cnt_succ, ite_eq_left h1]
  · rw [← hs (.inl (.inl a)), ht]; rfl

theorem red_descent (a : DiskDart E) :
    s (.inl (.inr (diskNext E (diskFlip E a)))) = s (.inl (.inr a)) := by
  rcases turn_disk (w := w) (D := D) (.inr a) with ⟨i, hi, ht⟩ | ⟨-, ht⟩
  · obtain ⟨h1, h2⟩ := base_right hi
    rw [← hs (.inl (.inr a)), ht, h1]
    exact (red_link s hs (Nat.zero_lt_of_lt (cnt_false_lt h1)) i _ (boundary_some h2).2).symm
  · rw [← hs (.inl (.inr a)), ht]; rfl

end Descent

end CriticalFK.P160
