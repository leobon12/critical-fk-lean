import CriticalFK.P965Defs
import CriticalFK.P490Face

/-! P1646: ranks in a word of two letters; the interface of a slice of a ring is an interval of ranks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1646
open I01

/-- `R` numbers the letters `b` of the word `w` by `0, ..., T-1` in their order. -/
structure Ranks {N : ℕ} (w : Fin N → Bool) (b : Bool) (R : Fin N → ℕ) (T : ℕ) : Prop where
  lt : ∀ i, w i = b → R i < T
  mono : ∀ i j, w i = b → w j = b → i < j → R i < R j
  surj : ∀ c < T, ∃ i, w i = b ∧ R i = c

variable {N : ℕ} {w : Fin N → Bool} {b : Bool} {R : Fin N → ℕ} {T : ℕ}

/-- The letters with ranks in an interval, in their order. -/
theorem Ranks.interval (H : Ranks w b R T) {P : Fin N → Prop} [∀ i, Decidable (P i ∧ w i = b)] {u v : ℕ} (hv : v ≤ T)
    (h : ∀ i, w i = b → (P i ↔ u ≤ R i ∧ R i < v)) :
    ((List.finRange N).filter fun i => P i ∧ w i = b).map R = List.range' u (v - u) := by
  have h1 : (((List.finRange N).filter fun i => P i ∧ w i = b).map R).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_finRange N).filter _)
    intro i j hi hj hij
    exact H.mono i j (of_decide_eq_true (List.mem_filter.mp hi).2).2 (of_decide_eq_true (List.mem_filter.mp hj).2).2 hij
  have h2 : (List.range' u (v - u)).Pairwise (· < ·) := List.pairwise_lt_range'
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h (Nat.lt_asymm h')) h1 h2 ?_
  refine (List.perm_ext_iff_of_nodup (h1.imp Nat.ne_of_lt) (h2.imp Nat.ne_of_lt)).2 fun c => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨hP, hi⟩, rfl⟩
    have := (h i hi).1 hP
    omega
  · rintro ⟨h3, h4⟩
    obtain ⟨i, hi, rfl⟩ := H.surj c (by omega)
    exact ⟨i, ⟨(h i hi).2 ⟨h3, by omega⟩, hi⟩, rfl⟩

/-- A property which passes to earlier letters holds exactly for the first letters. -/
theorem Ranks.first (H : Ranks w b R T) {Q : Fin N → Prop} [∀ i, Decidable (Q i ∧ w i = b)] (hQ : ∀ i j, w i = b → w j = b → i ≤ j → Q j → Q i) :
    ((List.finRange N).filter fun i => Q i ∧ w i = b).length ≤ T ∧
    ∀ i, w i = b → (Q i ↔ R i < ((List.finRange N).filter fun i => Q i ∧ w i = b).length) := by
  obtain ⟨m, hm, h⟩ : ∃ m ≤ T, ∀ i, w i = b → (Q i ↔ R i < m) := by
    have hinj : ∀ i j, w i = b → w j = b → R i ≤ R j → i ≤ j := fun i j hi hj h =>
      not_lt.1 fun h' => absurd (H.mono j i hj hi h') (by omega)
    by_cases hx : ∃ c, ∃ i, w i = b ∧ R i = c ∧ ¬ Q i
    · obtain ⟨i, hi, h1, h2⟩ := Nat.find_spec hx
      refine ⟨Nat.find hx, h1 ▸ (H.lt i hi).le, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
      · by_contra h3
        exact h2 (hQ i j hi hj (hinj i j hi hj (by omega)) h)
      · by_contra h3
        exact Nat.find_min hx h ⟨j, hj, rfl, h3⟩
    · push Not at hx
      exact ⟨T, le_rfl, fun i hi => ⟨fun _ => H.lt i hi, fun _ => hx _ i hi rfl⟩⟩
  have h1 := congrArg List.length (H.interval (P := Q) (u := 0) hm fun i hi => by rw [h i hi]; simp)
  rw [List.length_map, List.length_range', Nat.sub_zero] at h1
  rw [h1]
  exact ⟨hm, h⟩

/-- A property which passes to later letters holds exactly for the last letters. -/
theorem Ranks.last (H : Ranks w b R T) {Q : Fin N → Prop} [∀ i, Decidable (Q i ∧ w i = b)] (hQ : ∀ i j, w i = b → w j = b → i ≤ j → Q i → Q j) :
    ((List.finRange N).filter fun i => Q i ∧ w i = b).length ≤ T ∧
    ∀ i, w i = b → (Q i ↔ T - ((List.finRange N).filter fun i => Q i ∧ w i = b).length ≤ R i) := by
  obtain ⟨c, h1, h2⟩ : ∃ c ≤ T, ∀ i, w i = b → (¬ Q i ↔ R i < c) :=
    ⟨_, H.first (Q := fun i => ¬ Q i) fun i j hi hj hij h h' => h (hQ i j hi hj hij h')⟩
  have h3 := congrArg List.length (H.interval (P := Q) (u := c) le_rfl fun i hi => by
    have := h2 i hi
    have := H.lt i hi
    constructor
    · intro h; exact ⟨by by_contra h4; exact (h2 i hi).2 (by omega) h, this⟩
    · intro h; by_contra h4; have := (h2 i hi).1 h4; omega)
  rw [List.length_map, List.length_range'] at h3
  rw [h3]
  refine ⟨by omega, fun i hi => ?_⟩
  have := h2 i hi
  rw [show T - (T - c) = c by omega]
  constructor
  · intro h; by_contra h4; exact this.2 (by omega) h
  · intro h; by_contra h4; have := this.1 h4; omega

theorem Ranks.all (H : Ranks w b R T) {Q : Fin N → Prop} [∀ i, Decidable (Q i ∧ w i = b)] (hQ : ∀ i, Q i) :
    ((List.finRange N).filter fun i => Q i ∧ w i = b).length = T := by
  have h := congrArg List.length (H.interval (P := Q) (u := 0) le_rfl fun i hi => by simp [hQ, H.lt i hi])
  simpa using h

/-- Ranks of a list word. -/
theorem ranks_ct (w : List Bool) (b : Bool) :
    Ranks (fun i : Fin w.length => w[i]) b (fun i => P490.ct w b i.val) (P490.ct w b w.length) where
  lt _ h := P490.ct_lt h
  mono i j hi _ hij := by
    have h1 := P490.ct_succ b i
    rw [ite_eq_left hi] at h1
    have := P490.ct_mono w b (show i.val + 1 ≤ j.val from hij)
    omega
  surj _ h := P490.ct_surj h

/-- What a ring gives: ranks of its letters, its base numbers (backwards if `rev`), its labels. -/
structure Ring {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (rev : Bool) (k l : ℕ) (f g : ℕ → ℕ) : Prop where
  ex : ∃ R S : Fin r.length → ℕ, Ranks r.outerBase true R k ∧ Ranks r.outerBase false S l ∧
    (∀ i, r.outerBase i = true → r.baseIndex i = if rev then k - 1 - R i else R i) ∧
    (∀ i j, i ≤ j → if rev then r.baseIndex j ≤ r.baseIndex i else r.baseIndex i ≤ r.baseIndex j) ∧
    (∀ i, 0 < k → r.baseIndex i < k) ∧
    (∀ i, r.outerBase i = true → r.label i = some (f (R i))) ∧
    (∀ i, r.outerBase i = false → r.label i = some (g (S i)))

variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ}

theorem labels_of {b : Bool} {R : Fin r.length → ℕ} {T : ℕ} (H : Ranks r.outerBase b R T) {f : ℕ → ℕ}
    (hf : ∀ i, r.outerBase i = b → r.label i = some (f (R i))) {lo hi u v : ℕ} (hv : v ≤ T)
    (h : ∀ i, r.outerBase i = b → ((lo ≤ r.baseIndex i ∧ r.baseIndex i < hi) ↔ u ≤ R i ∧ R i < v)) :
    (r.interface lo hi b).map Prod.fst = (List.range' u (v - u)).map f := by
  rw [← H.interval (P := fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi) hv h, List.map_map]
  unfold RingPanel.interface
  rw [List.zipIdx_map_fst]
  have e : ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = b) =
      (List.finRange r.length).filter fun i => (lo ≤ r.baseIndex i ∧ r.baseIndex i < hi) ∧ r.outerBase i = b :=
    List.filter_congr fun i _ => decide_eq_decide.2 and_assoc.symm
  rw [e]
  refine List.filterMap_eq_map_iff_forall_eq_some.mpr fun i hi => ?_
  exact hf i (of_decide_eq_true (List.mem_filter.mp hi).2).2

theorem before_eq (o : ℕ) : P965.innerBefore r o =
    ((List.finRange r.length).filter fun i => r.baseIndex i < o ∧ r.outerBase i = false).length := by
  unfold P965.innerBefore
  simp only [and_comm]

theorem Ring.before_all (H : Ring r rev k l f g) (hk : 0 < k) : P965.innerBefore r k = l := by
  obtain ⟨R, S, -, hS, -, -, hb, -⟩ := H.ex
  rw [before_eq]
  exact hS.all fun i => hb i hk

theorem Ring.outer (H : Ring r rev k l f g) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ k) :
    (r.interface lo hi true).map Prod.fst =
      (if rev then List.range' (k - hi) (hi - lo) else List.range' lo (hi - lo)).map f := by
  obtain ⟨R, S, hR, -, hb, -, -, hf, -⟩ := H.ex
  cases rev with
  | false => exact labels_of hR hf h2 fun i hi => by rw [hb i hi]; rfl
  | true =>
    rw [labels_of hR hf (u := k - hi) (v := k - lo) (by omega) fun i hi => by
      have := hR.lt i hi
      rw [hb i hi, ite_eq_left rfl]; omega]
    rw [show k - lo - (k - hi) = hi - lo by omega]; rfl

theorem Ring.inner (H : Ring r rev k l f g) (lo hi : ℕ) :
    (r.interface lo hi false).map Prod.fst =
      if rev then (List.range' (l - P965.innerBefore r hi)
          ((l - P965.innerBefore r lo) - (l - P965.innerBefore r hi))).map g
        else (List.range' (P965.innerBefore r lo) (P965.innerBefore r hi - P965.innerBefore r lo)).map g := by
  obtain ⟨R, S, -, hS, -, hm, -, -, hg⟩ := H.ex
  cases rev with
  | false =>
    have key (o : ℕ) := hS.first (Q := fun i => r.baseIndex i < o) fun i j _ _ hij h =>
      lt_of_le_of_lt (by simpa using hm i j hij) h
    simp only [← before_eq] at key
    refine labels_of hS hg (key hi).1 fun i hi' => ?_
    rw [← (key hi).2 i hi', ← not_lt, (key lo).2 i hi', not_lt]
  | true =>
    have key (o : ℕ) := hS.last (Q := fun i => r.baseIndex i < o) fun i j _ _ hij h =>
      lt_of_le_of_lt (by simpa using hm i j hij) h
    simp only [← before_eq] at key
    refine labels_of hS hg (Nat.sub_le _ _) fun i hi' => ?_
    rw [← (key hi).2 i hi', ← not_lt, (key lo).2 i hi', not_le, and_comm]

end CriticalFK.P1646
