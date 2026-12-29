import CriticalFK.P1683Cover

/-! P1684: oriented places. A slot on a boundary has a place `r` and a count (the weight of the slots in front of it). `Near`: the
difference of two such pairs is given by a formula of bounded depth. The two sides of a peeling state are one list `cyc`, read
from the target round to the target, and the place of a slot is counted from the active slot. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P865 P1514 P1683

abbrev Crd := ℤ × (Weight → ℤ)

/-- Place `q` of a list, with the weight in front of it. -/
def crn (L : List ℕ) (q : ℕ) : Crd := (q, fun w => total (L.take q) w)

/-- Length and weight of a whole list. -/
def full (L : List ℕ) : Crd := (L.length, fun w => total L w)

section near
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n k : ℕ} {U V W : Crd}

/-- Formulas of depth at most `n`, also with the constant 1. -/
def box1 (d r : ℕ) : ℕ → Finset (S12.SlotExpression d r)
  | 0 => (Finset.univ.image .first ∪ Finset.univ.image .discrepancy) ∪ {.unit 0, .unit (-2), .unit 1}
  | n + 1 => (box1 d r n ∪ (box1 d r n).image .neg) ∪ (box1 d r n ×ˢ box1 d r n).image fun p => .add p.1 p.2

theorem box1_mono (d r : ℕ) {n k : ℕ} (h : n ≤ k) : box1 d r n ⊆ box1 d r k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem box_sub (d r : ℕ) : ∀ n, box d r n ⊆ box1 d r n
  | 0 => fun e h => by
    simp only [box, box1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
  | n + 1 => Finset.union_subset_union (Finset.union_subset_union (box_sub d r n) (Finset.image_subset_image (box_sub d r n)))
    (Finset.image_subset_image (Finset.product_subset_product (box_sub d r n) (box_sub d r n)))

/-- A formula of depth at most `n` has the value `U.1`, and its first part counts slots as `U.2` for the even weights. -/
def Fair (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : ℕ) (U : Crd) : Prop :=
  ∃ e ∈ box1 c.key.schema.first.length c.key.schema.chunks n,
    e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e = U.1 ∧
    ∀ w ∈ P1630.even c x P m, e.compile.first (coordinateCount c x P m w) = U.2 w

def Near (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : ℕ) (U V : Crd) : Prop := Fair c x P m n (U - V)

theorem fair_good {v : ℤ} {f : Weight → ℤ} (h : Good c x P m n v f) : Fair c x P m n (v, f) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, box_sub _ _ _ h1, h2, h3⟩

theorem Fair.mono (h : Fair c x P m n U) (hk : n ≤ k) : Fair c x P m k U := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, box1_mono _ _ hk h1, h2⟩
theorem Fair.add (h : Fair c x P m n U) (h' : Fair c x P m n V) : Fair c x P m (n + 1) (U + V) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  refine ⟨.add e e', Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, e'), Finset.mem_product.2 ⟨h1, h1'⟩, rfl⟩), ?_, fun w hw => ?_⟩
  · change _ = U.1 + V.1
    rw [← h2, ← h2']; rfl
  · change _ = U.2 w + V.2 w
    rw [← h3 w hw, ← h3' w hw]; rfl
theorem Fair.neg (h : Fair c x P m n U) : Fair c x P m (n + 1) (-U) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine ⟨.neg e, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)), ?_, fun w hw => ?_⟩
  · change _ = -U.1
    rw [← h2]; rfl
  · change _ = - U.2 w
    rw [← h3 w hw]; rfl
theorem Fair.sub (h : Fair c x P m n U) (h' : Fair c x P m n V) : Fair c x P m (n + 2) (U - V) := by
  rw [sub_eq_add_neg]; exact (h.mono (Nat.le_succ n)).add h'.neg
theorem fair_zero : Fair c x P m n 0 := fair_good (good_zero n)
theorem fair_two : Fair c x P m n (-2, fun _ => 0) := fair_good (good_two n)
theorem fair_one : Fair c x P m n (1, fun _ => 0) := ⟨.unit 1, box1_mono _ _ (Nat.zero_le n) (by simp [box1]), rfl, fun _ _ => rfl⟩
theorem Fair.congr (h : Fair c x P m n U) (h1 : V.1 = U.1) (h2 : ∀ w ∈ P1630.even c x P m, V.2 w = U.2 w) : Fair c x P m n V := by
  obtain ⟨e, k1, k2, k3⟩ := h
  exact ⟨e, k1, k2.trans h1.symm, fun w hw => (k3 w hw).trans (h2 w hw).symm⟩

theorem Near.mono (h : Near c x P m n U V) (hk : n ≤ k) : Near c x P m k U V := Fair.mono h hk
theorem Near.trans (h : Near c x P m n U V) (h' : Near c x P m n V W) : Near c x P m (n + 1) U W := by
  have := Fair.add h h'
  rwa [sub_add_sub_cancel] at this
theorem Near.symm (h : Near c x P m n U V) : Near c x P m (n + 1) V U := by
  have := Fair.neg h
  rwa [neg_sub] at this
theorem near_of (h1 : U.1 = V.1) (h2 : ∀ w ∈ P1630.even c x P m, U.2 w = V.2 w) : Near c x P m n U V :=
  fair_zero.congr (by simp [h1]) fun w hw => by simp [h2 w hw]
theorem Near.refl (U : Crd) : Near c x P m n U U := near_of rfl fun _ _ => rfl
/-- The difference is a fair pair, up to its sign. -/
theorem near_add (h : Fair c x P m n W) (h1 : U.1 = V.1 + W.1) (h2 : ∀ w ∈ P1630.even c x P m, U.2 w = V.2 w + W.2 w) : Near c x P m n U V :=
  h.congr (by simp [h1]) fun w hw => by simp [h2 w hw]
end near

section lists
variable {L : List ℕ} {q : ℕ}

theorem crn_zero : crn L 0 = 0 := by ext <;> simp [crn, total_nil]
theorem crn_all : crn L L.length = full L := by simp [crn, full]
@[simp] theorem crn_fst : (crn L q).1 = q := rfl
theorem crn_snd (w : Weight) : (crn L q).2 w = total (L.take q) w := rfl

theorem take_append_ge {A B : List ℕ} (h : A.length ≤ q) (w : Weight) : total ((A ++ B).take q) w = total A w + total (B.take (q - A.length)) w := by
  rw [List.take_append, List.take_of_length_le h, total_append]

theorem take_append_le {A B : List ℕ} (h : q ≤ A.length) (w : Weight) : total ((A ++ B).take q) w = total (A.take q) w := by
  rw [List.take_append_of_le_length h]

theorem take_succ_total {v : ℕ} (h : L[q]? = some v) (w : Weight) : total (L.take (q + 1)) w = total (L.take q) w + w v := by
  rw [List.take_add_one, h, total_append]; simp [total_cons, total_nil]

theorem take_reverse_total (h : q ≤ L.length) (w : Weight) : total (L.reverse.take q) w = total L w - total (L.take (L.length - q)) w := by
  rw [List.take_reverse, total_reverse]
  have := total_append (L.take (L.length - q)) (L.drop (L.length - q)) w
  rw [List.take_append_drop] at this
  linarith

/-- Places in a rotated list. -/
theorem crn_rotate {B : List ℕ} (hB : B.Nodup) {i p v : ℕ} (hp : B[p]? = some v) (hq : (B.rotate i)[q]? = some v) :
    crn B p = crn (B.rotate i) q + crn B (i % B.length) ∨ crn B p + full B = crn (B.rotate i) q + crn B (i % B.length) := by
  have hpl := (List.getElem?_eq_some_iff.1 hp).1
  have hql := (List.getElem?_eq_some_iff.1 hq).1
  rw [List.length_rotate] at hql
  rw [← List.rotate_mod] at hq ⊢
  have hi : i % B.length < B.length := Nat.mod_lt _ (by omega)
  generalize i % B.length = i at *
  rw [List.rotate_eq_drop_append_take hi.le] at hq ⊢
  have uniq : ∀ {p'}, B[p']? = some v → p' = p := fun h =>
    (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 hB).1 (h.trans hp.symm)
  have tot : ∀ w, total B w = total (B.take i) w + total (B.drop i) w := fun w => by rw [← total_append, List.take_append_drop]
  rcases lt_or_ge q (B.length - i) with h | h
  · left
    rw [List.getElem?_append_left (by simpa using h), List.getElem?_drop] at hq
    obtain rfl := uniq hq
    refine Prod.ext (by simp [crn]; ring) (funext fun w => ?_)
    change total (B.take (i + q)) w = total ((B.drop i ++ B.take i).take q) w + total (B.take i) w
    rw [take_append_le (by simpa using h.le), List.take_add, total_append]; ring
  · right
    rw [List.getElem?_append_right (by simpa using h), List.length_drop, List.getElem?_take] at hq
    split_ifs at hq with h1
    obtain rfl := uniq hq
    refine Prod.ext (by simp [crn, full]; omega) (funext fun w => ?_)
    change total (B.take (q - (B.length - i))) w + total B w = total ((B.drop i ++ B.take i).take q) w + total (B.take i) w
    rw [take_append_ge (by simpa using h), List.length_drop, List.take_take, min_eq_left h1.le, tot w]; ring
end lists

section state
variable {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} {v : ℕ} {U : Crd}

/-- The slots of a state from the last one before the target round to the target. -/
def cyc (z : PeelState M) : List ℕ := z.frame.right ++ z.frame.active :: (z.frame.left.reverse ++ [z.frame.target])

theorem cyc_eq (z : PeelState M) : cyc z = z.frame.slots.reverse := by simp [cyc, S08.SlotFrame.slots]

/-- Place counted from the active slot. -/
def crd (z : PeelState M) (q : ℕ) : Crd := crn (cyc z) q - crn (cyc z) z.frame.right.length

/-- The slot `v` of the state has the oriented place `U`. -/
def Slot (z : PeelState M) (v : ℕ) (U : Crd) : Prop := ∃ q, (cyc z)[q]? = some v ∧ U = crd z q

theorem cyc_nodup (h : z.Valid) : (cyc z).Nodup := by rw [cyc_eq]; exact List.nodup_reverse.2 h.2.1

theorem mem_cyc (h : z.Valid) : v ∈ cyc z ↔ v ∈ z.disk.boundary := by rw [cyc_eq, List.mem_reverse, (slots_perm h).mem_iff]

theorem slot_exists (h : z.Valid) (hv : v ∈ z.disk.boundary) : ∃ U, Slot z v U := by
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 ((mem_cyc h).2 hv)
  exact ⟨_, q, hq, rfl⟩

theorem Slot.mem (h : z.Valid) (hv : Slot z v U) : v ∈ z.disk.boundary := by
  obtain ⟨q, hq, -⟩ := hv
  exact (mem_cyc h).1 (List.mem_of_getElem? hq)

theorem Slot.unique (h : z.Valid) {V : Crd} (hv : Slot z v U) (hv' : Slot z v V) : U = V := by
  obtain ⟨q, hq, rfl⟩ := hv
  obtain ⟨q', hq', rfl⟩ := hv'
  rw [(List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hq).1 (cyc_nodup h)).1 (hq.trans hq'.symm)]

theorem slot_active (z : PeelState M) : Slot z z.frame.active 0 := ⟨z.frame.right.length, by simp [cyc], by simp [crd]⟩

/-- An entry of the right side. -/
theorem slot_right {h : ℕ} (hv : z.frame.right[h]? = some v) : Slot z v (crn z.frame.right h - full z.frame.right) := by
  have hl := (List.getElem?_eq_some_iff.1 hv).1
  refine ⟨h, by rw [cyc, List.getElem?_append_left hl, hv], ?_⟩
  refine Prod.ext rfl (funext fun w => ?_)
  change total (z.frame.right.take h) w - total z.frame.right w = total ((cyc z).take h) w - total ((cyc z).take z.frame.right.length) w
  rw [cyc, take_append_le hl.le, take_append_le le_rfl, List.take_length]

/-- An entry of the left side. -/
theorem slot_left {h : ℕ} (hv : z.frame.left[h]? = some v) : Slot z v ((z.frame.left.length - h : ℤ),
    fun w => w z.frame.active + total z.frame.left w - total (z.frame.left.take h) w - w v) := by
  have hl := (List.getElem?_eq_some_iff.1 hv).1
  have e : z.frame.right.length + (z.frame.left.length - h) - z.frame.right.length = (z.frame.left.length - 1 - h) + 1 := by omega
  refine ⟨z.frame.right.length + (z.frame.left.length - h), ?_, ?_⟩
  · rw [cyc, List.getElem?_append_right (by omega), e, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by omega), ← hv]
    congr 1; omega
  · refine Prod.ext (by simp [crd, crn]; omega) (funext fun w => ?_)
    change _ = total ((cyc z).take _) w - total ((cyc z).take z.frame.right.length) w
    rw [cyc, take_append_ge (Nat.le_add_right _ _), take_append_le le_rfl, List.take_length, e, List.take_succ_cons, total_cons,
      take_append_le (by simp; omega), take_reverse_total (by omega), show z.frame.left.length - (z.frame.left.length - 1 - h) = h + 1 by omega,
      take_succ_total hv]
    ring

theorem slot_target (z : PeelState M) : Slot z z.frame.target ((z.frame.left.length + 1 : ℤ),
    fun w => w z.frame.active + total z.frame.left w) := by
  refine ⟨z.frame.right.length + (z.frame.left.length + 1), ?_, ?_⟩
  · rw [cyc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp
  · refine Prod.ext (by simp [crd, crn]) (funext fun w => ?_)
    change _ = total ((cyc z).take _) w - total ((cyc z).take z.frame.right.length) w
    rw [cyc, take_append_ge (Nat.le_add_right _ _), take_append_le le_rfl, List.take_length, Nat.add_sub_cancel_left, List.take_succ_cons,
      total_cons, take_append_ge (by simp)]
    simp [total_reverse, total_nil]

/-- **From the boundary to the state**: places on the boundary, counted from the active slot, up to one turn. -/
theorem slot_turn (h : z.Valid) {p a : ℕ} (hp : z.disk.boundary[p]? = some v) (ha : z.disk.boundary[a]? = some z.frame.active) (hv : Slot z v U) :
    crn z.disk.boundary p - crn z.disk.boundary a = U ∨ crn z.disk.boundary p - crn z.disk.boundary a = U + full z.disk.boundary ∨
      crn z.disk.boundary p - crn z.disk.boundary a = U - full z.disk.boundary := by
  have hB := P656.boundary_nodup _ h.1
  obtain ⟨q, hq, rfl⟩ := hv
  obtain ⟨i, hi⟩ := h.2.2
  rw [← cyc_eq] at hi
  have ha' : (cyc z)[z.frame.right.length]? = some z.frame.active := by simp [cyc]
  rw [hi] at hq ha'
  unfold crd
  rw [hi]
  rcases crn_rotate hB hp hq with e1 | e1 <;> rcases crn_rotate hB ha ha' with e2 | e2
  · left; rw [e1, e2]; abel
  · right; left; rw [e1, eq_sub_of_add_eq e2]; abel
  · right; right; rw [eq_sub_of_add_eq e1, e2]; abel
  · left; rw [eq_sub_of_add_eq e1, eq_sub_of_add_eq e2]; abel

theorem near_turn {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {N : ℕ} (h : z.Valid) {p a : ℕ}
    (hp : z.disk.boundary[p]? = some v) (ha : z.disk.boundary[a]? = some z.frame.active) (hv : Slot z v U)
    (h1 : Fair c x P m N (full z.disk.boundary)) (h2 : Fair c x P m N (crn z.disk.boundary a)) :
    Near c x P m (N + 2) (crn z.disk.boundary p) U := by
  have e : crn z.disk.boundary p - U = crn z.disk.boundary a + (crn z.disk.boundary p - crn z.disk.boundary a - U) := by abel
  unfold Near
  rw [e]
  refine (h2.mono (Nat.le_succ N)).add ?_
  rcases slot_turn h hp ha hv with e | e | e <;> rw [e]
  · simpa using fair_zero
  · simpa using h1.mono (Nat.le_succ N)
  · simpa using h1.neg
end state
end CriticalFK.P1684
