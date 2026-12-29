import CriticalFK.P965Signature

/-! P1800: what one row of a port signature tells about its interface: emptiness, two different named labels, and whether two
interfaces begin with the same label. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1800
open I01 P965

/-- A row of the signature of the boundaries `bs`. -/
def row (bs : List (List ℕ)) (a : List ℕ) : List (Option ℕ) := (allEnds bs).map (entry bs a)

/-- The row names two different labels. -/
def Wide (r : List (Option ℕ)) : Prop := ∃ k, some (k + 1) ∈ r
/-- The two rows name the same first label. -/
def SameHead (r s : List (Option ℕ)) : Prop := ∃ t : ℕ, r[t]? = some (some 0) ∧ s[t]? = some (some 0)

variable {bs : List (List ℕ)} {a b : List ℕ}

theorem end_mem (ha : a ∈ bs) {z : ℕ} (h : a.head? = some z ∨ a.getLast? = some z) : z ∈ allEnds bs := by
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨a, ha, ?_⟩)
  rcases h with h | h <;> simp [h]

theorem entry_some {z k : ℕ} (h : entry bs a z = some k) : z ∈ a.filter (· ∈ allEnds bs) ∧ (a.filter (· ∈ allEnds bs)).idxOf z = k := by
  unfold entry at h
  split_ifs at h with h1
  exact ⟨h1, Option.some.inj h⟩

theorem entry_of {z : ℕ} (h : z ∈ a) (h' : z ∈ allEnds bs) : entry bs a z = some ((a.filter (· ∈ allEnds bs)).idxOf z) := by
  unfold entry
  rw [ite_eq_left (List.mem_filter.2 ⟨h, by simpa using h'⟩)]

theorem named_head (ha : a ∈ bs) {z : ℕ} (h : a.head? = some z) : (a.filter (· ∈ allEnds bs)).head? = some z := by
  cases a with
  | nil => cases h
  | cons y l =>
    cases h
    rw [List.filter_cons_of_pos (by simpa using end_mem ha (.inl rfl))]; rfl

theorem idx_zero {l : List ℕ} {z y : ℕ} (hl : l.head? = some y) (hz : z ∈ l) : l.idxOf z = 0 ↔ z = y := by
  cases l with
  | nil => cases hl
  | cons w l =>
    cases hl
    rw [List.idxOf_cons]
    by_cases h : y = z
    · simp [h]
    · simp [h, Ne.symm h]

theorem row_empty (ha : a ∈ bs) : a = [] ↔ ∀ o ∈ row bs a, o = none := by
  constructor
  · rintro rfl o ho
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ho
    simp [entry]
  · intro h
    by_contra hne
    obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h1 := end_mem ha (z := y) (.inl rfl)
    have := h _ (List.mem_map_of_mem h1)
    rw [entry_of List.mem_cons_self h1] at this
    cases this

/-- A wide row has a label which is not the first one. -/
theorem wide_out (ha : a ∈ bs) (h : Wide (row bs a)) : ∃ y z, a.head? = some y ∧ z ∈ a ∧ z ≠ y := by
  obtain ⟨k, h⟩ := h
  obtain ⟨z, -, hz⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := entry_some hz
  have h3 := (List.mem_filter.1 h1).1
  cases a with
  | nil => cases h3
  | cons y l =>
    refine ⟨y, z, rfl, h3, fun e => ?_⟩
    have := (idx_zero (named_head ha rfl) h1).2 e
    omega

theorem wide_in (ha : a ∈ bs) {y z : ℕ} (hy : a.head? = some y) (hz : a.getLast? = some z) (h : z ≠ y) : Wide (row bs a) := by
  have h1 := end_mem ha (.inr hz)
  have h2 := List.mem_of_getLast? hz
  have h3 : (a.filter (· ∈ allEnds bs)).idxOf z ≠ 0 := fun h0 => h ((idx_zero (named_head ha hy) (List.mem_filter.2 ⟨h2, by simpa using h1⟩)).1 h0)
  refine ⟨(a.filter (· ∈ allEnds bs)).idxOf z - 1, List.mem_map.2 ⟨z, h1, ?_⟩⟩
  rw [entry_of h2 h1, Nat.sub_add_cancel (Nat.pos_of_ne_zero h3)]

theorem same_head (ha : a ∈ bs) (hb : b ∈ bs) {y z : ℕ} (hy : a.head? = some y) (hz : b.head? = some z) : SameHead (row bs a) (row bs b) ↔ y = z := by
  have key : ∀ {a : List ℕ} {y t : ℕ}, a ∈ bs → a.head? = some y → ((row bs a)[t]? = some (some 0) ↔ (allEnds bs)[t]? = some y) := by
    intro a y t ha hy
    unfold row
    rw [List.getElem?_map]
    constructor
    · intro h
      obtain ⟨w, h1, h2⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h3, h4⟩ := entry_some h2
      rw [h1, (idx_zero (named_head ha hy) h3).1 h4]
    · intro h
      have h1 := List.mem_of_mem_head? hy
      have h2 := end_mem ha (.inl hy)
      rw [h, Option.map_some, entry_of h1 h2, (idx_zero (named_head ha hy) (List.mem_filter.2 ⟨h1, by simpa using h2⟩)).2 rfl]
  constructor
  · rintro ⟨t, h1, h2⟩
    exact Option.some.inj (((key ha hy).1 h1).symm.trans ((key hb hz).1 h2))
  · rintro rfl
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (end_mem ha (.inl hy))
    exact ⟨t, (key ha hy).2 ht, (key hb hz).2 ht⟩

/-! ### The rows of a code -/

/-- The labels of one interface, and all of them. -/
def labels (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (q : BoundaryPort) : List ℕ := (chartInterface x P h m q).map Prod.fst
def allLabels (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : List (List ℕ) := (chartPorts h true ++ chartPorts h false).map (labels x P h m)
def rowAt (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (q : BoundaryPort) : List (Option ℕ) := row (allLabels x P h m) (labels x P h m q)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem port_mem {h i : ℕ} (hi : i < (mosaicRequests h).length) (o : Bool) {y : ℕ} (hy : y = 0 ∨ y = 1) :
    (i, o, y) ∈ chartPorts h true ++ chartPorts h false := by
  have : (i, o, y) ∈ chartPorts h o := by
    refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
    rcases hy with rfl | rfl <;> simp [piecePorts]
  cases o
  · exact List.mem_append_right _ this
  · exact List.mem_append_left _ this

theorem labels_mem {h : ℕ} {q : BoundaryPort} (hq : q ∈ chartPorts h true ++ chartPorts h false) : labels x P h m q ∈ allLabels x P h m :=
  List.mem_map_of_mem hq

/-- **The code fixes the rows.** -/
theorem rows_same {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {q : BoundaryPort}
    (hq : q ∈ chartPorts c.key.requests true ++ chartPorts c.key.requests false) :
    rowAt x P c.key.requests m q = rowAt x' P' c.key.requests m' q := by
  have e := (congrArg FiniteChartCode.ports hx.2).trans (congrArg FiniteChartCode.ports hx'.2).symm
  have key : ∀ x P m, (finiteChartCode x P c.key.requests m c.groups).ports =
      (chartPorts c.key.requests true ++ chartPorts c.key.requests false).map (rowAt x P c.key.requests m) := by
    intro x P m
    change portSignature (allLabels x P c.key.requests m) = _
    rw [signature_eq, allLabels, List.map_map]; rfl
  rw [key, key] at e
  exact List.map_inj_left.1 e q hq

end CriticalFK.P1800
