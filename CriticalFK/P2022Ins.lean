import CriticalFK.P1925Defs

/-! P2022: lists with prescribed entries at some places. `ins r l` puts the entries of l at the free places of r; `del r` takes the
prescribed ones out. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2022

variable {α β : Type}

def ins : List (Option α) → List α → List α
  | [], l => l
  | some v :: r, l => v :: ins r l
  | none :: _, [] => []
  | none :: r, a :: l => a :: ins r l

def del : List (Option α) → List α → List α
  | [], q => q
  | _ :: _, [] => []
  | some _ :: r, _ :: q => del r q
  | none :: r, a :: q => a :: del r q

/-- q has the prescribed entries. -/
def Fit (r : List (Option α)) (q : List α) : Prop := ∀ (i : ℕ) (v : α), r[i]? = some (some v) → q[i]? = some v

theorem Fit.tail {o : Option α} {r : List (Option α)} {a : α} {q : List α} (h : Fit (o :: r) (a :: q)) : Fit r q :=
  fun i v hv => by simpa using h (i + 1) v (by simpa using hv)

theorem del_ins : ∀ (r : List (Option α)) (l : List α), del r (ins r l) = l
  | [], l => by simp [ins, del]
  | some v :: r, l => by simp [ins, del, del_ins r l]
  | none :: r, [] => by simp [ins, del]
  | none :: r, a :: l => by simp [ins, del, del_ins r l]

theorem ins_del : ∀ (r : List (Option α)) (q : List α), Fit r q → ins r (del r q) = q
  | [], q, _ => by simp [ins, del]
  | some v :: r, [], h => by simpa using h 0 v (by simp)
  | none :: r, [], _ => by simp [ins, del]
  | some v :: r, a :: q, h => by
    have h0 := h 0 v (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    simp [ins, del, ins_del r q h.tail, h0]
  | none :: r, a :: q, h => by simp [ins, del, ins_del r q h.tail]

theorem del_length : ∀ (r : List (Option α)) (q : List α), Fit r q → q.length = (del r q).length + (r.countP fun o => o.isSome)
  | [], q, _ => by simp [del]
  | some v :: r, [], h => by simpa using h 0 v (by simp)
  | none :: r, [], h => by
    have : ∀ o ∈ r, ¬ (o.isSome = true) := fun o ho hs => by
      obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ho
      simpa using h (i + 1) v (by simpa using hi)
    have h1 : r.countP (fun o => o.isSome) = 0 := List.countP_eq_zero.2 this
    simp [del, h1]
  | some v :: r, a :: q, h => by simp [del, del_length r q h.tail]; omega
  | none :: r, a :: q, h => by simp [del, del_length r q h.tail]; omega

theorem del_mem : ∀ (r : List (Option α)) (q : List α), ∀ v ∈ del r q, v ∈ q
  | [], q, v, h => by simpa [del] using h
  | some _ :: r, [], v, h => by simp [del] at h
  | none :: r, [], v, h => by simp [del] at h
  | some _ :: r, a :: q, v, h => List.mem_cons_of_mem _ (del_mem r q v (by simpa [del] using h))
  | none :: r, a :: q, v, h => by
    simp only [del, List.mem_cons] at h
    exact h.elim (fun h => by simp [h]) fun h => List.mem_cons_of_mem _ (del_mem r q v h)

theorem le_ins : ∀ (r : List (Option α)) (l : List α), l.length ≤ (ins r l).length
  | [], l => by simp [ins]
  | some v :: r, l => by simpa [ins] using (le_ins r l).trans (Nat.le_succ _)
  | none :: r, [] => by simp [ins]
  | none :: r, a :: l => by simpa [ins] using le_ins r l

/-- A free entry moves up, and the last one only may become the last. -/
theorem ins_up : ∀ (r : List (Option α)) (l : List α) (i : ℕ) (v : α), l[i]? = some v →
    ∃ i', i ≤ i' ∧ (ins r l)[i']? = some v ∧ (i + 1 < l.length → i' + 1 < (ins r l).length)
  | [], l, i, v, h => ⟨i, le_rfl, by simpa [ins] using h, by simp [ins]⟩
  | some u :: r, l, i, v, h => by
    obtain ⟨i', h1, h2, h3⟩ := ins_up r l i v h
    exact ⟨i' + 1, by omega, by simpa [ins] using h2, by simpa [ins] using h3⟩
  | none :: r, [], i, v, h => by simp at h
  | none :: r, a :: l, 0, v, h => by
    refine ⟨0, le_rfl, by simpa [ins] using h, fun h' => ?_⟩
    have := le_ins r l
    simp only [ins, List.length_cons] at h' ⊢
    omega
  | none :: r, a :: l, i + 1, v, h => by
    obtain ⟨i', h1, h2, h3⟩ := ins_up r l i v (by simpa using h)
    exact ⟨i' + 1, by omega, by simpa [ins] using h2, by simpa [ins] using h3⟩

/-- The places which r leaves free. -/
def Free (r : List (Option α)) (i : ℕ) : Prop := ∀ v, r[i]? ≠ some (some v)

/-- The word: letters of the free entries, and the letter o at the prescribed places. -/
theorem ins_word (κ : α → β) (o : β) : ∀ (r : List (Option α)) (l : List α),
    (ins (r.map (Option.map fun _ => o)) (l.map κ)).length = (ins r l).length ∧ ∀ i v, (ins r l)[i]? = some v →
      (r[i]? = some (some v) ∧ (ins (r.map (Option.map fun _ => o)) (l.map κ))[i]? = some o) ∨
        (Free r i ∧ v ∈ l ∧ (ins (r.map (Option.map fun _ => o)) (l.map κ))[i]? = some (κ v))
  | [], l => by
    refine ⟨by simp [ins], fun i v h => .inr ⟨fun v => by simp, ?_, ?_⟩⟩
    · exact List.mem_of_getElem? (by simpa [ins] using h)
    · have : l[i]? = some v := by simpa [ins] using h
      simp [ins, this]
  | some u :: r, l => by
    obtain ⟨h1, h2⟩ := ins_word κ o r l
    refine ⟨by simpa [ins] using h1, fun i v h => ?_⟩
    cases i with
    | zero => left; simpa [ins] using h
    | succ i =>
      rcases h2 i v (by simpa [ins] using h) with ⟨a, b⟩ | ⟨a, b, d⟩
      · exact .inl ⟨by simpa using a, by simpa [ins] using b⟩
      · exact .inr ⟨fun w => by simpa using a w, b, by simpa [ins] using d⟩
  | none :: r, [] => by simp [ins]
  | none :: r, a :: l => by
    obtain ⟨h1, h2⟩ := ins_word κ o r l
    refine ⟨by simpa [ins] using h1, fun i v h => ?_⟩
    cases i with
    | zero =>
      have : a = v := by simpa [ins] using h
      subst this
      exact .inr ⟨fun w => by simp, by simp, by simp [ins]⟩
    | succ i =>
      rcases h2 i v (by simpa [ins] using h) with ⟨a, b⟩ | ⟨a, b, d⟩
      · exact .inl ⟨by simpa using a, by simpa [ins] using b⟩
      · exact .inr ⟨fun w => by simpa using a w, List.mem_cons_of_mem _ b, by simpa [ins] using d⟩

/-- If the list is long enough, the prescribed entries stand at their places. -/
theorem ins_fit : ∀ (r : List (Option α)) (l : List α), (∀ i v, r[i]? = some (some v) → i < (ins r l).length) → Fit r (ins r l)
  | [], l, _ => fun i v h => by simp at h
  | some u :: r, l, h => fun i v hv => by
    cases i with
    | zero => simpa [ins] using hv
    | succ i =>
      have := ins_fit r l (fun i v hv => by simpa [ins] using h (i + 1) v (by simpa using hv)) i v (by simpa using hv)
      simpa [ins] using this
  | none :: r, [], h => fun i v hv => by simpa [ins] using h i v hv
  | none :: r, a :: l, h => fun i v hv => by
    cases i with
    | zero => simp at hv
    | succ i =>
      have := ins_fit r l (fun i v hv => by simpa [ins] using h (i + 1) v (by simpa using hv)) i v (by simpa using hv)
      simpa [ins] using this

end CriticalFK.P2022
