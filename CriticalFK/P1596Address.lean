import CriticalFK.P1596Callers
import CriticalFK.P1596Steps

/-! P1596: every caller of a chart is reached by the numbers of the steps at which its ancestors leave their
parents; these numbers are read from the code, and different callers have different numbers. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1596
open I01 P1302 P1404 P873 P872 P865

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The side of an address: red begins with 0. -/
def sideOf (a : S12.Address) : Bool := decide (a.head? = some 0)

/-- Step numbers along an address. -/
def stepAddr (x : PalmSample) (a : S12.Address) : List ℕ :=
  (List.range a.length).filterMap fun j => if a.take (j+1) = [0] then none else childStep x (a.take (j+1))

theorem stepAddr_nil : stepAddr x [] = [] := rfl
theorem stepAddr_zero : stepAddr x [0] = [] := by simp [stepAddr]

theorem stepAddr_child (n : S12.Address) (s : ℕ) :
    stepAddr x (child n s) = stepAddr x n ++ (childStep x (child n s)).toList := by
  obtain ⟨v, hv⟩ : ∃ v, child n s = n ++ [v] := by
    unfold child; split_ifs with h
    · exact ⟨s+1, by rw [h]; rfl⟩
    · exact ⟨s, rfl⟩
  have h0 := (child_ne n s).2
  rw [hv] at h0 ⊢
  unfold stepAddr
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  congr 1
  · refine List.filterMap_congr fun j hj => ?_
    rw [List.take_append_of_le_length (List.mem_range.1 hj)]
  · have : (n ++ [v]).take (n.length+1) = n ++ [v] := List.take_of_length_le (by simp)
    simp only [List.filterMap_cons, List.filterMap_nil, this, h0, ite_false]
    cases childStep x (n ++ [v]) <;> rfl

theorem side_child (n : S12.Address) (s : ℕ) : sideOf (child n s) = sideOf n := by
  unfold sideOf child
  split_ifs with h
  · subst h; simp
  · obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h
    simp

/-- The root caller of a side. -/
def sideRoot (x : PalmSample) (D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)) (s : Bool) :
    FanCaller (ST1.representative x.2.1.1.1) := freshCaller x.2.1 (D s) true

/-- Mosaic callers are step callers. -/
theorem caller_step {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)}
    (hD : embeddedCut (markedLoop x) = some (D false, D true)) (a : S12.Address) {d} (h : mosaicCaller x a = some d) :
    stepCaller x.2.1 (sideRoot x D (sideOf a)) (stepAddr x a) = some d := by
  induction hL : a.length using Nat.strong_induction_on generalizing a d with
  | _ L ih =>
  rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · unfold mosaicCaller at h; rw [hD] at h; exact h
  · unfold mosaicCaller at h; rw [hD] at h; exact h
  · obtain ⟨c0, l, e, h1, h2, h3, rfl⟩ := child_exists h
    have h4 := ih n.length (by rw [← hL, child_length]; omega) n h1 rfl
    rw [stepAddr_child, side_child, h2, step_append, h4]
    have h5 : (callerTrace x.2.1 c0)[l]? = some e := by rw [mosaicTrace, h1] at h3; exact h3
    simp only [Option.toList_some, Option.bind_some, stepCaller, h5]

theorem filterMap_inj {A B : Type*} {f g : A → Option B} {l : List A} (hs : ∀ a ∈ l, (f a).isSome = (g a).isSome)
    (h : l.filterMap f = l.filterMap g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := hs b List.mem_cons_self
    rw [List.filterMap_cons, List.filterMap_cons] at h
    have key : f b = g b ∧ l.filterMap f = l.filterMap g := by
      cases h1 : f b <;> cases h2 : g b <;> rw [h1, h2] at h hb <;> simp at hb h ⊢ <;> exact h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact key.1
    · exact ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) key.2 a ha

/-- Charts with the same lists of entered steps have the same step numbers. -/
theorem steps_unique {x y : PalmSample} (A : Alive x P (reqs c) m) (B : Alive y P (reqs c) m)
    (h : ∀ a ∈ callers c, entered c x a = entered c y a) : ∀ a ∈ callers c, stepAddr x a = stepAddr y a := by
  have hstep : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → childStep x b = childStep y b := by
    intro b hb h1 h2
    have := filterMap_inj (l := callers c) (fun a ha => ?_) (h _ (drop_mem hb h1 h2)) b hb
    · simpa only [h1, h2, ne_eq, not_false_eq_true, true_and, ite_true] using this
    · split_ifs with h3
      · obtain ⟨l, _, _, h4, -⟩ := entered_need A ha h3.1 h3.2.1
        obtain ⟨l', _, _, h5, -⟩ := entered_need B ha h3.1 h3.2.1
        rw [h4, h5]; rfl
      · rfl
  intro a ha
  induction hL : a.length using Nat.strong_induction_on generalizing a with
  | _ L ih =>
  rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · rfl
  · rw [stepAddr_zero, stepAddr_zero]
  · rw [stepAddr_child, stepAddr_child, hstep _ ha (child_ne n s).1 (child_ne n s).2,
      ih n.length (by rw [← hL, child_length]; omega) n (child_mem ha) rfl]

theorem steps_injective {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)}
    (hD : embeddedCut (markedLoop x) = some (D false, D true)) (hx : finiteMosaicAdmissible x P c.key.requests m)
    (A : Alive x P (reqs c) m) {a b : S12.Address} (ha : a ∈ callers c) (hb : b ∈ callers c) (hs : sideOf a = sideOf b)
    (h : stepAddr x a = stepAddr x b) : a = b := by
  obtain ⟨d, hd⟩ := caller_some A ha
  obtain ⟨e, he⟩ := caller_some A hb
  have h1 := caller_step hD a hd
  have h2 := caller_step hD b he
  rw [hs, h, h2] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨i, r, hi, hr⟩ := caller_req ha
  obtain ⟨j, r', hj, hr'⟩ := caller_req hb
  have hl : ∀ {a r : S12.Address}, r.take a.length = a → a.length ≤ r.length := by
    intro a r h
    have := congrArg List.length h
    rw [List.length_take] at this; omega
  have := hx.2.2.2.2.2.2.2.2.2 r (List.mem_of_getElem? hi) r' (List.mem_of_getElem? hj) a.length (hl hr) b.length (hl hr') e e
    (by rw [hr]; exact hd) (by rw [hr']; exact he) rfl
  rwa [hr, hr'] at this

end CriticalFK.P1596
