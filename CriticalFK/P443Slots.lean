import CriticalFK.S12StatementsMosaics

/-! P443: the two finite statements on slot lists (U7.6a, p. 112). -/
namespace CriticalFK.P443
open CriticalFK.S08 CriticalFK.F14

/-- Adding deeper prefixes to both side lists. -/
def ext (L R : List ℕ) (f : SlotFrame) : SlotFrame :=
  {f with left := L ++ f.left, right := R ++ f.right}

def side (L R : List ℕ) : Side → List ℕ
  | .left => L
  | .right => R

theorem ext_sideList (L R : List ℕ) (f : SlotFrame) (s : Side) :
    (ext L R f).sideList s = side L R s ++ f.sideList s := by
  cases s <;> rfl

theorem ext_replace (L R : List ℕ) (f : SlotFrame) (s : Side) (xs : List ℕ) (a : ℕ) :
    (ext L R f).replace s (side L R s ++ xs) a = ext L R (f.replace s xs a) := by
  cases s <;> rfl

theorem bridge_ext (L R : List ℕ) (b c : SlotFrame) (s : Side) (j p : ℕ)
    (h : bridgeSlots b s j p = some c) :
    bridgeSlots (ext L R b) s j p = some (ext L R c) := by
  unfold bridgeSlots at h ⊢
  have ha : (ext L R b).active = b.active := rfl
  have ht : (ext L R b).target = b.target := rfl
  rw [ha, ht]
  by_cases h0 : b.active = b.target
  · simp [h0] at h
  rw [if_neg h0] at h ⊢
  simp only [ext_sideList]
  generalize b.sideList s = xs at h ⊢
  by_cases h1 : j + 2 ≤ xs.length
  · have h1' : j + 2 ≤ (side L R s ++ xs).length := by simp; omega
    simp only [if_pos h1] at h
    simp only [if_pos h1']
    have e1 : (side L R s ++ xs)[(side L R s ++ xs).length - j - 1]? =
        xs[xs.length - j - 1]? := by
      rw [List.getElem?_append_right (by simp; omega)]
      congr 1; simp; omega
    have e2 : (side L R s ++ xs)[(side L R s ++ xs).length - j - 2]? =
        xs[xs.length - j - 2]? := by
      rw [List.getElem?_append_right (by simp; omega)]
      congr 1; simp; omega
    have e3 : (side L R s ++ xs).take ((side L R s ++ xs).length - j - 2) =
        side L R s ++ xs.take (xs.length - j - 2) := by
      rw [show (side L R s ++ xs).length - j - 2 =
        (side L R s).length + (xs.length - j - 2) by simp; omega, List.take_length_add_append]
    rw [e1, e2, e3]
    cases h2 : xs[xs.length - j - 1]? with
    | none => simp [h2] at h
    | some d =>
      cases h3 : xs[xs.length - j - 2]? with
      | none => simp [h2, h3] at h
      | some a =>
        simp only [h2, h3, Option.bind_eq_bind, Option.bind_some] at h ⊢
        split_ifs at h ⊢ with h4
        simp only [Option.some.injEq] at h ⊢
        rw [ext_replace, h]
  · simp [if_neg h1] at h

theorem face_ext (L R : List ℕ) (b c : SlotFrame) (s : Side) (k : ℕ) (r : List ℕ) (o : Bool)
    (h : faceSlots b s k r o = some c) :
    faceSlots (ext L R b) s k r o = some (ext L R c) := by
  unfold faceSlots at h ⊢
  have ha : (ext L R b).active = b.active := rfl
  have ht : (ext L R b).target = b.target := rfl
  rw [ha, ht]
  by_cases h0 : b.active = b.target
  · simp [h0] at h
  rw [if_neg h0] at h ⊢
  simp only [ext_sideList]
  generalize b.sideList s = xs at h ⊢
  by_cases h1 : k = 1
  · simp only [if_pos h1] at h ⊢
    split_ifs at h ⊢ with h2
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, a, rfl⟩
    · simp at h
    · rw [List.concat_eq_append] at h ⊢
      rw [← List.append_assoc]
      simp only [List.getLast?_append, List.getLast?_singleton, List.dropLast_concat,
        Option.bind_eq_bind, Option.some_or, Option.bind_some] at h ⊢
      split_ifs at h ⊢ with h4
      simp only [Option.some.injEq] at h ⊢
      rw [ext_replace, h]
  · simp only [if_neg h1] at h ⊢
    split_ifs at h ⊢ with h2
    cases h3 : r.getLast? with
    | none => simp [h3] at h
    | some a =>
      simp only [h3, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h ⊢
      rw [List.append_assoc, ext_replace, h]

theorem apply_ext (L R : List ℕ) (b c : SlotFrame) (i : SlotInstruction)
    (h : applySlot b i = some c) : applySlot (ext L R b) i = some (ext L R c) := by
  cases i with
  | bridge s j p => exact bridge_ext L R b c s j p h
  | face s k r o => exact face_ext L R b c s k r o h

theorem explore_ext (L R : List ℕ) (w : List SlotInstruction) : ∀ b : SlotFrame,
    (exploreSlots b w).length = w.length + 1 →
    exploreSlots (ext L R b) w = (exploreSlots b w).map (ext L R) := by
  induction w with
  | nil => intro b _; rfl
  | cons i w ih =>
    intro b h
    cases hb : applySlot b i with
    | none => simp [exploreSlots, hb] at h
    | some c =>
      simp only [exploreSlots, hb, List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [exploreSlots, hb, apply_ext L R b c i hb, List.map_cons, ih c h]

/-- `CriticalFK.S12.U7_6a_offsets`, without hypotheses. -/
theorem U7_6a_offsets_of : CriticalFK.S12.U7_6a_offsets :=
  fun b w L R h => explore_ext L R w b h

theorem replace_same (b : SlotFrame) (s : Side) (xs : List ℕ) (a : ℕ) :
    (b.replace s xs a).sideList s = xs := by cases s <;> rfl

theorem replace_other (b : SlotFrame) (s s' : Side) (hs : s' ≠ s) (xs : List ℕ) (a : ℕ) :
    (b.replace s xs a).sideList s' = b.sideList s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd rfl hs

theorem bridge_take (b c : SlotFrame) (s s' : Side) (j p h : ℕ)
    (hc : bridgeSlots b s j p = some c) (hh : h ≤ (c.sideList s').length) :
    (c.sideList s').take h = (b.sideList s').take h := by
  have key : ∃ n a, c = b.replace s ((b.sideList s).take n) a := by
    unfold bridgeSlots at hc
    by_cases h0 : b.active = b.target
    · simp [h0] at hc
    rw [if_neg h0] at hc
    by_cases h1 : j + 2 ≤ (b.sideList s).length
    · simp only [if_pos h1] at hc
      cases h2 : (b.sideList s)[(b.sideList s).length - j - 1]? with
      | none => simp [h2] at hc
      | some d =>
        cases h3 : (b.sideList s)[(b.sideList s).length - j - 2]? with
        | none => simp [h2, h3] at hc
        | some a =>
          simp only [h2, h3, Option.bind_eq_bind, Option.bind_some] at hc
          split_ifs at hc with h4
          exact ⟨_, a, (Option.some.inj hc).symm⟩
    · simp [if_neg h1] at hc
  obtain ⟨n, a, rfl⟩ := key
  by_cases hs : s' = s
  · subst hs
    rw [replace_same] at hh ⊢
    rw [List.take_take, min_eq_left]
    exact hh.trans (by simp)
  · rw [replace_other _ _ _ hs]

theorem face_take (b c : SlotFrame) (s s' : Side) (k h : ℕ) (r : List ℕ) (o : Bool)
    (hc : faceSlots b s k r o = some c) (hh : h ≤ (c.sideList s').length)
    (hb : h ≤ (b.sideList s').length) :
    (c.sideList s').take h = (b.sideList s').take h := by
  have key : ∃ a, c = b.replace s ((b.sideList s).dropLast) a ∨
      ∃ ys, c = b.replace s (b.sideList s ++ ys) a := by
    unfold faceSlots at hc
    by_cases h0 : b.active = b.target
    · simp [h0] at hc
    rw [if_neg h0] at hc
    by_cases h1 : k = 1
    · simp only [if_pos h1] at hc
      split_ifs at hc with h2
      cases h3 : (b.sideList s).getLast? with
      | none => simp [h3] at hc
      | some a =>
        simp only [h3, Option.bind_eq_bind, Option.bind_some] at hc
        split_ifs at hc with h4
        exact ⟨a, Or.inl (Option.some.inj hc).symm⟩
    · simp only [if_neg h1] at hc
      split_ifs at hc with h2
      cases h3 : r.getLast? with
      | none => simp [h3] at hc
      | some a =>
        simp only [h3, Option.bind_eq_bind, Option.bind_some] at hc
        exact ⟨a, Or.inr ⟨_, (Option.some.inj hc).symm⟩⟩
  by_cases hs : s' = s
  · subst hs
    obtain ⟨a, rfl | ⟨ys, rfl⟩⟩ := key
    · rw [replace_same] at hh ⊢
      rw [List.dropLast_eq_take, List.take_take, min_eq_left]
      simpa using hh
    · rw [replace_same, List.take_append_of_le_length hb]
  · obtain ⟨a, rfl | ⟨ys, rfl⟩⟩ := key <;> rw [replace_other _ _ _ hs]

theorem self_mem (b : SlotFrame) (w : List SlotInstruction) : b ∈ exploreSlots b w := by
  cases w <;> simp [exploreSlots]

theorem explore_take (s : Side) (h : ℕ) (w : List SlotInstruction) : ∀ b : SlotFrame,
    (∀ f ∈ exploreSlots b w, h ≤ (f.sideList s).length) →
    ∀ f ∈ exploreSlots b w, (f.sideList s).take h = (b.sideList s).take h := by
  induction w with
  | nil => intro b _ f hf; simp only [exploreSlots, List.mem_singleton] at hf; rw [hf]
  | cons i w ih =>
    intro b hall f hf
    have hb := hall b (self_mem b _)
    cases hc : applySlot b i with
    | none =>
      simp only [exploreSlots, hc, List.mem_singleton] at hf; rw [hf]
    | some c =>
      simp only [exploreSlots, hc, List.mem_cons] at hf hall
      rcases hf with rfl | hf
      · rfl
      have hall' : ∀ f ∈ exploreSlots c w, h ≤ (f.sideList s).length :=
        fun g hg => hall g (Or.inr hg)
      rw [ih c hall' f hf]
      have hcl := hall' c (self_mem c w)
      cases i with
      | bridge s' j p => exact bridge_take b c s' s j p h hc hcl
      | face s' k r o => exact face_take b c s' s k h r o hc hcl hb

/-- `CriticalFK.S12.U7_6a_prefixes`, without hypotheses. -/
theorem U7_6a_prefixes_of : CriticalFK.S12.U7_6a_prefixes :=
  fun b w s h hall => explore_take s h w b hall

end CriticalFK.P443

#print axioms CriticalFK.P443.U7_6a_offsets_of
#print axioms CriticalFK.P443.U7_6a_prefixes_of
