import CriticalFK.P2217Eat
import CriticalFK.P1376Kid
import CriticalFK.P1649Slots

/-! P2218, part 1 (finite): edges which follow each other in a rim meet (`side_meet`, `top_meet`, `bot_meet`); a slot of a side which a step takes off is joined by few meetings to the old and to the new active edge, or it is a slot of the child
of a bridge on this side, at a place which its height gives (`gone`). A face on a side leaves the other side alone. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2218
open I01 S08 S48 P1376
open P1798 (sg sg_len state_ex state_next state_len child_place)

/-- u and v are joined by at most n meetings. -/
def Link {n : ℕ+} (M : ST1.Decorated n) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v
  | n + 1, u, v => Link M n u v ∨ ∃ w, Link M n u w ∧ Meet M w v

section link
variable {n : ℕ+} {M : ST1.Decorated n}

theorem Link.one {u v : ℕ} (h : Meet M u v) : Link M 1 u v := .inr ⟨u, rfl, h⟩

theorem Link.le {a b u v : ℕ} (h : a ≤ b) (hl : Link M a u v) : Link M b u v := by
  induction h with
  | refl => exact hl
  | step _ ih => exact .inl ih

theorem Link.trans {a b u v w : ℕ} (h : Link M a u v) (h' : Link M b v w) : Link M (a + b) u w := by
  induction b generalizing w with
  | zero => cases h'; exact h
  | succ b ih =>
    rcases h' with h' | ⟨q, h1, h2⟩
    · exact .inl (ih h')
    · exact .inr ⟨q, ih h1, h2⟩

theorem Link.symm {a u v : ℕ} (h : Link M a u v) : Link M a v u := by
  induction a generalizing v with
  | zero => exact Eq.symm h
  | succ a ih =>
    rcases h with h | ⟨q, h1, h2⟩
    · exact .inl (ih h)
    · exact (Nat.add_comm 1 a) ▸ (Link.one h2.symm).trans (ih h1)
end link

variable {x : PalmSample} {a : S12.Address}

/-- The slot at the height u of the side k at the step i has the label ℓ. -/
def On (x : PalmSample) (a : S12.Address) (k : Fin 2) (i u ℓ : ℕ) : Prop := ∃ z, requestState x a i = some z ∧ (z.frame.sideList (sg k))[u]? = some ℓ

/-- The active slot at the step i has the label ℓ. -/
def Act (x : PalmSample) (a : S12.Address) (i ℓ : ℕ) : Prop := ∃ z, requestState x a i = some z ∧ z.frame.active = ℓ

/-- The length of a side. -/
abbrev Len (x : PalmSample) (a : S12.Address) (k : Fin 2) (i : ℕ) : ℕ := P1311.sd (P1311.fs x a i) k

theorem len_of {k : Fin 2} {i : ℕ} {z} (h : requestState x a i = some z) : (z.frame.sideList (sg k)).length = Len x a k i := by rw [sg_len, state_len h]

theorem On.lt {k : Fin 2} {i u ℓ : ℕ} (h : On x a k i u ℓ) : u < Len x a k i := by
  obtain ⟨z, h1, h2⟩ := h
  rw [← len_of h1]; exact (List.getElem?_eq_some_iff.1 h2).1

theorem on_of {k : Fin 2} {i u : ℕ} {z} (h : requestState x a i = some z) (hu : u < Len x a k i) : ∃ ℓ, On x a k i u ℓ := by
  rw [← len_of h] at hu
  exact ⟨_, z, h, List.getElem?_eq_getElem hu⟩

theorem On.down {k : Fin 2} {i u u' ℓ : ℕ} (h : On x a k i u ℓ) (hu : u' ≤ u) : ∃ ℓ', On x a k i u' ℓ' := by
  obtain ⟨z, h1, -⟩ := id h
  exact on_of h1 (hu.trans_lt h.lt)

theorem On.one {k : Fin 2} {i u ℓ ℓ' : ℕ} (h : On x a k i u ℓ) (h' : On x a k i u ℓ') : ℓ = ℓ' := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨z', h1', h2'⟩ := h'
  cases h1.symm.trans h1'
  exact Option.some.inj (h2.symm.trans h2')

theorem trace_of {i : ℕ} {z} (h : requestState x a (i + 1) = some z) : ∃ e, (requestTrace x a)[i]? = some e ∧ z = e.after := by
  unfold requestState at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel] at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨e, by simp [requestTrace, hc, he], rfl⟩

/-- **The last step of a slot.** -/
theorem last_step {k : Fin 2} {f u ℓ : ℕ} (h : On x a k f u ℓ) : ∃ i, f ≤ i ∧ (∀ m, f ≤ m → m ≤ i → On x a k m u ℓ) ∧ ∀ ℓ', ¬ On x a k (i + 1) u ℓ' := by
  have hex : ∃ d, ∀ ℓ', ¬ On x a k (f + d + 1) u ℓ' := by
    refine ⟨(requestTrace x a).length, fun ℓ' ⟨z, hz, _⟩ => ?_⟩
    obtain ⟨e, he, -⟩ := trace_of hz
    have := (List.getElem?_eq_some_iff.1 he).1
    omega
  refine ⟨f + Nat.find hex, by omega, fun m h1 h2 => ?_, Nat.find_spec hex⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  clear h1
  induction d with
  | zero => exact h
  | succ d ih =>
    have h3 := Nat.find_min hex (show d < Nat.find hex by omega)
    push Not at h3
    obtain ⟨ℓ', w, hw, h4⟩ := h3
    obtain ⟨z, hz, h5⟩ := ih (by omega)
    obtain ⟨e, he, rfl⟩ := trace_of hw
    refine ⟨_, hw, ?_⟩
    rw [← h5]
    exact P961.applySlot_get (P1374.request_fair hz he).1.2.2.1 (sg k) u (List.getElem?_eq_some_iff.1 h4).1 (List.getElem?_eq_some_iff.1 h5).1

/-! ### Neighbours -/

variable {n : S12.Address} (hf : mosaicCaller x n = finiteCaller x a)
include hf

theorem good_state {i : ℕ} {z} (h0 : 0 < (requestTrace x a).length) (hz : requestState x a i = some z) : z.Valid ∧ P872.Exact z.disk ∧ Vert z.disk := by
  have hz' : mosaicState x n i = some z := by rw [P873.state_same hf]; exact hz
  have h0' : 0 < (mosaicTrace x n).length := by rw [P873.trace_same hf]; exact h0
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 hz'
  refine ⟨P1649.valid_state hc h0' hz', ?_, vert_state hz'⟩
  cases i with
  | zero =>
    have h1 : (mosaicTrace x n)[0]? = some (mosaicTrace x n)[0] := List.getElem?_eq_getElem h0'
    obtain ⟨z', h2, -, h3, -⟩ := P872.step_data hc h1
    cases hz'.symm.trans h2; exact h3
  | succ i =>
    unfold mosaicState at hz'
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz'
    exact (P872.exact_after (P872.exact_mosaic hc) (List.mem_of_getElem? he)).2

omit hf in
/-- Two slots which follow each other in the cyclic order. -/
theorem cyc_meet {k : ℕ+} {M : ST1.Decorated k} {z : PeelState M} (hz : z.Valid) (hx : P872.Exact z.disk) (hv : Vert z.disk) {j u v : ℕ} (hu : z.frame.slots.reverse[j]? = some u)
    (hw : z.frame.slots.reverse[(j + 1) % z.frame.slots.reverse.length]? = some v) : Meet M u v := by
  obtain ⟨-, -, i, hi⟩ := hz
  have hl : z.frame.slots.reverse.length = z.disk.boundary.length := by rw [hi, List.length_rotate]
  have hj := (List.getElem?_eq_some_iff.1 hu).1
  have h2 : 2 ≤ z.disk.boundary.length := by rw [← hl]; simp [SlotFrame.slots]; omega
  refine rotate_meet hx hv (i := i + j) (j := 0) ?_ ?_
  · rw [← List.rotate_rotate, ← hi, List.getElem?_rotate (by omega), zero_add, Nat.mod_eq_of_lt hj]; exact hu
  · rw [← List.rotate_rotate, ← hi, List.getElem?_rotate (by omega), show 0 + 1 + j = j + 1 by omega]; exact hw

omit hf in
theorem slot_place (b : SlotFrame) (k : Fin 2) : b.slots.reverse.length = b.right.length + b.left.length + 2 ∧ b.slots.reverse[b.right.length]? = some b.active ∧ b.slots.reverse[b.right.length + b.left.length + 1]? = some b.target ∧
    ∀ u < (b.sideList (sg k)).length, b.slots.reverse[if k = 0 then b.right.length + b.left.length - u else u]? = (b.sideList (sg k))[u]? := by
  rw [slots_reverse]
  refine ⟨by simp; omega, by simp, ?_, fun u hu => ?_⟩
  · rw [List.getElem?_append_right (by simp; omega)]; simp
  · fin_cases k
    · simp only [sg, SlotFrame.sideList, Fin.zero_eta, ite_true] at hu ⊢
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega)]
      congr 1; simp; omega
    · simp only [sg, SlotFrame.sideList, Fin.mk_one, one_ne_zero, ite_false] at hu ⊢
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hu]

theorem side_meet {i u ℓ ℓ' : ℕ} {k : Fin 2} (h0 : 0 < (requestTrace x a).length) (h : On x a k i u ℓ) (h' : On x a k i (u + 1) ℓ') : Meet (ST1.representative x.2.1.1.1) ℓ ℓ' := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨z', h1', h2'⟩ := h'
  cases h1.symm.trans h1'
  obtain ⟨hv, hx, hV⟩ := good_state hf h0 h1
  obtain ⟨s1, -, -, s2⟩ := slot_place z.frame k
  have hl := (List.getElem?_eq_some_iff.1 h2').1
  have e1 := (s2 u (by omega)).trans h2
  have e2 := (s2 (u + 1) hl).trans h2'
  fin_cases k
  · simp only [Fin.zero_eta, ite_true] at e1 e2
    simp only [sg, SlotFrame.sideList, Fin.zero_eta, ite_true] at hl
    refine (cyc_meet hv hx hV e2 ?_).symm
    rw [Nat.mod_eq_of_lt (by omega), show z.frame.right.length + z.frame.left.length - (u + 1) + 1 = z.frame.right.length + z.frame.left.length - u by omega]; exact e1
  · simp only [Fin.mk_one, one_ne_zero, ite_false] at e1 e2
    simp only [sg, SlotFrame.sideList, Fin.mk_one, one_ne_zero, ite_false] at hl
    refine cyc_meet hv hx hV e1 ?_
    rw [Nat.mod_eq_of_lt (by omega)]; exact e2

theorem top_meet {i u ℓ ℓ' : ℕ} {k : Fin 2} (h0 : 0 < (requestTrace x a).length) (h : On x a k i u ℓ) (hu : u + 1 = Len x a k i) (h' : Act x a i ℓ') : Meet (ST1.representative x.2.1.1.1) ℓ ℓ' := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨z', h1', h2'⟩ := h'
  cases h1.symm.trans h1'
  obtain ⟨hv, hx, hV⟩ := good_state hf h0 h1
  obtain ⟨s1, s3, -, s2⟩ := slot_place z.frame k
  have hl := (List.getElem?_eq_some_iff.1 h2).1
  rw [← len_of h1] at hu
  have e1 := (s2 u hl).trans h2
  rw [h2'] at s3
  fin_cases k
  · simp only [Fin.zero_eta, ite_true] at e1
    simp only [sg, SlotFrame.sideList, Fin.zero_eta, ite_true] at hl hu
    refine (cyc_meet hv hx hV s3 ?_).symm
    rw [Nat.mod_eq_of_lt (by omega), show z.frame.right.length + 1 = z.frame.right.length + z.frame.left.length - u by omega]; exact e1
  · simp only [Fin.mk_one, one_ne_zero, ite_false] at e1
    simp only [sg, SlotFrame.sideList, Fin.mk_one, one_ne_zero, ite_false] at hl hu
    refine cyc_meet hv hx hV e1 ?_
    rw [Nat.mod_eq_of_lt (by omega), hu]; exact s3

theorem bot_meet {i ℓ ℓ' : ℕ} {k : Fin 2} (h0 : 0 < (requestTrace x a).length) (h : On x a k i 0 ℓ) {z} (hz : requestState x a i = some z) (h' : z.frame.target = ℓ') : Meet (ST1.representative x.2.1.1.1) ℓ ℓ' := by
  obtain ⟨z', h1, h2⟩ := h
  cases h1.symm.trans hz
  obtain ⟨hv, hx, hV⟩ := good_state hf h0 h1
  obtain ⟨s1, -, s3, s2⟩ := slot_place z.frame k
  have hl := (List.getElem?_eq_some_iff.1 h2).1
  have e1 := (s2 0 hl).trans h2
  rw [h'] at s3
  fin_cases k
  · simp only [Fin.zero_eta, ite_true, Nat.sub_zero] at e1
    refine cyc_meet hv hx hV e1 ?_
    rw [Nat.mod_eq_of_lt (by omega)]; exact s3
  · simp only [Fin.mk_one, one_ne_zero, ite_false] at e1
    refine (cyc_meet hv hx hV s3 ?_).symm
    rw [← s1, Nat.mod_self]; exact e1

/-! ### One step -/

/-- The old and the new active edge at a bridge. -/
theorem bridge_link {i : ℕ} {e} (he : (requestTrace x a)[i]? = some e) {k : Fin 2} {j : ℕ} (hs : e.step = .bridge (sg k) j) :
    Len x a k (i + 1) + j + 2 = Len x a k i ∧ ∃ ℓ ℓ₁ q, Act x a i ℓ ∧ Act x a (i + 1) ℓ₁ ∧ On x a k i (Len x a k (i + 1) + 1) q ∧ On x a k i (Len x a k (i + 1)) ℓ₁ ∧ Meet (ST1.representative x.2.1.1.1) q ℓ ∧ Meet (ST1.representative x.2.1.1.1) ℓ₁ q := by
  have h0 : 0 < (requestTrace x a).length := by have := (List.getElem?_eq_some_iff.1 he).1; omega
  obtain ⟨z, hz⟩ := state_ex he
  have hz1 := state_next he
  obtain ⟨hev, hx, -⟩ := P1374.request_fair hz he
  obtain ⟨hval, -, happ, -, hm⟩ := hev
  have l0 := len_of (k := k) hz
  have l1 := len_of (k := k) hz1
  rcases e with ⟨step, inst, C, Z⟩
  dsimp only at hs happ hm hz1 l1
  subst hs
  cases inst with
  | face => cases hm
  | bridge s' j' p =>
    obtain ⟨rfl, rfl, -, -, d, hd, hp⟩ := hm
    unfold applySlot bridgeSlots at happ
    simp only [bind, Option.bind] at happ
    split_ifs at happ with g0 g1
    cases hq : (z.frame.sideList (sg k))[(z.frame.sideList (sg k)).length - j - 1]? with
    | none => rw [hq] at happ; cases happ
    | some q =>
      rw [hq] at happ
      dsimp only at happ
      cases hn : (z.frame.sideList (sg k))[(z.frame.sideList (sg k)).length - j - 2]? with
      | none => rw [hn] at happ; cases happ
      | some r =>
        rw [hn] at happ
        dsimp only at happ
        split_ifs at happ with g2
        have e1 := Option.some.inj happ
        have e2 : Z.frame.active = r := by rw [← e1]; fin_cases k <;> rfl
        have e3 : (Z.frame.sideList (sg k)).length = (z.frame.sideList (sg k)).length - j - 2 := by
          rw [← e1]; fin_cases k <;> simp [sg, SlotFrame.replace, SlotFrame.sideList] <;> omega
        have o1 : On x a k i (Len x a k (i + 1) + 1) q := ⟨z, hz, by rw [← l1, e3, show (z.frame.sideList (sg k)).length - j - 2 + 1 = (z.frame.sideList (sg k)).length - j - 1 by omega]; exact hq⟩
        have o2 : On x a k i (Len x a k (i + 1)) r := ⟨z, hz, by rw [← l1, e3]; exact hn⟩
        refine ⟨by omega, z.frame.active, r, q, ⟨z, hz, rfl⟩, ⟨_, hz1, e2⟩, o1, o2, ?_, side_meet hf h0 o2 o1⟩
        obtain ⟨d', hd', h1⟩ := active_dart hval
        have h2 := hval.1 (P656.sideNumber_injective (hd.trans h1.symm))
        subst h2
        obtain ⟨t, ht⟩ := P872.uncrossed hx hd'.uncrossed
        refine ⟨_, ⟨_, hp.trans g2.1.symm, P506.sideOrigin_mem_trace _ _⟩, z.disk.dart d, hd, ?_⟩
        have : tutteSideTrace _ (z.disk.dart (S03.diskFlip z.disk.filling.2 d)) = tutteSideTrace _ (z.disk.dart d) := by rw [hx.1, ht, P872.base_flip]
        rw [← this]; exact P506.sideOrigin_mem_trace _ _

omit hf in
/-- A face takes off at most the top slot of its side, which becomes active; the other side stays. -/
theorem face_link {i : ℕ} {e} (he : (requestTrace x a)[i]? = some e) {k : Fin 2} {runs : List ℕ} (hs : e.step = .face (sg k) runs) :
    (∀ k', k' ≠ k → Len x a k' (i + 1) = Len x a k' i) ∧ Len x a k i ≤ Len x a k (i + 1) + 1 ∧ ∀ ℓ, On x a k i (Len x a k (i + 1)) ℓ → Act x a (i + 1) ℓ := by
  obtain ⟨z, hz⟩ := state_ex he
  have hz1 := state_next he
  obtain ⟨hev, hx, -⟩ := P1374.request_fair hz he
  obtain ⟨hval, -, happ, -, hm⟩ := hev
  have l0 := fun k => len_of (k := k) hz
  have l1 := fun k => len_of (k := k) hz1
  rcases e with ⟨step, inst, C, Z⟩
  dsimp only at hs happ hm hz1 l1
  subst hs
  cases inst with
  | bridge => cases hm
  | face s' d xs o =>
    obtain ⟨rfl, -⟩ := hm
    have hoth : ∀ (b : SlotFrame) (ys : List ℕ) (r : ℕ) (k' : Fin 2), k' ≠ k → ((b.replace (sg k) ys r).sideList (sg k')) = b.sideList (sg k') := by
      intro b ys r k' hk; fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | rfl
    have hself : ∀ (b : SlotFrame) (ys : List ℕ) (r : ℕ), ((b.replace (sg k) ys r).sideList (sg k)) = ys ∧ (b.replace (sg k) ys r).active = r := by
      intro b ys r; fin_cases k <;> exact ⟨rfl, rfl⟩
    unfold applySlot faceSlots at happ
    simp only [bind, Option.bind] at happ
    split_ifs at happ with g0 g1 g2 g3
    · cases hq : (z.frame.sideList (sg k)).getLast? with
      | none => rw [hq] at happ; cases happ
      | some r =>
        rw [hq] at happ
        dsimp only at happ
        split_ifs at happ with g4
        have e1 := Option.some.inj happ
        have e3 : (Z.frame.sideList (sg k)).length = (z.frame.sideList (sg k)).length - 1 := by rw [← e1, (hself _ _ _).1, List.length_dropLast]
        refine ⟨fun k' hk' => by rw [← l0, ← l1, ← e1, hoth _ _ _ _ hk'], by rw [← l0, ← l1, e3]; omega, fun ℓ ⟨w, hw, hℓ⟩ => ⟨Z, hz1, ?_⟩⟩
        cases hz.symm.trans hw
        rw [← e1, (hself _ _ _).2]
        rw [← l1, e3, ← List.getLast?_eq_getElem?, hq] at hℓ
        exact Option.some.inj hℓ
    · cases hq : xs.getLast? with
      | none => rw [hq] at happ; cases happ
      | some r =>
        rw [hq] at happ
        have e1 := Option.some.inj happ
        have e3 : (z.frame.sideList (sg k)).length ≤ (Z.frame.sideList (sg k)).length := by rw [← e1, (hself _ _ _).1, List.length_append]; omega
        refine ⟨fun k' hk' => by rw [← l0, ← l1, ← e1, hoth _ _ _ _ hk'], by rw [← l0, ← l1]; omega, fun ℓ h => ?_⟩
        have := h.lt
        rw [← l0, ← l1] at this; omega

omit hf

theorem bridge_other {i : ℕ} {e} (he : (requestTrace x a)[i]? = some e) {k k' : Fin 2} {j : ℕ} (hs : e.step = .bridge (sg k) j) (hk : k' ≠ k) : Len x a k' (i + 1) = Len x a k' i := by
  obtain ⟨z, hz⟩ := state_ex he
  have hz1 := state_next he
  have hl := (P1374.request_fair hz he).1.2.2.2.1
  rw [hs, state_len hz, state_len hz1] at hl
  simp only [lengthStep] at hl
  split_ifs at hl
  have h1 := Option.some.inj hl
  unfold Len
  rw [← h1]
  fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | rfl

/-- The place of a height on the rim of the child of a bridge. -/
def place (x : PalmSample) (a : S12.Address) (k : Fin 2) (i u : ℕ) : ℕ := if k = 0 then Len x a k i - 1 - u else u - (Len x a k (i + 1) + 2)

/-- The label of the active slot. -/
def act (x : PalmSample) (a : S12.Address) (i : ℕ) : ℕ := ((requestState x a i).map (·.frame.active)).getD 0

theorem Act.eq {i ℓ : ℕ} (h : Act x a i ℓ) : act x a i = ℓ := by obtain ⟨z, h1, h2⟩ := h; simp [act, h1, h2]

theorem act_of {i : ℕ} {z} (h : requestState x a i = some z) : Act x a i (act x a i) := ⟨z, h, by simp [act, h]⟩

theorem On.keep {i u ℓ : ℕ} {k : Fin 2} {e} (he : (requestTrace x a)[i]? = some e) (h : On x a k i u ℓ) (hu : u < Len x a k (i + 1)) : On x a k (i + 1) u ℓ := by
  obtain ⟨z, hz, h5⟩ := h
  have h1 := state_next he
  refine ⟨_, h1, ?_⟩
  rw [← h5]
  exact P961.applySlot_get (P1374.request_fair hz he).1.2.2.1 (sg k) u (by rw [len_of h1]; exact hu) (List.getElem?_eq_some_iff.1 h5).1

/-- The label of a slot. -/
def lab (x : PalmSample) (a : S12.Address) (k : Fin 2) (i u : ℕ) : ℕ := if h : ∃ ℓ, On x a k i u ℓ then h.choose else 0

theorem lab_of {k : Fin 2} {i u : ℕ} (h : ∃ ℓ, On x a k i u ℓ) : On x a k i u (lab x a k i u) := by unfold lab; rw [dite_eq_left h]; exact h.choose_spec

include hf in
/-- **The slots which a step takes off.** -/
theorem gone {i u ℓ : ℕ} {k : Fin 2} {e} (he : (requestTrace x a)[i]? = some e) (h : On x a k i u ℓ) (hu : Len x a k (i + 1) ≤ u) :
    (u < Len x a k (i + 1) + 2 ∧ Link (ST1.representative x.2.1.1.1) 2 ℓ (act x a i) ∧ Link (ST1.representative x.2.1.1.1) 2 ℓ (act x a (i + 1))) ∨
      (∃ j, e.step = .bridge (sg k) j) ∧ Len x a k (i + 1) + 2 ≤ u ∧ e.child.boundary[place x a k i u]? = some ℓ := by
  have h0 : 0 < (requestTrace x a).length := by have := (List.getElem?_eq_some_iff.1 he).1; omega
  have hlt := h.lt
  obtain ⟨z, hz, hℓ⟩ := id h
  have hA := act_of hz
  have hk2 : ∀ s : F14.Side, ∃ k' : Fin 2, s = sg k' := fun s => by cases s; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  cases hs : e.step with
  | bridge s j =>
    obtain ⟨k', rfl⟩ := hk2 s
    by_cases hk : k = k'
    swap
    · have := bridge_other he hs hk; omega
    subst hk
    obtain ⟨l1, α, β, q, b1, b2, b3, b4, m1, m2⟩ := bridge_link hf he hs
    rw [b1.eq, b2.eq]
    rcases Nat.lt_or_ge u (Len x a k (i + 1) + 2) with h1 | h1
    · left
      rcases (show u = Len x a k (i + 1) ∨ u = Len x a k (i + 1) + 1 by omega) with rfl | rfl
      · cases h.one b4
        exact ⟨h1, (Link.one m2).trans (Link.one m1), Link.le (Nat.zero_le _) rfl⟩
      · cases h.one b3
        exact ⟨h1, (Link.one m1).le (by omega), (Link.one m2.symm).le (by omega)⟩
    · refine .inr ⟨⟨j, rfl⟩, h1, ?_⟩
      have m3 := P799.bridgeBoundaries_of _ _ z e (P1374.request_fair hz he).1 _ _ hs
      have m4 := len_of (k := k) hz
      rw [m3, child_place _ _ (by omega) (by unfold place; split_ifs <;> omega), m4]
      rw [← hℓ]; congr 1; unfold place; split_ifs <;> omega
  | face s runs =>
    obtain ⟨k', rfl⟩ := hk2 s
    obtain ⟨f1, f2, f3⟩ := face_link he hs
    by_cases hk : k = k'
    swap
    · have := f1 k hk; omega
    subst hk
    obtain rfl : u = Len x a k (i + 1) := by omega
    refine .inl ⟨by omega, (Link.one (top_meet hf h0 h (by omega) hA)).le (by omega), ?_⟩
    rw [(f3 _ h).eq]; exact Link.le (Nat.zero_le _) rfl

end CriticalFK.P2218
