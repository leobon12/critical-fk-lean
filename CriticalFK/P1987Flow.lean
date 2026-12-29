import CriticalFK.P1987Run
import CriticalFK.P1596Callers

/-! P1987: THE LABELS OF THE CALLERS (pure lists). In a blueprint whose walks are legal no label of a birth occurs twice on the boundary of
a caller; a child has old labels of the two sides only, never the target or the source; two callers with a common label lie one above the other. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1987
open I01 P1893
open S08 (SlotFrame lengthStep)
open P1302 (callers readsTarget)

/-- The old labels of a list. -/
def nz (l : List ℕ) : List ℕ := l.filter fun v => decide (v ≠ 0)

theorem mem_nz {l : List ℕ} {v : ℕ} : v ∈ nz l ↔ v ∈ l ∧ v ≠ 0 := by simp [nz]
theorem nz_append (l l' : List ℕ) : nz (l ++ l') = nz l ++ nz l' := List.filter_append ..
theorem nz_sub {l l' : List ℕ} (h : l.Sublist l') : (nz l).Sublist (nz l') := h.filter _
@[simp] theorem nz_zeros (n : ℕ) : nz (List.replicate n 0) = [] := by simp [nz]

/-- One label, one place. -/
theorem nz_place {l : List ℕ} (h : (nz l).Nodup) {r r' v : ℕ} (h1 : l[r]? = some v) (h2 : l[r']? = some v) (hv : v ≠ 0) : r = r' := by
  induction l generalizing r r' with
  | nil => simp at h1
  | cons a l ih =>
    have hl : (nz l).Nodup := (nz_sub (List.sublist_cons_self a l)).nodup h
    have off : ∀ r : ℕ, l[r]? = some v → a = v → False := fun r hr ha => by
      subst ha
      have e : nz (a :: l) = a :: nz l := List.filter_cons_of_pos (by simpa using hv)
      rw [e] at h
      exact (List.nodup_cons.1 h).1 (mem_nz.2 ⟨List.mem_of_getElem? hr, hv⟩)
    cases r with
    | zero =>
      cases r' with
      | zero => rfl
      | succ r' => exact (off r' (by simpa using h2) (by simpa using h1)).elim
    | succ r =>
      cases r' with
      | zero => exact (off r (by simpa using h1) (by simpa using h2)).elim
      | succ r' => exact congrArg Nat.succ (ih hl (by simpa using h1) (by simpa using h2))

/-- The two sides together. -/
def both (w : SlotFrame) : List ℕ := w.left ++ w.right

theorem mem_both {w : SlotFrame} {v : ℕ} : v ∈ both w ↔ ∃ s, v ∈ w.sideList s := by
  rw [both, List.mem_append]
  exact ⟨fun h => h.elim (fun h => ⟨.left, h⟩) fun h => ⟨.right, h⟩, fun ⟨s, h⟩ => by cases s; exacts [.inl h, .inr h]⟩

/-- The frame of a caller at the start: target, source and the two sides are the boundary. -/
theorem frame_perm {V : List ℕ} {s t : ℕ} (hs : s < V.length) (ht : t < V.length) (hne : t ≠ s) :
    ∃ a b, V[t]? = some a ∧ V[s]? = some b ∧ V.Perm (a :: b :: both (frameAt V s t)) := by
  have hp : 0 < V.length := by omega
  set X := V.rotate (t % V.length) with hX
  set z := (s + V.length - t % V.length) % V.length with hz
  have hXl : X.length = V.length := List.length_rotate ..
  have hz0 : 0 < z ∧ z < V.length := by
    rw [hz, Nat.mod_eq_of_lt ht]
    rcases Nat.lt_or_ge s t with h | h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show s + V.length - t = (s - t) + V.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have g0 : X[0]? = V[t]? := by
    rw [hX, Nat.mod_eq_of_lt ht, List.getElem?_rotate hp, Nat.zero_add, Nat.mod_eq_of_lt ht]
  have gz : X[z]? = V[s]? := by
    rw [hX, List.getElem?_rotate hz0.2, hz, Nat.mod_eq_of_lt ht]
    congr 1
    rcases Nat.lt_or_ge s t with h | h
    · rw [Nat.mod_eq_of_lt (show s + V.length - t < V.length by omega), show s + V.length - t + t = s + V.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · rw [show s + V.length - t = (s - t) + V.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show s - t < V.length by omega), Nat.sub_add_cancel h, Nat.mod_eq_of_lt hs]
  refine ⟨V[t], V[s], List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hs, ?_⟩
  have hx0 : X[0]'(by omega) = V[t] := by
    have := g0; rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem ht, Option.some.injEq] at this
  have hxz : X[z]'(by omega) = V[s] := by
    have := gz; rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hs, Option.some.injEq] at this
  have e : X = V[t] :: ((X.take z).drop 1 ++ V[s] :: X.drop (z + 1)) := by
    conv_lhs => rw [← List.take_append_drop z X, List.drop_eq_getElem_cons (show z < X.length by omega), hxz]
    have h1 : X.take z = V[t] :: (X.take z).drop 1 := by
      conv_lhs => rw [← List.drop_zero (l := X.take z), List.drop_eq_getElem_cons (show 0 < (X.take z).length by rw [List.length_take]; omega)]
      rw [List.getElem_take, hx0]
    conv_lhs => rw [h1]
    rfl
  have h2 : V.Perm X := (List.rotate_perm V _).symm
  refine h2.trans ?_
  conv_lhs => rw [e]
  refine List.Perm.cons _ ?_
  change ((X.take z).drop 1 ++ V[s] :: X.drop (z + 1)).Perm (V[s] :: ((X.drop (z + 1)).reverse ++ (X.take z).drop 1))
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  exact (List.perm_append_comm).trans ((List.reverse_perm _).symm.append_right _)

/-- Old labels never come back: along a legal word the old labels of the two sides only become fewer. -/
theorem run_nz {w : SlotFrame} {l : List F14.Step} (h : ∀ t e, l[t]? = some e → (lengthStep (runF w (l.take t)).lengths e).isSome) :
    (nz (both (runF w l))).Sublist (nz (both w)) := by
  obtain ⟨h1, h2⟩ := run_legal w l h
  have key : ∀ s, (nz ((runF w l).sideList s)).Sublist (nz (w.sideList s)) := fun s => by
    obtain ⟨m, hm⟩ := low_ex (h2 s)
    rw [((run_word w l h1 h2).2 s m hm).2.2, nz_append, nz_zeros, List.append_nil]
    exact nz_sub (List.take_sublist _ _)
  rw [both, both, nz_append, nz_append]
  exact (key .left).append (key .right)

theorem cut_side (w : SlotFrame) (s : F14.Side) (j : ℕ) : ∀ v ∈ cutView w s j, v ∈ w.sideList s := by
  intro v hv
  cases s with
  | left => exact List.mem_reverse.1 (List.mem_of_mem_take hv)
  | right => exact List.mem_of_mem_drop hv

theorem cut_nodup {w : SlotFrame} (h : (nz (both w)).Nodup) (s : F14.Side) (j : ℕ) : (nz (cutView w s j)).Nodup := by
  rw [both, nz_append] at h
  cases s with
  | left =>
    refine (nz_sub (List.take_sublist _ _)).nodup ?_
    rw [nz, List.filter_reverse]; exact List.nodup_reverse.2 h.of_append_left
  | right => exact (nz_sub (List.drop_sublist _ _)).nodup h.of_append_right

/-- The labels which a bridge cuts off are gone from the sides. -/
theorem cut_gone {w : SlotFrame} (h : (nz (both w)).Nodup) {s : F14.Side} {j : ℕ} (hj : (lengthStep w.lengths (.bridge s j)).isSome) {v : ℕ} (hv : v ≠ 0)
    (h1 : v ∈ cutView w s j) (h2 : v ∈ both (survivor w (.bridge s j))) : False := by
  have hj' : j + 2 ≤ (w.sideList s).length := by
    rw [lengthStep, get_lengths] at hj
    by_contra hn
    rw [ite_eq_right hn] at hj; simp at hj
  rw [both, nz_append] at h
  have hd := List.disjoint_of_nodup_append h
  -- a label of the tail of a side is not in its beginning
  have half : ∀ (l : List ℕ), (nz l).Nodup → ∀ a b, a ≤ b → v ∈ l.take a → v ∈ l.drop b → False := by
    intro l hl a b hab h3 h4
    obtain ⟨r, hr, e⟩ := List.getElem_of_mem h3
    obtain ⟨r', hr', e'⟩ := List.getElem_of_mem h4
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at e'
    rw [List.length_take] at hr
    rw [List.length_drop] at hr'
    have := nz_place hl (r := r) (r' := b + r') (v := v) (by rw [List.getElem?_eq_getElem (by omega), e]) (by rw [List.getElem?_eq_getElem (by omega), e']) hv
    omega
  cases s with
  | left =>
    simp only [SlotFrame.sideList] at hj'
    have h3 : v ∈ w.left.drop (w.left.length - j) := by
      have : v ∈ (w.left.reverse.take j) := h1
      rw [List.take_reverse] at this; exact List.mem_reverse.1 this
    rcases List.mem_append.1 (show v ∈ w.left.take (w.left.length - j - 2) ++ w.right from h2) with h4 | h4
    · exact half _ h.of_append_left _ _ (by omega) h4 h3
    · exact hd (mem_nz.2 ⟨List.mem_of_mem_drop h3, hv⟩) (mem_nz.2 ⟨h4, hv⟩)
  | right =>
    simp only [SlotFrame.sideList] at hj'
    have h3 : v ∈ w.right.drop (w.right.length - j) := h1
    rcases List.mem_append.1 (show v ∈ w.left ++ w.right.take (w.right.length - j - 2) from h2) with h4 | h4
    · exact hd (mem_nz.2 ⟨h4, hv⟩) (mem_nz.2 ⟨List.mem_of_mem_drop h3, hv⟩)
    · exact half _ h.of_append_right _ _ (by omega) h4 h3

theorem rim_nodup {p i : ℕ} (hi : i < p) : (nz (rimView p i)).Nodup := by
  refine (List.filter_sublist).nodup ?_
  refine (List.nodup_map_iff_inj_on List.nodup_range).2 fun a ha b hb h => ?_
  rw [List.mem_range] at ha hb
  have h' : (a + p - i) % p = (b + p - i) % p := by omega
  have key : ∀ r < p, (r + p - i) % p = if r < i then r + p - i else r - i := fun r hr => by
    split_ifs with h1
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show r + p - i = (r - i) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [key a ha, key b hb] at h'
  split_ifs at h' <;> omega

/-- In a new rim the slot 0 of the rim is the source. -/
theorem rim_zero {p i r : ℕ} (hi : i < p) (h : (rimView p i)[r]? = some 1) : r = i := by
  have hr := (List.getElem?_eq_some_iff.1 h).1
  rw [rimView, List.length_map, List.length_range] at hr
  rw [rimView, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.some.injEq] at h
  have h : (r + p - i) % p = 0 := by omega
  rcases Nat.lt_or_ge r i with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [show r + p - i = (r - i) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega

/-- The part of `Legal` which speaks of the walks. -/
structure Flow (c : FiniteChartCode) (B : Blueprint) (W : Views) : Prop where
  root : W.view [] = rimView B.runs.length (B.sheet []).source ∧ W.birth [] = []
  root' : W.view [0] = rimView B.runs.sum (B.sheet [0]).source ∧ W.birth [0] = [0]
  place : ∀ a ∈ callers c, (B.sheet a).source < (W.view a).length
  aim : ∀ a ∈ callers c, (B.sheet a).steps ≠ [] → W.target a < (W.view a).length ∧ W.target a ≠ (B.sheet a).source
  start : ∀ a ∈ callers c, W.frame a 0 = frameAt (W.view a) (B.sheet a).source (W.target a)
  walk : ∀ a ∈ callers c, ∀ (t : ℕ) (e : F14.Step × S08.Filling), (B.sheet a).steps[t]? = some e → (lengthStep (W.frame a t).lengths e.1).isSome ∧
    W.frame a (t+1) = survivor (W.frame a t) e.1
  kids : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∃ e : F14.Step × S08.Filling, (B.sheet b.dropLast).steps[B.born b]? = some e ∧
    match e.1 with
    | .face _ runs => W.view b = rimView runs.sum (B.sheet b).source ∧ W.birth b = b
    | .bridge s j => if ∃ v ∈ cutView (W.frame b.dropLast (B.born b)) s j, v ≠ 0
        then W.view b = cutView (W.frame b.dropLast (B.born b)) s j ∧ W.birth b = W.birth b.dropLast
        else W.view b = rimView j (B.sheet b).source ∧ W.birth b = b
  apart : ∀ b ∈ callers c, ∀ b' ∈ callers c, b ≠ [] → b ≠ [0] → b' ≠ [] → b' ≠ [0] → b.dropLast = b'.dropLast → B.born b = B.born b' → b = b'

theorem flow_of {c : FiniteChartCode} {B : Blueprint} {W : Views} (h : Legal c B W) : Flow c B W where
  root := ⟨h.roots.1, h.roots.2.1⟩
  root' := h.roots.2.2
  place a ha := by
    by_cases hb : W.birth a = a
    · exact ((h.own a ha).2.1 hb).1
    · rw [((h.own a ha).2.2 hb).1]; exact (h.own a ha).1
  aim a ha hs := by
    obtain ⟨h1, i, v, -, h2, -⟩ := h.aim a ha (.inl hs)
    exact ⟨(List.getElem?_eq_some_iff.1 h2).1, h1⟩
  start := h.start
  walk a ha t e he := ⟨(h.walk a ha t e he).1, (h.walk a ha t e he).2.1⟩
  kids := h.kids
  apart := h.apart

namespace Flow
variable {c : FiniteChartCode} {B : Blueprint} {W : Views} (H : Flow c B W)
include H

/-- The frame after t steps. -/
theorem frame_eq {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t ≤ (B.sheet a).steps.length) :
    W.frame a t = runF (W.frame a 0) (((B.sheet a).steps.map Prod.fst).take t) := by
  refine run_eq (F := W.frame a) (l := (B.sheet a).steps.map Prod.fst) (fun t e he => ?_) t (by simpa using ht)
  rw [List.getElem?_map] at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
  exact (H.walk a ha t e' he').2

theorem legal_steps {a : S12.Address} (ha : a ∈ callers c) (t : ℕ) (e : F14.Step) (he : ((B.sheet a).steps.map Prod.fst)[t]? = some e) :
    (lengthStep (runF (W.frame a 0) (((B.sheet a).steps.map Prod.fst).take t)).lengths e).isSome := by
  rw [List.getElem?_map] at he
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
  rw [← H.frame_eq ha (List.getElem?_eq_some_iff.1 he').1.le]
  exact (H.walk a ha t e' he').1

/-- The old labels of the sides become fewer with the time. -/
theorem later {a : S12.Address} (ha : a ∈ callers c) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ (B.sheet a).steps.length) :
    (nz (both (W.frame a u))).Sublist (nz (both (W.frame a t))) := by
  set l := (B.sheet a).steps.map Prod.fst with hl
  have hll : l.length = (B.sheet a).steps.length := by simp [hl]
  have e : W.frame a u = runF (W.frame a t) ((l.drop t).take (u - t)) := by
    rw [H.frame_eq ha hu, H.frame_eq ha (htu.trans hu), ← runF_append, ← hl]
    congr 1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le htu
    rw [List.take_add, Nat.add_sub_cancel_left]
  rw [e]
  refine run_nz fun r e' he' => ?_
  have hr := (List.getElem?_eq_some_iff.1 he').1
  rw [List.length_take, List.length_drop] at hr
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop] at he'
  have := H.legal_steps ha (t + r) e' he'
  rw [← hl, List.take_add, runF_append] at this
  rwa [List.take_take, min_eq_left (by omega), H.frame_eq ha (htu.trans hu), ← hl]

/-- What a child is: a new rim, or old labels of the sides of its parent, which later are gone. -/
theorem child {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : (W.birth b = b ∧ ∃ p, W.view b = rimView p (B.sheet b).source) ∨
    (W.birth b = W.birth b.dropLast ∧ B.born b < (B.sheet b.dropLast).steps.length ∧ ∃ s j, W.view b = cutView (W.frame b.dropLast (B.born b)) s j ∧
      (lengthStep (W.frame b.dropLast (B.born b)).lengths (.bridge s j)).isSome ∧
      W.frame b.dropLast (B.born b + 1) = survivor (W.frame b.dropLast (B.born b)) (.bridge s j)) := by
  obtain ⟨⟨e, f⟩, he, h⟩ := H.kids b hb h1 h2
  have hw := H.walk _ (P1596.drop_mem hb h1 h2) _ _ he
  cases e with
  | face s runs => exact .inl ⟨h.2, _, h.1⟩
  | bridge s j =>
    simp only at h
    split_ifs at h with hv
    · exact .inr ⟨h.2, (List.getElem?_eq_some_iff.1 he).1, s, j, h.1, hw⟩
    · exact .inl ⟨h.2, _, h.1⟩

theorem start_perm {a : S12.Address} (ha : a ∈ callers c) (hs : (B.sheet a).steps ≠ []) :
    ∃ u v, (W.view a)[W.target a]? = some u ∧ (W.view a)[(B.sheet a).source]? = some v ∧ (W.view a).Perm (u :: v :: both (W.frame a 0)) := by
  rw [H.start a ha]
  exact frame_perm (H.place a ha) (H.aim a ha hs).1 (H.aim a ha hs).2

theorem steps_ne {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) : (B.sheet b.dropLast).steps ≠ [] := by
  obtain ⟨e, he, -⟩ := H.kids b hb h1 h2
  exact List.ne_nil_of_mem (List.mem_of_getElem? he)

/-- **No old label occurs twice on the boundary of a caller.** -/
theorem nodup : ∀ (n : ℕ) (a : S12.Address), a.length = n → a ∈ callers c → (nz (W.view a)).Nodup := by
  intro n
  induction n with
  | zero =>
    intro a ha hc
    obtain rfl := List.length_eq_zero_iff.1 ha
    have := H.place [] hc
    rw [H.root.1] at this ⊢
    exact rim_nodup (by simpa [rimView] using this)
  | succ n ih =>
    intro a ha hc
    have h1 : a ≠ [] := by rintro rfl; simp at ha
    have hp := H.place a hc
    by_cases h2 : a = [0]
    · subst h2
      rw [H.root'.1] at hp ⊢
      exact rim_nodup (by simpa [rimView] using hp)
    rcases H.child hc h1 h2 with ⟨-, p, h⟩ | ⟨-, hl, s, j, h, -⟩
    · rw [h] at hp ⊢
      exact rim_nodup (by simpa [rimView] using hp)
    · have hd := P1596.drop_mem hc h1 h2
      rw [h]
      refine cut_nodup ((H.later hd (Nat.zero_le _) hl.le).nodup ?_) s j
      obtain ⟨u, v, -, -, hperm⟩ := H.start_perm hd (H.steps_ne hc h1 h2)
      have := (hperm.filter _).nodup_iff.1 (ih _ (by simp [ha]) hd)
      exact (nz_sub ((List.sublist_cons_self v _).trans (List.sublist_cons_self u _))).nodup this

theorem nodup' {a : S12.Address} (ha : a ∈ callers c) : (nz (W.view a)).Nodup := H.nodup _ a rfl ha

/-- The old labels of a child with the list of its parent: they lie on the sides of the parent, neither at its target nor at its source. -/
theorem below {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) (h3 : W.birth b ≠ b) {v : ℕ} (hv : v ∈ W.view b) (h0 : v ≠ 0) :
    v ∈ W.view b.dropLast ∧ (W.view b.dropLast)[W.target b.dropLast]? ≠ some v ∧ (W.view b.dropLast)[(B.sheet b.dropLast).source]? ≠ some v := by
  rcases H.child hb h1 h2 with ⟨h, -⟩ | ⟨-, hl, s, j, h, -⟩
  · exact (h3 h).elim
  have hd := P1596.drop_mem hb h1 h2
  have h4 : v ∈ nz (both (W.frame b.dropLast 0)) := (H.later hd (Nat.zero_le _) hl.le).subset
    (mem_nz.2 ⟨mem_both.2 ⟨s, cut_side _ _ _ _ (h ▸ hv)⟩, h0⟩)
  obtain ⟨u, w, h5, h6, hperm⟩ := H.start_perm hd (H.steps_ne hb h1 h2)
  have h7 := (hperm.filter fun v => decide (v ≠ 0)).nodup_iff.1 (H.nodup' hd)
  have h8 : v ∈ both (W.frame b.dropLast 0) := (mem_nz.1 h4).1
  refine ⟨hperm.mem_iff.2 (by simp [h8]), fun e => ?_, fun e => ?_⟩
  · rw [h5, Option.some.injEq] at e
    subst e
    rw [List.filter_cons_of_pos (by simpa using h0)] at h7
    exact (List.nodup_cons.1 h7).1 (List.mem_filter.2 ⟨List.mem_cons_of_mem _ h8, by simpa using h0⟩)
  · rw [h6, Option.some.injEq] at e
    subst e
    have h7 := (nz_sub (List.sublist_cons_self u _)).nodup h7
    rw [nz, List.filter_cons_of_pos (by simpa using h0)] at h7
    exact (List.nodup_cons.1 h7).1 h4

theorem birth_prefix : ∀ (n : ℕ) (a : S12.Address), a.length = n → a ∈ callers c → W.birth a <+: a ∧ (W.birth a ≠ a → a ≠ [] ∧ a ≠ [0] ∧ W.birth a = W.birth a.dropLast) := by
  intro n
  induction n with
  | zero =>
    intro a ha _
    obtain rfl := List.length_eq_zero_iff.1 ha
    rw [H.root.2]; exact ⟨List.prefix_rfl, fun h => (h rfl).elim⟩
  | succ n ih =>
    intro a ha hc
    have h1 : a ≠ [] := by rintro rfl; simp at ha
    by_cases h2 : a = [0]
    · subst h2; rw [H.root'.2]; exact ⟨List.prefix_rfl, fun h => (h rfl).elim⟩
    rcases H.child hc h1 h2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨by rw [h], fun h' => (h' h).elim⟩
    · refine ⟨?_, fun _ => ⟨h1, h2, h⟩⟩
      rw [h]
      exact (ih _ (by simp [ha]) (P1596.drop_mem hc h1 h2)).1.trans (List.dropLast_prefix a)

theorem up {a : S12.Address} (ha : a ∈ callers c) (h : W.birth a ≠ a) : a ≠ [] ∧ a ≠ [0] ∧ W.birth a = W.birth a.dropLast ∧ a.dropLast ∈ callers c := by
  obtain ⟨h1, h2, h3⟩ := (H.birth_prefix _ a rfl ha).2 h
  exact ⟨h1, h2, h3, P1596.drop_mem ha h1 h2⟩

theorem birth_self : ∀ (n : ℕ) (a : S12.Address), a.length = n → a ∈ callers c → W.birth a ∈ callers c ∧ W.birth (W.birth a) = W.birth a := by
  intro n
  induction n with
  | zero =>
    intro a ha hc
    obtain rfl := List.length_eq_zero_iff.1 ha
    rw [H.root.2]; exact ⟨hc, H.root.2⟩
  | succ n ih =>
    intro a ha hc
    by_cases h : W.birth a = a
    · rw [h]; exact ⟨hc, h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := H.up hc h
      rw [h3]; exact ih _ (by simp [ha]) h4

/-- The labels of a caller occur in every caller above it with the same birth, but not at the target or the source there. -/
theorem descend : ∀ (n : ℕ) (a' : S12.Address), a'.length = n → a' ∈ callers c → ∀ a ∈ callers c, a <+: a' → a ≠ a' → W.birth a = W.birth a' →
    ∀ v ∈ W.view a', v ≠ 0 → v ∈ W.view a ∧ (W.view a)[W.target a]? ≠ some v ∧ (W.view a)[(B.sheet a).source]? ≠ some v := by
  intro n
  induction n with
  | zero =>
    intro a' ha' _ a _ hp hne
    obtain rfl := List.length_eq_zero_iff.1 ha'
    exact (hne (List.prefix_nil.1 hp)).elim
  | succ n ih =>
    intro a' ha' hc' a hc hp hne hb v hv h0
    have hlt : a.length < a'.length := lt_of_le_of_ne hp.length_le fun h => hne (hp.eq_of_length h)
    have h1 : W.birth a' ≠ a' := fun h => by
      have := (H.birth_prefix _ a rfl hc).1.length_le
      rw [hb, h] at this; omega
    obtain ⟨g1, g2, g3, g4⟩ := H.up hc' h1
    have hv' := H.below hc' g1 g2 h1 hv h0
    have hp' : a <+: a'.dropLast := (List.prefix_of_prefix_length_le hp (List.dropLast_prefix a') (by simp; omega))
    by_cases he : a = a'.dropLast
    · rw [he]; exact hv'
    · exact ih _ (by simp [ha']) g4 a hc hp' he (hb.trans g3) v hv'.1 h0

/-- **Two callers with the same birth and a common old label lie one above the other.** -/
theorem nested : ∀ (n : ℕ) (a a' : S12.Address), a.length + a'.length = n → a ∈ callers c → a' ∈ callers c → W.birth a = W.birth a' →
    ∀ v ∈ W.view a, v ∈ W.view a' → v ≠ 0 → a <+: a' ∨ a' <+: a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a a' hn ha ha' hb v hv hv' h0
    by_cases h1 : W.birth a = a
    · left; rw [← h1, hb]; exact (H.birth_prefix _ a' rfl ha').1
    by_cases h2 : W.birth a' = a'
    · right; rw [← h2, ← hb]; exact (H.birth_prefix _ a rfl ha).1
    obtain ⟨g1, g2, g3, g4⟩ := H.up ha h1
    obtain ⟨g1', g2', g3', g4'⟩ := H.up ha' h2
    have l1 : a.dropLast.length < a.length := by have := List.length_pos_iff.2 g1; simp; omega
    have l2 : a'.dropLast.length < a'.length := by have := List.length_pos_iff.2 g1'; simp; omega
    have b1 := H.below ha g1 g2 h1 hv h0
    have b2 := H.below ha' g1' g2' h2 hv' h0
    rcases ih _ (by omega) a.dropLast a' rfl g4 ha' (g3.symm.trans hb) v b1.1 hv' h0 with p1 | p1
    swap
    · exact .inr (p1.trans (List.dropLast_prefix a))
    rcases ih _ (by omega) a a'.dropLast rfl ha g4' (hb.trans g3') v hv b2.1 h0 with p2 | p2
    · exact .inl (p2.trans (List.dropLast_prefix a'))
    by_cases e1 : a.dropLast = a'
    · right; rw [← e1]; exact List.dropLast_prefix a
    by_cases e2 : a'.dropLast = a
    · left; rw [← e2]; exact List.dropLast_prefix a'
    have q1 : a.dropLast.length < a'.length := lt_of_le_of_ne p1.length_le fun h => e1 (p1.eq_of_length h)
    have q2 : a'.dropLast.length < a.length := lt_of_le_of_ne p2.length_le fun h => e2 (p2.eq_of_length h)
    have e : a.dropLast = a'.dropLast := by
      have r1 : a.dropLast <+: a'.dropLast := List.prefix_of_prefix_length_le p1 (List.dropLast_prefix a') (by simp at q1 ⊢; omega)
      exact r1.eq_of_length (by simp at q1 q2 l1 l2 ⊢; omega)
    -- two children of one caller: the labels of the earlier one are gone when the later one is cut off
    left
    have main : ∀ {b b' : S12.Address}, b ∈ callers c → b' ∈ callers c → W.birth b ≠ b → W.birth b' ≠ b' → b.dropLast = b'.dropLast → v ∈ W.view b →
        v ∈ W.view b' → B.born b < B.born b' → False := by
      intro b b' hb hb' k1 k2 k3 k4 k5 k6
      obtain ⟨m1, m2, -, m4⟩ := H.up hb k1
      obtain ⟨m1', m2', -⟩ := H.up hb' k2
      rcases H.child hb m1 m2 with ⟨h, -⟩ | ⟨-, n1, s, j, n2, n3, n4⟩
      · exact k1 h
      rcases H.child hb' m1' m2' with ⟨h, -⟩ | ⟨-, n1', s', j', n2', -⟩
      · exact k2 h
      rw [← k3] at n1' n2'
      have hnd : (nz (both (W.frame b.dropLast (B.born b)))).Nodup := by
        obtain ⟨u, w, -, -, hperm⟩ := H.start_perm m4 (H.steps_ne hb m1 m2)
        have := (hperm.filter fun v => decide (v ≠ 0)).nodup_iff.1 (H.nodup' m4)
        exact (H.later m4 (Nat.zero_le _) n1.le).nodup ((nz_sub ((List.sublist_cons_self w _).trans (List.sublist_cons_self u _))).nodup this)
      refine cut_gone hnd n3 h0 (n2 ▸ k4) ?_
      rw [← n4]
      exact (mem_nz.1 ((H.later m4 k6 n1'.le).subset (mem_nz.2 ⟨mem_both.2 ⟨s', cut_side _ _ _ _ (n2' ▸ k5)⟩, h0⟩))).1
    rcases lt_trichotomy (B.born a) (B.born a') with h | h | h
    · exact (main ha ha' h1 h2 e hv hv' h).elim
    · rw [H.apart a ha a' ha' g1 g2 g1' g2' e h]
    · exact (main ha' ha h2 h1 e.symm hv' hv h).elim

/-- All labels lie on the rim of the birth. -/
theorem in_birth {a : S12.Address} (ha : a ∈ callers c) {v : ℕ} (hv : v ∈ W.view a) (h0 : v ≠ 0) : v ∈ W.view (W.birth a) := by
  by_cases h : W.birth a = a
  · rwa [h]
  · exact (H.descend _ a rfl ha _ (H.birth_self _ a rfl ha).1 (H.birth_prefix _ a rfl ha).1 h (H.birth_self _ a rfl ha).2 v hv h0).1

end Flow

end CriticalFK.P1987
