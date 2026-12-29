import CriticalFK.P1492Cut

/-! P1492: the same step in two maps. `Par`: the sides used by the step correspond, and slots which are counted
from the same end of the polygon stay counted from the same end. Labels enter only through the two numbers `l`
(slots on the left of the active edge) and `r` (slots on the right) which are followed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- Slots of two polygons with the same number from the left (at most `l`) or from the right (at most `r`). -/
def SP (T : EmbeddedDisk M) (T' : EmbeddedDisk M') (l r : ℕ) (s : TutteSide M) (s' : TutteSide M') : Prop :=
  ∃ i i', i < T.filling.1 ∧ i' < T'.filling.1 ∧ sd T i = some s ∧ sd T' i' = some s' ∧
    ((i = i' ∧ i ≤ l) ∨ ∃ j, 1 ≤ j ∧ j ≤ r ∧ i + j = T.filling.1 ∧ i' + j = T'.filling.1)

/-- The same step in two maps: from `T` to `E` and from `T'` to `E'`. -/
structure Par (T E : EmbeddedDisk M) (T' E' : EmbeddedDisk M') (l r l₁ r₁ : ℕ) (R : TutteSide M → TutteSide M' → Prop) : Prop where
  right : ∀ {s s₁ s₂}, R s s₁ → R s s₂ → s₁ = s₂
  left : ∀ {s s₁ s₂}, R s₁ s → R s₂ s → s₁ = s₂
  flip : ∀ {s s'}, R s s' → R (tutteFlip M s) (tutteFlip M' s')
  kind : ∀ {s s'}, R s s' → (∃ t t', s = .inl t ∧ s' = .inl t') ∨ ∃ q q', s = .inr q ∧ s' = .inr q'
  sim : ∀ {t t'}, R (.inl t) (.inl t') → Sim M M' t t'
  seam : ∀ {t t'}, R (.inl t) (.inl t') → R (.inl (seam M t)) (.inl (seam M' t'))
  base : ∀ {t t'}, R (.inl t) (.inl t') → R (bs M t) (bs M' t') ∨ SP E E' l₁ r₁ (bs M t) (bs M' t')
  rim : ∀ {q q'}, R (.inr q) (.inr q') → TriOf R (.inr q) (.inr q') ∨ SP T T' l r (.inr q) (.inr q')
  out : ∀ {s s'}, SP T T' l r s s' → R s s' ∨ SP E E' l₁ r₁ s s'
  inn : ∀ {s s'}, SP E E' l₁ r₁ s s' → SP T T' l r s s' ∨ TriOf R s s'
  mem : ∀ {s s'}, R s s' → s ∈ range T.dart ∧ s' ∈ range T'.dart ∧ s ∉ range E.dart ∧ s' ∉ range E'.dart
  total : ∀ {s}, s ∈ range T.dart → s ∉ range E.dart → ∃ s', R s s'
  total' : ∀ {s'}, s' ∈ range T'.dart → s' ∉ range E'.dart → ∃ s, R s s'
  sub : range E.dart ⊆ range T.dart
  sub' : range E'.dart ⊆ range T'.dart

/-! ### The relation of one step -/

section Rel
variable {ι : Type} {C : EmbeddedDisk M} {C' : EmbeddedDisk M'} {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'}
  {lk : ι → TutteSide M} {lk' : ι → TutteSide M'}

/-- Child, active edge and links. -/
def SR (C : EmbeddedDisk M) (C' : EmbeddedDisk M') (rt : Bool → TutteSide M) (rt' : Bool → TutteSide M')
    (lk : ι → TutteSide M) (lk' : ι → TutteSide M') (s : TutteSide M) (s' : TutteSide M') : Prop :=
  RC C C' s s' ∨ (∃ b, s = rt b ∧ s' = rt' b) ∨ ∃ y, s = lk y ∧ s' = lk' y

/-- What is asked of one of the two maps. -/
structure Pcs (T C : EmbeddedDisk M) (rt : Bool → TutteSide M) (lk : ι → TutteSide M) : Prop where
  root : Rt T rt
  inl : ∀ y, ∃ t, lk y = .inl t
  rtC : ∀ b, rt b ∉ range C.dart
  lkC : ∀ y, lk y ∉ range C.dart
  inj : Function.Injective lk

theorem Rt.inj {T : EmbeddedDisk M} (h : Rt T rt) {b c : Bool} (e : rt b = rt c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (h.ne e).elim
  · exact (h.ne e.symm).elim
  · rfl

theorem Pcs.rtlk {T : EmbeddedDisk M} (h : Pcs T C rt lk) {b y} : rt b ≠ lk y := by
  obtain ⟨q, hq⟩ := h.root.inr b
  obtain ⟨t, ht⟩ := h.inl y
  rw [hq, ht]; exact fun h => nomatch h

theorem SR.right {T : EmbeddedDisk M} (hC : DiskGeometry C) (h : Pcs T C rt lk) {s s₁ s₂}
    (h1 : SR C C' rt rt' lk lk' s s₁) (h2 : SR C C' rt rt' lk lk' s s₂) : s₁ = s₂ := by
  rcases h1 with h1 | ⟨b, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;> rcases h2 with h2 | ⟨c, hc, rfl⟩ | ⟨z, hz, rfl⟩
  · exact h1.right hC h2
  · exact (h.rtC c (hc ▸ h1.mem.1)).elim
  · exact (h.lkC z (hz ▸ h1.mem.1)).elim
  · exact (h.rtC b h2.mem.1).elim
  · rw [h.root.inj hc]
  · exact (h.rtlk hz).elim
  · exact (h.lkC y h2.mem.1).elim
  · exact (h.rtlk hc.symm).elim
  · rw [h.inj hz]

theorem SR.left {T' : EmbeddedDisk M'} (hC : DiskGeometry C') (h : Pcs T' C' rt' lk') {s s₁ s₂}
    (h1 : SR C C' rt rt' lk lk' s₁ s) (h2 : SR C C' rt rt' lk lk' s₂ s) : s₁ = s₂ := by
  rcases h1 with h1 | ⟨b, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;> rcases h2 with h2 | ⟨c, rfl, hc⟩ | ⟨z, rfl, hz⟩
  · exact h1.left hC h2
  · exact (h.rtC c (hc ▸ h1.mem.2)).elim
  · exact (h.lkC z (hz ▸ h1.mem.2)).elim
  · exact (h.rtC b h2.mem.2).elim
  · rw [h.root.inj hc]
  · exact (h.rtlk hz).elim
  · exact (h.lkC y h2.mem.2).elim
  · exact (h.rtlk hc.symm).elim
  · rw [h.inj hz]

theorem SR.kind {T : EmbeddedDisk M} {T' : EmbeddedDisk M'} (hC : DiskGeometry C) (hC' : DiskGeometry C') (h : Pcs T C rt lk)
    (h' : Pcs T' C' rt' lk') {s s'} (h1 : SR C C' rt rt' lk lk' s s') :
    (∃ t t', s = .inl t ∧ s' = .inl t') ∨ ∃ q q', s = .inr q ∧ s' = .inr q' := by
  rcases h1 with h1 | ⟨b, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  · exact h1.kind hC hC'
  · obtain ⟨q, hq⟩ := h.root.inr b
    obtain ⟨q', hq'⟩ := h'.root.inr b
    exact .inr ⟨q, q', hq, hq'⟩
  · obtain ⟨q, hq⟩ := h.inl y
    obtain ⟨q', hq'⟩ := h'.inl y
    exact .inl ⟨q, q', hq, hq'⟩

theorem SR.inl_cases {T : EmbeddedDisk M} (h : Pcs T C rt lk) {t s'} (h1 : SR C C' rt rt' lk lk' (.inl t) s') :
    RC C C' (.inl t) s' ∨ ∃ y, .inl t = lk y ∧ s' = lk' y := by
  rcases h1 with h1 | ⟨b, hb, rfl⟩ | h1
  · exact .inl h1
  · obtain ⟨q, hq⟩ := h.root.inr b
    rw [hq] at hb; cases hb
  · exact .inr h1

theorem TriOf.mono {R R' : TutteSide M → TutteSide M' → Prop} (h : ∀ s s', R s s' → R' s s') {s s'} (h1 : TriOf R s s') : TriOf R' s s' :=
  let ⟨t, t', a, b, c⟩ := h1; ⟨t, t', a, b, h _ _ c⟩

end Rel

/-! ### Bridges -/

section Bridge
variable {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {l r l₁ r₁ : ℕ}

theorem bridge_pcs {rt : Bool → TutteSide M} (h : Rt T rt) (h1 : ∀ b, rt b ∉ range C.dart) : Pcs T C rt (Empty.elim : Empty → TutteSide M) :=
  ⟨h, fun y => y.elim, h1, fun y => y.elim, fun y => y.elim⟩

/-- Everything except the bookkeeping of the slots. -/
theorem bridge_par {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'} (hC : DiskGeometry C) (hC' : DiskGeometry C')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (hr : Rt T rt) (hr' : Rt T' rt')
    (rC : ∀ b, rt b ∉ range C.dart) (rC' : ∀ b, rt' b ∉ range C'.dart) (rE : ∀ b, rt b ∉ range E.dart) (rE' : ∀ b, rt' b ∉ range E'.dart)
    (dj : Disjoint (range C.dart) (range E.dart)) (dj' : Disjoint (range C'.dart) (range E'.dart))
    (cv : ∀ a, T.dart a ∈ range C.dart ∨ T.dart a ∈ range E.dart ∨ ∃ b, T.dart a = rt b)
    (cv' : ∀ a, T'.dart a ∈ range C'.dart ∨ T'.dart a ∈ range E'.dart ∨ ∃ b, T'.dart a = rt' b)
    (sC : range C.dart ⊆ range T.dart) (sC' : range C'.dart ⊆ range T'.dart) (sE : range E.dart ⊆ range T.dart) (sE' : range E'.dart ⊆ range T'.dart)
    (slC : ∀ m < C.filling.1, ∀ s s', sd C m = some s → sd C' m = some s' → SP T T' l r s s')
    (slR : ∀ b, SP T T' l r (rt b) (rt' b))
    (out : ∀ {s s'}, SP T T' l r s s' → (∃ m < C.filling.1, sd C m = some s ∧ sd C' m = some s') ∨ (∃ b, s = rt b ∧ s' = rt' b) ∨ SP E E' l₁ r₁ s s')
    (inn : ∀ {s s'}, SP E E' l₁ r₁ s s' → SP T T' l r s s') :
    Par T E T' E' l r l₁ r₁ (SR C C' rt rt' (Empty.elim : Empty → TutteSide M) Empty.elim) := by
  have p := bridge_pcs hr rC
  have p' := bridge_pcs hr' rC'
  refine ⟨SR.right hC p, SR.left hC' p', ?_, SR.kind hC hC' p p', ?_, ?_, ?_, ?_, ?_, fun h => .inl (inn h), ?_, ?_, ?_, sE, sE'⟩
  · rintro s s' (h | ⟨b, rfl, rfl⟩ | ⟨y, -⟩)
    · exact .inl (h.flip hC hC')
    · exact .inr (.inl ⟨!b, hr.flip b, hr'.flip b⟩)
    · exact y.elim
  · intro t t' h
    rcases h.inl_cases p with h | ⟨y, -⟩
    · exact (h.flag hC hC' hb).1
    · exact y.elim
  · intro t t' h
    rcases h.inl_cases p with h | ⟨y, -⟩
    · exact .inl (h.flag hC hC' hb).2.1
    · exact y.elim
  · intro t t' h
    rcases h.inl_cases p with h | ⟨y, -⟩
    · exact .inl (.inl (h.flag hC hC' hb).2.2)
    · exact y.elim
  · rintro q q' (h | ⟨b, h1, h2⟩ | ⟨y, -⟩)
    · rcases h.base hC hC' hb with h | ⟨m, hm, h1, h2⟩
      · exact .inl (h.mono fun _ _ h => .inl h)
      · exact .inr (slC m hm _ _ h1 h2)
    · rw [h1, h2]; exact .inr (slR b)
    · exact y.elim
  · intro s s' h
    rcases out h with ⟨m, hm, h1, h2⟩ | h | h
    · obtain ⟨u, u', e1, e2, h3⟩ := RC.slot hf hm
      rw [h1] at e1; rw [h2] at e2; cases e1; cases e2
      exact .inl (.inl h3)
    · exact .inl (.inr (.inl h))
    · exact .inr h
  · rintro s s' (h | ⟨b, rfl, rfl⟩ | ⟨y, -⟩)
    · exact ⟨sC h.mem.1, sC' h.mem.2, disjoint_left.1 dj h.mem.1, disjoint_left.1 dj' h.mem.2⟩
    · exact ⟨hr.mem b, hr'.mem b, rE b, rE' b⟩
    · exact y.elim
  · rintro _ ⟨a, rfl⟩ h2
    rcases cv a with ⟨c, hc⟩ | h | ⟨b, h⟩
    · obtain ⟨s', hs⟩ := RC.total hf c
      exact ⟨s', hc ▸ .inl hs⟩
    · exact (h2 h).elim
    · exact ⟨_, .inr (.inl ⟨b, h, rfl⟩)⟩
  · rintro _ ⟨a, rfl⟩ h2
    rcases cv' a with ⟨c, hc⟩ | h | ⟨b, h⟩
    · obtain ⟨s', hs⟩ := RC.total' hf c
      exact ⟨s', hc ▸ .inl hs⟩
    · exact (h2 h).elim
    · exact ⟨_, .inr (.inl ⟨b, rfl, h⟩)⟩

theorem sd_eq {T : EmbeddedDisk M} {i : ℕ} {s s'} (h : sd T i = some s) (h' : sd T i = some s') : s = s' := Option.some.inj (h.symm.trans h')

theorem left_par {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'} (gC : DiskGeometry C) (gC' : DiskGeometry C')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (h : BridgeAt T C E rt) (h' : BridgeAt T' C' E' rt')
    (w : l + r < T.filling.1) (w' : l + r < T'.filling.1) (e1 : l₁ + C.filling.1 + 2 = l) (e2 : r₁ = r) :
    ∃ R, Par T E T' E' l r l₁ r₁ R := by
  have hd : C'.filling.1 = C.filling.1 := by rw [hf]
  have p := h.per
  have p' := h'.per
  have mid' := h'.mid
  have left' := h'.left
  have right' := h'.right
  rw [hd] at p' mid' left' right'
  refine ⟨_, bridge_par gC gC' hf hb h.root h'.root h.rtD h'.rtD h.rtE h'.rtE h.disj h'.disj h.cover h'.cover h.subD h'.subD
    h.subE h'.subE (fun m hm s s' h1 h2 => ?_) (fun b => ?_) ?_ ?_⟩
  · exact ⟨m+1, m+1, by omega, by omega, (h.left m hm).trans h1, (left' m hm).trans h2, .inl ⟨rfl, by omega⟩⟩
  · cases b
    · exact ⟨0, 0, by omega, by omega, h.root.zero, h'.root.zero, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨_, _, by omega, by omega, h.mid, mid', .inl ⟨rfl, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rcases Nat.lt_or_ge i (C.filling.1 + 2) with g | g
    · obtain rfl : i = i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inr (.inl ⟨false, sd_eq h1 h.root.zero, sd_eq h2 h'.root.zero⟩)
      · rcases Nat.lt_or_ge i (C.filling.1 + 1) with g1 | g1
        · have a1 := h.left (i-1) (by omega)
          have a2 := left' (i-1) (by omega)
          rw [show i - 1 + 1 = i by omega] at a1 a2
          exact .inl ⟨i-1, by omega, a1.symm.trans h1, a2.symm.trans h2⟩
        · obtain rfl : i = C.filling.1 + 1 := by omega
          exact .inr (.inl ⟨true, sd_eq h1 h.mid, sd_eq h2 mid'⟩)
    · have g' : C.filling.1 + 2 ≤ i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have a1 := h.right (i-(C.filling.1+2)) (by omega)
      have a2 := right' (i'-(C.filling.1+2)) (by omega)
      rw [show C.filling.1 + 2 + (i-(C.filling.1+2)) = i by omega] at a1
      rw [show C.filling.1 + 2 + (i'-(C.filling.1+2)) = i' by omega] at a2
      refine .inr (.inr ⟨_, _, by omega, by omega, a1.symm.trans h1, a2.symm.trans h2, ?_⟩)
      rcases h3 with h3 | ⟨j, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨j, by omega⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    refine ⟨_, _, by omega, by omega, (h.right i hi).trans h1, (right' i' hi').trans h2, ?_⟩
    rcases h3 with h3 | ⟨j, h3⟩
    · exact .inl (by omega)
    · exact .inr ⟨j, by omega⟩

theorem right_par {E₀ : EmbeddedDisk M} {E₀' : EmbeddedDisk M'} {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'}
    (gC : DiskGeometry C) (gC' : DiskGeometry C')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (h : BridgeAt T E₀ C rt) (h' : BridgeAt T' E₀' C' rt')
    (hr : EmbeddedReroot E₀ E (E.filling.1 - 1)) (hr' : EmbeddedReroot E₀' E' (E'.filling.1 - 1))
    (w : l + r < T.filling.1) (w' : l + r < T'.filling.1) (e1 : l₁ = l) (e2 : r₁ + C.filling.1 + 2 = r) :
    ∃ R, Par T E T' E' l r l₁ r₁ R := by
  have hd : C'.filling.1 = C.filling.1 := by rw [hf]
  have p := h.per
  have p' := h'.per
  have mid := h.mid
  have mid' := h'.mid
  have left := h.left
  have left' := h'.left
  have right := h.right
  have right' := h'.right
  obtain ⟨a1, a2, -, a3⟩ := reroot_sd hr
  obtain ⟨a1', a2', -, a3'⟩ := reroot_sd hr'
  rw [hd] at p' right'
  rw [← a2] at p mid left right a3
  rw [← a2'] at p' mid' left' right' a3'
  have key : ∀ {n : ℕ+} {M : ST1.Decorated n} {T E E₀ : EmbeddedDisk M}, (∀ m < E.filling.1, sd E m = sd E₀ ((m + (E.filling.1 - 1)) % E.filling.1)) →
      (∀ m < E.filling.1, sd T (m + 1) = sd E₀ m) → ∀ m < E.filling.1, sd E m = sd T (if m = 0 then E.filling.1 else m) := by
    intro n M T E E₀ h1 h2 m hm
    rw [h1 m hm]
    split_ifs with h0
    · subst h0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← h2 _ (by omega)]
      congr 1; omega
    · rw [show m + (E.filling.1 - 1) = (m - 1) + E.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ← h2 _ (by omega)]
      congr 1; omega
  have k := key a3 left
  have k' := key a3' left'
  refine ⟨_, bridge_par gC gC' hf hb h.root h'.root h.rtE h'.rtE (by rw [a1]; exact h.rtD) (by rw [a1']; exact h'.rtD)
    (by rw [a1]; exact h.disj.symm) (by rw [a1']; exact h'.disj.symm)
    (fun a => by rw [a1]; exact (h.cover a).elim (fun h => .inr (.inl h)) fun h => h.imp_right .inr)
    (fun a => by rw [a1']; exact (h'.cover a).elim (fun h => .inr (.inl h)) fun h => h.imp_right .inr) h.subE h'.subE
    (by rw [a1]; exact h.subD) (by rw [a1']; exact h'.subD) (fun m hm s s' h1 h2 => ?_) (fun b => ?_) ?_ ?_⟩
  · exact ⟨_, _, by omega, by omega, (right m hm).trans h1, (right' m hm).trans h2, .inr ⟨C.filling.1 - m, by omega⟩⟩
  · cases b
    · exact ⟨0, 0, by omega, by omega, h.root.zero, h'.root.zero, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨_, _, by omega, by omega, mid, mid', .inr ⟨C.filling.1 + 1, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl : i' = 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      exact .inr (.inl ⟨false, sd_eq h1 h.root.zero, sd_eq h2 h'.root.zero⟩)
    rcases Nat.lt_or_ge E.filling.1 i with g | g
    · have g' : E'.filling.1 < i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      obtain ⟨j, -, -, h3, h3'⟩ : ∃ j, 1 ≤ j ∧ j ≤ r ∧ i + j = T.filling.1 ∧ i' + j = T'.filling.1 := by
        rcases h3 with h3 | h3
        · omega
        · exact h3
      rcases Nat.lt_or_ge i (E.filling.1 + 2) with g1 | g1
      · obtain rfl : i = E.filling.1 + 1 := by omega
        obtain rfl : i' = E'.filling.1 + 1 := by omega
        exact .inr (.inl ⟨true, sd_eq h1 mid, sd_eq h2 mid'⟩)
      · have b1 := right (i-(E.filling.1+2)) (by omega)
        have b2 := right' (i'-(E'.filling.1+2)) (by omega)
        rw [show E.filling.1 + 2 + (i-(E.filling.1+2)) = i by omega] at b1
        rw [show E'.filling.1 + 2 + (i'-(E'.filling.1+2)) = i' by omega,
          show i'-(E'.filling.1+2) = i-(E.filling.1+2) by omega] at b2
        exact .inl ⟨_, by omega, b1.symm.trans h1, b2.symm.trans h2⟩
    · have g' : i' ≤ E'.filling.1 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have g0 : 0 < i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      by_cases c : ∃ j, 1 ≤ j ∧ j ≤ r ∧ i + j = T.filling.1 ∧ i' + j = T'.filling.1
      · obtain ⟨j, c1, c2, c3, c4⟩ := c
        by_cases c5 : i = E.filling.1
        · refine .inr (.inr ⟨0, 0, by omega, by omega, ?_, ?_, .inl ⟨rfl, by omega⟩⟩)
          · rw [k 0 (by omega), ite_eq_left rfl, ← c5]; exact h1
          · rw [k' 0 (by omega), ite_eq_left rfl, show E'.filling.1 = i' by omega]; exact h2
        · refine .inr (.inr ⟨i, i', by omega, by omega, ?_, ?_, .inr ⟨j - (C.filling.1 + 2), by omega⟩⟩)
          · rw [k i (by omega), ite_eq_right (by omega)]; exact h1
          · rw [k' i' (by omega), ite_eq_right (by omega)]; exact h2
      · rcases h3 with ⟨rfl, h3⟩ | h3
        · refine .inr (.inr ⟨i, i, by omega, by omega, ?_, ?_, .inl ⟨rfl, by omega⟩⟩)
          · rw [k i (by omega), ite_eq_right (by omega)]; exact h1
          · rw [k' i (by omega), ite_eq_right (by omega)]; exact h2
        · exact (c h3).elim
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rw [k i hi] at h1
    rw [k' i' hi'] at h2
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl : i' = 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      rw [ite_eq_left rfl] at h1 h2
      exact ⟨_, _, by omega, by omega, h1, h2, .inr ⟨C.filling.1 + 2, by omega⟩⟩
    · have g0 : i' ≠ 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      rw [ite_eq_right (by omega)] at h1 h2
      refine ⟨_, _, by omega, by omega, h1, h2, ?_⟩
      rcases h3 with h3 | ⟨j, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨j + (C.filling.1 + 2), by omega⟩

end Bridge

end CriticalFK.P1492
