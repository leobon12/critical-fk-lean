import CriticalFK.P2052Front
import CriticalFK.P2129

/-! P2052: one scene. `once_of`: labels are used up once, slot 0 is the active slot, few root bases. `order_of`: neighbouring slots are neighbours on the frontier. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2052
open I01 S03 P1856 P2051 P2129 P2045 P872
open P865 (request_eq isRing)
open S08 (SlotFrame)

/-! ### Cyclic lists -/
/-- w follows v in the cyclic list l. -/
def Cyc (l : List ℕ) (v w : ℕ) : Prop := ∃ i, l[i]? = some v ∧ l[(i+1) % l.length]? = some w

theorem cyc_rotate {l : List ℕ} {r v w} (h : Cyc (l.rotate r) v w) : Cyc l v w := by
  obtain ⟨i, h1, h2⟩ := h
  have a1 := (List.getElem?_eq_some_iff.1 h1).1
  have a2 := (List.getElem?_eq_some_iff.1 h2).1
  rw [List.length_rotate] at a1 a2 h2
  rw [List.getElem?_rotate a1] at h1
  rw [List.getElem?_rotate a2] at h2
  refine ⟨_, h1, ?_⟩
  rw [← h2, Nat.mod_add_mod, Nat.mod_add_mod, show i + r + 1 = i + 1 + r by omega]

theorem place_eq {l : List ℕ} (h : l.Nodup) {i j v : ℕ} (h1 : l[i]? = some v) (h2 : l[j]? = some v) : i = j := P2129.same_place h h1 h2

theorem cyc_right {l : List ℕ} (h : l.Nodup) {v w w'} (h1 : Cyc l v w) (h2 : Cyc l v w') : w = w' := by
  obtain ⟨i, a1, a2⟩ := h1
  obtain ⟨j, b1, b2⟩ := h2
  obtain rfl := place_eq h a1 b1
  exact Option.some.inj (a2.symm.trans b2)

theorem cyc_left {l : List ℕ} (h : l.Nodup) {v v' w} (h1 : Cyc l v w) (h2 : Cyc l v' w) : v = v' := by
  obtain ⟨i, a1, a2⟩ := h1
  obtain ⟨j, b1, b2⟩ := h2
  have hi := (List.getElem?_eq_some_iff.1 a1).1
  have hj := (List.getElem?_eq_some_iff.1 b1).1
  have e := place_eq h a2 b2
  have : i = j := by
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h3 | h3 <;> rcases (Nat.succ_le_of_lt hj).eq_or_lt with h4 | h4
    · omega
    · rw [show i + 1 = l.length from h3, Nat.mod_self, Nat.mod_eq_of_lt h4] at e; omega
    · rw [show j + 1 = l.length from h4, Nat.mod_self, Nat.mod_eq_of_lt h3] at e; omega
    · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at e; omega
  subst this
  exact Option.some.inj (a1.symm.trans b1)

theorem cyc_step {l : List ℕ} {i v w} (h1 : l[i]? = some v) (h2 : l[i+1]? = some w) : Cyc l v w :=
  ⟨i, h1, by rw [Nat.mod_eq_of_lt (List.getElem?_eq_some_iff.1 h2).1]; exact h2⟩

theorem Cyc.mem {l : List ℕ} {v w} (h : Cyc l v w) : v ∈ l := by obtain ⟨i, h, -⟩ := h; exact List.mem_of_getElem? h
theorem Cyc.mem' {l : List ℕ} {v w} (h : Cyc l v w) : w ∈ l := by obtain ⟨i, -, h⟩ := h; exact List.mem_of_getElem? h

section scene
variable {S : Scene}

/-! ### The frontier -/
/-- On the frontier, in the direction d, from the slot n to the slot n+1. -/
def dir (sweep : Bool) (y : ℕ) (up : Bool) : Bool := if sweep && decide (y ≠ 0) then !up else up

theorem reroot_boundary {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i : ℕ) : ∃ r, (D.rerootAt i).boundary = D.boundary.rotate r := by
  by_cases h : i < D.filling.1
  · obtain ⟨E, r, e1, e2⟩ := P1291.rerootAt_root D h
    exact ⟨i, by rw [e1, P656.atRoot_boundary _ e2]⟩
  · rcases Nat.eq_zero_or_pos D.filling.1 with h0 | h0
    · have h1 : (D.rerootAt i).filling.1 = D.filling.1 := by unfold EmbeddedDisk.rerootAt; split <;> rfl
      refine ⟨0, ?_⟩
      rw [List.rotate_zero, List.eq_nil_of_length_eq_zero (by rw [P656.boundary_length, h1, h0] : (D.rerootAt i).boundary.length = 0),
        List.eq_nil_of_length_eq_zero (by rw [P656.boundary_length, h0] : D.boundary.length = 0)]
    · obtain ⟨E, r, e1, e2⟩ := P1291.rerootAt_root D (i := i % D.filling.1) (Nat.mod_lt _ h0)
      have h2 : D.rerootAt i = D.rerootAt (i % D.filling.1) := by
        have h3 : boundaryDart D.filling.2 (i % D.filling.1) = boundaryDart D.filling.2 i := P160.boundary_mod ..
        let g : Option (DiskDart D.filling.2) → EmbeddedDisk M := fun u =>
          if h : ∃ (E : S03.Disk D.filling.1) (e : S03.DiskDart E ≃ S03.DiskDart D.filling.2), ∃ r, u = some r ∧
            (∀ a, e (S03.diskFlip E a) = S03.diskFlip D.filling.2 (e a)) ∧ (∀ a, e (S03.diskNext E a) = S03.diskNext D.filling.2 (e a)) ∧
            (∀ a, S03.diskCrossed E a ↔ S03.diskCrossed D.filling.2 (e a)) ∧ ∀ j < D.filling.1, (S03.boundaryDart E j).map e = some ((S03.diskNext D.filling.2)^[j] r)
          then ⟨⟨D.filling.1,h.choose⟩, D.dart ∘ h.choose_spec.choose, D.anchor, D.blue⟩ else D
        change g _ = g _
        rw [h3]
      exact ⟨_, by rw [h2, e1, P656.atRoot_boundary _ e2]⟩

/-- One step along the slots of a piece is one step along its frontier. -/
theorem slot_step (hF : S.Fit) {k y n v v'} (h : Slot S k y n v) (h' : Slot S k y (n+1) v') : (front S k).Nodup ∧ Beside S k (dir (isSweep S k) y true) v v' := by
  obtain ⟨i, r, H, ⟨a, c, d, rfl⟩ | ⟨a, c, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    have hf : front S k = z.disk.boundary := by
      unfold front; rw [H.piece, Option.bind_some, request_eq]
      have : (pc S i (.sweep a c d)).before = some z := W.before
      simp only [this, Option.map_some, Option.getD_some]
    have hs : isSweep S k = true := by unfold isSweep; rw [H.req]
    refine ⟨hf ▸ P656.boundary_nodup _ (W.alive.valid W.before).1, ?_⟩
    rw [H.slot_sweep, W.inp] at h h'
    obtain ⟨q, hr⟩ := (W.alive.valid W.before).2.2
    rw [P656.slots_reverse] at hr
    have h1 := List.mem_zipIdx_iff_getElem?.1 h.2.1
    have h2 := List.mem_zipIdx_iff_getElem?.1 h'.2.1
    dsimp only at h1 h2
    rw [hs]
    rcases h.1 with rfl | rfl
    · simp only [P1793.sd, ite_true, SlotFrame.sideList] at h1 h2
      have key : ∀ {j v}, (z.frame.active :: z.frame.left.reverse)[j]? = some v → (z.disk.boundary.rotate q)[z.frame.right.length + j]? = some v := fun {j v} hj => by
        have hj' := (List.getElem?_eq_some_iff.1 hj).1
        rw [← hr, show z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target] =
          z.frame.right ++ ((z.frame.active :: z.frame.left.reverse) ++ [z.frame.target]) by simp,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj']
        exact hj
      have k2 := key h2
      rw [← Nat.add_assoc] at k2
      have := cyc_rotate (cyc_step (key h1) k2)
      rw [← hf] at this
      change Cyc _ _ _ at this; simpa [dir, Beside, Follows, Cyc] using this
    · simp only [P1793.sd, one_ne_zero, ite_false, SlotFrame.sideList] at h1 h2
      have key : ∀ {j v}, (z.frame.active :: z.frame.right.reverse)[j]? = some v → j ≤ z.frame.right.length ∧
          (z.disk.boundary.rotate q)[z.frame.right.length - j]? = some v := fun {j v} hj => by
        have hj' := (List.getElem?_eq_some_iff.1 hj).1
        rw [List.length_cons, List.length_reverse] at hj'
        refine ⟨by omega, ?_⟩
        rw [← hr, show z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target] =
          (z.frame.right ++ [z.frame.active]) ++ (z.frame.left.reverse ++ [z.frame.target]) by simp,
          List.getElem?_append_left (by simp), ← hj, show z.frame.active :: z.frame.right.reverse = (z.frame.right ++ [z.frame.active]).reverse by simp,
          List.getElem?_reverse (by simpa using hj')]
        congr 1; simp
      obtain ⟨a1, a2⟩ := key h2
      have a3 := (key h1).2
      rw [show z.frame.right.length - n = z.frame.right.length - (n+1) + 1 by omega] at a3
      have := cyc_rotate (cyc_step a2 a3)
      rw [← hf] at this
      change Cyc _ _ _ at this; simpa [dir, Beside, Follows, Cyc] using this
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    obtain ⟨z, hz, hD'⟩ := Option.map_eq_some_iff.1 hD
    have hz' : mosaicState S.real.sample a (pc S i (.terminal a c)).last = some z := hz
    have hf : front S k = z.disk.boundary := by
      unfold front; rw [H.piece, Option.bind_some, request_eq]
      simp only [hz, Option.map_some, Option.getD_some]
    have hs : isSweep S k = false := by unfold isSweep; rw [H.req]
    obtain ⟨q, hq⟩ : ∃ q, D.boundary = z.disk.boundary.rotate q := by
      split_ifs at hD' with h0
      · exact ⟨0, by rw [List.rotate_zero, hD']⟩
      · rw [← hD']; exact reroot_boundary _ _
    refine ⟨hf ▸ P656.boundary_nodup _ (P1118.state_fit hz').injective, ?_⟩
    rw [H.slot_term hD, hq] at h h'
    have := cyc_rotate (cyc_step h.2 h'.2)
    rw [← hf] at this
    rw [hs]; change Cyc _ _ _ at this; simpa [dir, Beside, Follows, Cyc] using this

theorem order_of (hF : S.Fit) : Order dir S := by
  intro k y n n' v v' h ⟨w, hw⟩ hn
  rcases hn with rfl | rfl
  · obtain ⟨h1, h2⟩ := slot_step hF h hw
    rw [show decide (n < n + 1) = true by simp]
    generalize dir (isSweep S k) y true = d at h2 ⊢
    cases d
    · have h2 : Cyc (front S k) w v := h2
      exact ⟨h2.mem', fun h' => by obtain rfl := slot_one hF _ _ _ _ _ hw h'; exact h2, fun h' => by obtain rfl := cyc_left h1 h2 h'; exact hw⟩
    · have h2 : Cyc (front S k) v w := h2
      exact ⟨h2.mem, fun h' => by obtain rfl := slot_one hF _ _ _ _ _ hw h'; exact h2, fun h' => by obtain rfl := cyc_right h1 h2 h'; exact hw⟩
  · obtain ⟨h1, h2⟩ := slot_step hF hw h
    rw [show dir (isSweep S k) y (decide (n' + 1 < n')) = !dir (isSweep S k) y true by unfold dir; split_ifs <;> simp]
    generalize dir (isSweep S k) y true = d at h2 ⊢
    cases d
    · have h2 : Cyc (front S k) v w := h2
      exact ⟨h2.mem, fun h' => by obtain rfl := slot_one hF _ _ _ _ _ hw h'; exact h2, fun h' => by obtain rfl := cyc_right h1 h2 h'; exact hw⟩
    · have h2 : Cyc (front S k) w v := h2
      exact ⟨h2.mem', fun h' => by obtain rfl := slot_one hF _ _ _ _ _ hw h'; exact h2, fun h' => by obtain rfl := cyc_left h1 h2 h'; exact hw⟩

/-! ### Labels are used up once -/
theorem used_once (hF : S.Fit) (hL : AllLive S) {k y n k' y' n' v} (h : Slot S k y n v) (h' : Slot S k' y' n' v) : k = k' ∧ n = n' ∧ (y = y' ∨ n = 0) := by
  obtain ⟨t, rfl⟩ := slot_base hF _ _ _ _ h
  obtain ⟨i, r, H, hr⟩ := num_of_slot h
  obtain ⟨i', r', H', hr'⟩ := num_of_slot h'
  have hk : k = k' := by
    by_contra hne
    obtain ⟨c, u, hc, hu⟩ := hL _ _ _ _ h
    obtain ⟨c', u', hc', hu'⟩ := hL _ _ _ _ h'
    have h6 := (cons_meet hF H H' hne ((H.place u).1 ⟨c, hc, hu⟩) ((H'.place u').1 ⟨c', hc', hu'⟩) ((H.slot_iff hF hr t).1 ⟨_, _, h⟩).1 ((H'.slot_iff hF hr' t).1 ⟨_, _, h'⟩).1).1
    rcases hr with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [isRing] at h6
  subst hk
  refine ⟨rfl, ?_⟩
  rcases hr with ⟨a, c, d, rfl⟩ | ⟨a, c, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    rw [H.slot_sweep, W.inp] at h h'
    have hV := (W.alive.valid W.before).2.1
    by_cases hy : y = y'
    · subst hy; exact ⟨(listed_side hV _).inj h.2.1 h'.2.1, .inl rfl⟩
    · rcases P1649.mem_sideLabels.1 h.2.1 with ⟨h1, h2⟩ | ⟨g, -, h2⟩ <;> rcases P1649.mem_sideLabels.1 h'.2.1 with ⟨h3, h4⟩ | ⟨g', -, h4⟩
      · exact ⟨h1.trans h3.symm, .inr h1⟩
      · exact absurd h2 (P1649.active_side hV h4)
      · exact absurd h4 (P1649.active_side hV h2)
      · exfalso
        have hN := hV
        simp only [SlotFrame.Valid, SlotFrame.slots, List.nodup_cons, List.nodup_append] at hN
        have key : ∀ u ∈ z.frame.left, u ∈ z.frame.right → False := fun u h1 h2 => hN.2.2.2 u (List.mem_append_left _ h1) u (List.mem_reverse.2 h2) rfl
        have m1 := List.mem_of_getElem? h2
        have m2 := List.mem_of_getElem? h4
        rcases h.1 with rfl | rfl <;> rcases h'.1 with rfl | rfl
        · exact hy rfl
        · exact key _ (by simpa [P1793.sd, SlotFrame.sideList] using m1) (by simpa [P1793.sd, SlotFrame.sideList] using m2)
        · exact key _ (by simpa [P1793.sd, SlotFrame.sideList] using m2) (by simpa [P1793.sd, SlotFrame.sideList] using m1)
        · exact hy rfl
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    rw [H.slot_term hD] at h h'
    exact ⟨place_eq (P656.boundary_nodup _ f.injective) h.2 h'.2, .inl (h.1.trans h'.1.symm)⟩

theorem zero_one (hF : S.Fit) {k y y' v v'} (h : Slot S k y 0 v) (h' : Slot S k y' 0 v') : v = v' := by
  obtain ⟨i, r, H, ⟨a, c, d, rfl⟩ | ⟨a, c, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    rw [H.slot_sweep, W.inp] at h h'
    have key : ∀ {s v}, (v,0) ∈ sideLabels z.frame s → v = z.frame.active := fun {s v} hv => by
      have := List.mem_zipIdx_iff_getElem?.1 hv
      simpa using this.symm
    exact (key h.2.1).trans (key h'.2.1).symm
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    rw [H.slot_term hD] at h h'
    exact Option.some.inj (h.2.symm.trans h'.2)

/-! ### Root bases -/
/-- A base on a rim which is not open is the root base of its ring. Two such places in one half of one piece are equal. -/
theorem root_place (hF : S.Fit) {k n n' : ℕ} {c : Bool} (h : (∃ y p, Rim S (k,n,c) y p) ∧ ¬ ∃ y p, Open S (k,n,c) y p)
    (h' : (∃ y p, Rim S (k,n',c) y p) ∧ ¬ ∃ y p, Open S (k,n',c) y p) : n = n' := by
  obtain ⟨⟨y, p, t, ht, hp⟩, hO⟩ := h
  obtain ⟨⟨y', p', t', ht', hp'⟩, hO'⟩ := h'
  obtain ⟨i, r, H, g⟩ := num_of_flag ht
  obtain ⟨i', r', H', g'⟩ := num_of_flag ht'
  obtain rfl : i = i' := Option.some.inj (H.1.symm.trans H'.1)
  obtain rfl : r = r' := Option.some.inj (H.2.symm.trans H'.2)
  have hr : isRing r = true := by
    by_contra hr
    refine hO ⟨y, p, t, ht, ?_⟩
    rw [H.rim, request_eq] at hp
    rw [H.ports, ite_eq_left rfl]
    cases r <;> first | exact hp | simp [isRing] at hr
  obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF hr
  obtain ⟨ρ, hρ⟩ := root_once L.valid L.face
  have off : ∀ {u}, Side (P1856.rawSides (pc S i r)) u → bs S.map u ∈ Cs S i r → sideNumber (bs S.map u) = ρ := fun {u} g hu => by
    obtain ⟨j, b, rfl, -⟩ := (L.side u).1 g
    obtain ⟨e'', h3, h4, h5⟩ := (ring_cons hr).1 hu
    cases L.trace.symm.trans h3
    obtain ⟨-, h6⟩ := (at_iff L.trace).1 h4
    refine hρ j _ (L.ringed.label j b) (fun h => ?_) fun h => ?_
    · obtain ⟨d, -, h7⟩ := P1312.mem_boundary.1 h
      exact h5 ⟨d, P656.sideNumber_injective h7⟩
    · obtain ⟨d, -, h7⟩ := P1312.mem_boundary.1 h
      exact h6 ⟨d, P656.sideNumber_injective h7⟩
  have q := off g (by_contra fun h => hO ((L.made H hr g h).imp fun y h => h.imp fun p h => ⟨t, ht, h⟩))
  have q' := off g' (by_contra fun h => hO' ((L.made H' hr g' h).imp fun y h => h.imp fun p h => ⟨t', ht', h⟩))
  have e1 : bs S.map t = bs S.map t' := P656.sideNumber_injective (q.trans q'.symm)
  -- the listed flags
  have listed : ∀ {m t}, S.flag (k,m,c) = some t → ∃ u, (P1856.rawSides (pc S i r))[m]? = some (.inl u) ∧ bs S.map u = bs S.map t := fun {m t} h => by
    obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    rw [show S.piece (k,m,c).1 = _ from H.piece, Option.bind_some, P874.crossed_some h4] at h3
    refine ⟨u, h3, ?_⟩
    rw [← h2]
    cases c
    · rfl
    · exact congrArg Sum.inr (P70.triangleOf_seam S.map u).symm
  obtain ⟨u, a1, a2⟩ := listed ht
  obtain ⟨u', a1', a2'⟩ := listed ht'
  have inj : ∀ {u u'}, (.inl u : TutteSide S.map) ∈ P1856.rawSides (pc S i r) → .inl u' ∈ P1856.rawSides (pc S i r) → bs S.map u = bs S.map u' → u = u' := fun {u u'} b1 b2 b3 => by
    have hlist : ∀ {u}, (.inl u : TutteSide S.map) ∈ P1856.rawSides (pc S i r) → ∃ j, (facePanel S.real.sample.2.1 z e).flag j = some u := fun {u} b => by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr
      all_goals
        simp only [P1856.rawSides, MosaicPiece.sides, request_eq] at b
        rw [L.panel] at b
        obtain ⟨u', g1, h3⟩ := List.mem_map.1 b
        obtain rfl := Sum.inl.inj h3
        obtain ⟨j, -, h4⟩ := List.mem_filterMap.1 g1
        exact ⟨j, h4⟩
    obtain ⟨j, hj⟩ := hlist b1
    obtain ⟨j', hj'⟩ := hlist b2
    obtain ⟨b, hb⟩ := L.ringed.flag j
    obtain ⟨b', hb'⟩ := L.ringed.flag j'
    have c1 := Option.some.inj (hj.symm.trans hb)
    have c2 := Option.some.inj (hj'.symm.trans hb')
    obtain ⟨d, hd⟩ := L.ringed.twin (j := j) (b := b) (t := u') (by rw [← c1]; exact P872.triangle_pair (Sum.inr.inj b3))
    obtain ⟨rfl, -⟩ := L.ringed.inj _ _ _ _ (hd.symm.trans c2)
    exact Option.some.inj (hj.symm.trans hj')
  obtain rfl := inj (List.mem_of_getElem? a1) (List.mem_of_getElem? a1') (a2.trans (e1.trans a2'.symm))
  exact H.sides_once hF a1 a1'

theorem once_of (hF : S.Fit) (hL : AllLive S) : Once S := by
  refine ⟨fun k y n k' y' n' v h h' => used_once hF hL h h', fun k y y' v v' h h' => zero_one hF h h', ?_⟩
  let F : Finset (ℕ × Bool) := Finset.range (group S).length ×ˢ Finset.univ
  have hF' : (↑F : Set (ℕ × Bool)).encard = 2 * (group S).length := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]; push_cast; rfl
  rw [← hF']
  refine Set.encard_le_encard_of_injOn (f := fun a : Spot => (a.1,a.2.2)) ?_ ?_
  · rintro ⟨k, n, c⟩ ⟨⟨y, p, t, ht, -⟩, -⟩
    obtain ⟨i, r, H, -⟩ := num_of_flag ht
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 H.1).1, Finset.mem_univ _⟩)
  · rintro ⟨k, n, c⟩ h ⟨k', n', c'⟩ h' he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain rfl := root_place hF h h'
    rfl

/-! ### Facts of one scene (`P2051.Gap3` for scenes in which every piece with slots has a triangle) -/
theorem held_live (hF : S.Fit) (hL : AllLive S) : Held S := by
  have h := held_of hF
  refine ⟨h.apart, h.seen, ?_, h.rim⟩
  first
  | exact fun Z hZ k y n t hs => h.openSlot Z hZ k y n t hs (hL _ _ _ _ hs)
  | exact h.openSlot

theorem facts_held : ∃ N : ℕ → ℕ, ∀ S : Scene, S.Fit → AllLive S → Facts S (N S.data.1) ∧ Held S :=
  ⟨fun d => 8 * many d + 2, fun _ hF hL => ⟨facts_of hF, held_live hF hL⟩⟩

theorem live_rigid {S' : Scene} {N : ℕ → ℕ} (h : ∀ k, LocalRigid S S' (N k) k) (hL : AllLive S) : AllLive S' := by
  intro k y n v hv
  obtain ⟨w, hw⟩ := ((h k).slots y n).2 ⟨_, hv⟩
  obtain ⟨⟨k', m, b⟩, u, rfl, h2⟩ := hL _ _ _ _ hw
  have h3 := (h k').shape m b
  rw [h2, Option.map_some] at h3
  obtain ⟨u', h4, -⟩ := Option.map_eq_some_iff.1 h3.symm
  exact ⟨(k',m,b), u', rfl, h4⟩
end scene

/-- **One scene.** -/
theorem order_once : ∃ d : Bool → ℕ → Bool → Bool, ∀ S : Scene, S.Fit → AllLive S → Order d S ∧ Once S :=
  ⟨dir, fun _ hF hL => ⟨order_of hF, once_of hF hL⟩⟩
end CriticalFK.P2052
