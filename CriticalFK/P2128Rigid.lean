import CriticalFK.P2128Sweep
import CriticalFK.P2051Join

/-! P2128: `P2051.LocalRigid` for any reading f of the flags (`Rigid`), and its proof for two sweeps with the same word (`rigid_sweep`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P1856 P2051

section defs
variable (S S' : Scene) (f : Spot → Option (Fl S)) (f' : Spot → Option (Fl S'))

def RimF (a : Spot) (y p : ℕ) : Prop := ∃ t, f a = some t ∧ (label S t,p) ∈ rim S a.1 y
def OpF (t : Fl S) : Prop := ∃ a y p, f a = some t ∧ ∃ t, f a = some t ∧ (label S t,p) ∈ port S a.1 true y
def BehindF (c : Spot) (k y n : ℕ) : Prop := c.1 = k ∧ ∃ t, f c = some t ∧ P2051.Slot S k y n (label S (opp S t))
def ToF (a : Spot) (i : Fin 3) (c : Spot) : Prop := ∃ t, f a = some t ∧ f c = some (ST1.across S.map.1.val i t)

/-- `P2051.LocalRigid` with the readings f and f'. -/
structure Rigid (N k : ℕ) : Prop where
  shape : ∀ n b, (f (k,n,b)).map (fun t => (t.2,side S t)) = (f' (k,n,b)).map fun t => (t.2,side S' t)
  same : ∀ n b n' b', f (k,n,b) = f (k,n',b') ↔ f' (k,n,b) = f' (k,n',b')
  rim : ∀ n b y p, RimF S f (k,n,b) y p ↔ RimF S' f' (k,n,b) y p
  slots : ∀ y n, (∃ v, P2051.Slot S k y n v) ↔ ∃ v, P2051.Slot S' k y n v
  back : ∀ n b y m, BehindF S f (k,n,b) k y m ↔ BehindF S' f' (k,n,b) k y m
  glue : ∀ y n y' n', Glued S k y n y' n' ↔ Glued S' k y n y' n'
  inner : ∃ E : Set Spot, E.encard ≤ N ∧ ∀ a ∉ E, a.1 = k → ∀ c, c.1 = k → ∀ i,
    (∀ t, f a = some t → i = side S t → ¬ OpF S f t ∧ ¬ OpF S f (opp S t)) → (ToF S f a i c ↔ ToF S' f' a i c)

theorem rigid_iff {N k : ℕ} : LocalRigid S S' N k ↔ Rigid S S' S.flag S'.flag N k :=
  ⟨fun H => ⟨H.shape, H.same, H.rim, H.slots, H.back, H.glue, H.inner⟩, fun H => ⟨H.shape, H.same, H.rim, H.slots, H.back, H.glue, H.inner⟩⟩
end defs

section list
variable {S S' : Scene} {f : Spot → Option (Fl S)} {f' : Spot → Option (Fl S')} {k : ℕ} {L : List (TutteSide S.map)} {L' : List (TutteSide S'.map)}

theorem lab (t : Fl S) : label S t = lb (bs S.map t) := rfl
theorem opp_op (t : Fl S) : opp S t = op S.map t := by
  unfold opp op side; rfl
theorem fits_side {t : Fl S} {t' : Fl S'} (h : Fits S.map S'.map t t') : side S t = side S' t' := by
  unfold side; simp only [h.2]

theorem list_shape (P : Pair L L') (hf : ∀ n b, f (k,n,b) = fl L n b) (hf' : ∀ n b, f' (k,n,b) = fl L' n b) (n b) :
    (f (k,n,b)).map (fun t => (t.2,side S t)) = (f' (k,n,b)).map fun t => (t.2,side S' t) := by
  rw [hf, hf']
  have := P.rel n b
  revert this
  generalize fl L n b = o
  generalize fl L' n b = o'
  rintro (h | _)
  · rw [Option.map_some, Option.map_some, h.1, fits_side h]
  · rfl

theorem pair_none (P : Pair L L') {n b} : fl L n b = none ↔ fl L' n b = none := by
  have := P.rel n b
  revert this
  generalize fl L n b = o
  generalize fl L' n b = o'
  rintro (h | _) <;> simp

theorem list_same (P : Pair L L') (hf : ∀ n b, f (k,n,b) = fl L n b) (hf' : ∀ n b, f' (k,n,b) = fl L' n b) (n b n' b') :
    f (k,n,b) = f (k,n',b') ↔ f' (k,n,b) = f' (k,n',b') := by
  rw [hf, hf, hf', hf']
  by_cases h : (fl L n b).isSome
  · exact P.inj n b n' b' h
  · rw [Option.not_isSome_iff_eq_none] at h
    rw [h, (pair_none P).1 h, eq_comm, @eq_comm _ none]
    exact pair_none P

/-- A neighbour over the side i, when the pairs go over this side. -/
theorem list_to (P : Pair L L') {i : Fin 3} {t : Fl S} {t' : Fl S'} (_ : Tw L L' t t')
    (hi : ∀ u u', Tw L L' u u' → (u = ST1.across S.map.1.val i t ↔ u' = ST1.across S'.map.1.val i t')) (n b) :
    fl L n b = some (ST1.across S.map.1.val i t) ↔ fl L' n b = some (ST1.across S'.map.1.val i t') := by
  constructor
  · intro h1
    obtain ⟨u', h2, -⟩ := P.right h1
    rw [h2, (hi _ u' ⟨n, b, h1, h2⟩).1 rfl]
  · intro h1
    obtain ⟨u, h2, -⟩ := P.left h1
    rw [h2, (hi u _ ⟨n, b, h2, h1⟩).2 rfl]

/-- The seam goes to the seam. -/
theorem to_seam (P : Pair L L') {t : Fl S} {t' : Fl S'} (h : Tw L L' t t') {u : Fl S} {u' : Fl S'} (hu : Tw L L' u u') : u = S03.seam S.map t ↔ u' = S03.seam S'.map t' :=
  ⟨fun e => by subst e; exact P.fun_right hu h.seam, fun e => by subst e; exact P.fun_left hu h.seam⟩
end list

/-! ### The sweep -/
section sweep
variable {S S' : Scene} {f : Spot → Option (Fl S)} {f' : Spot → Option (Fl S')} {k : ℕ}

/-- What is known of the piece number k: it is a sweep with these states and sides. -/
structure Swept (S : Scene) (f : Spot → Option (Fl S)) (k : ℕ) (z w : PeelState S.map) (L : List (TutteSide S.map)) : Prop where
  flag : ∀ n b, f (k,n,b) = fl L n b
  slot : ∀ y n v, P2051.Slot S k y n v ↔ ∃ s : F14.Side, y = (if s = .left then 0 else 1) ∧ (stk z.frame s)[n]? = some v ∧ v ∉ w.disk.boundary
  rims : ∀ y n v, (v,n) ∈ P2051.rim S k y ↔ ∃ s : F14.Side, y = (if s = .left then 0 else 1) ∧ (stk w.frame s)[n]? = some v ∧ v ∉ z.disk.boundary
  ports : ∀ y e, e ∈ P2051.rim S k y → e ∈ P2051.port S k true y

variable {z w : PeelState S.map} {z' w' : PeelState S'.map} {L : List (TutteSide S.map)} {L' : List (TutteSide S'.map)}

theorem slot_label (R : Res z z' w w' L L') {s : F14.Side} {n v : ℕ} (h : (stk z.frame s)[n]? = some v) : ∃ t : Fl S, v = lb (bs S.map t) := by
  obtain ⟨a, ha, h1⟩ := R.good.1.dart (R.good.1.stk_mem h)
  rcases hd : z.disk.dart a with t | q
  · exact absurd ((R.good.1.loc.cross a).2 ⟨t, hd⟩) ha.uncrossed
  · obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    exact ⟨t, by rw [← h1, hd]; rfl⟩

theorem off_rim (R : Res z z' w w' L L') {t} (ht : t ∈ Fg L) : lb (bs S.map t) ∉ z.disk.boundary := fun h => by
  obtain ⟨a, ha, h2⟩ := R.good.1.dart h
  exact slot_off R.good.1.loc R.good.1.valid.1 ha (lb_inj h2) (R.sub t ht)

theorem sweep_rim (H : Swept S f k z w L) (H' : Swept S' f' k z' w' L') (R : Res z z' w w' L L') {n b y p} (h : RimF S f (k,n,b) y p) (hoff : ∀ t' ∈ Fg L', lb (bs S'.map t') ∉ z'.disk.boundary) :
    RimF S' f' (k,n,b) y p := by
  obtain ⟨t, h1, h2⟩ := h
  rw [H.flag] at h1
  obtain ⟨t', h3, -⟩ := R.pair.right h1
  have T : Tw L L' t t' := ⟨n, b, h1, h3⟩
  obtain ⟨s, h4, h5, -⟩ := (H.rims _ _ _).1 h2
  exact ⟨t', by rw [H'.flag]; exact h3, (H'.rims _ _ _).2 ⟨s, h4, ((R.track _ _ (.inr ⟨t, t', T, rfl, rfl⟩)).1 s p).1 h5, hoff t' T.right⟩⟩

theorem sweep_slots (H : Swept S f k z w L) (H' : Swept S' f' k z' w' L') (R : Res z z' w w' L L') {y n} (h : ∃ v, P2051.Slot S k y n v) : ∃ v, P2051.Slot S' k y n v := by
  obtain ⟨v, h⟩ := h
  obtain ⟨s, h1, h2, h3⟩ := (H.slot _ _ _).1 h
  obtain ⟨u, h4, h5⟩ := (R.dead s n).1 ⟨v, h2, h3⟩
  exact ⟨u, (H'.slot _ _ _).2 ⟨s, h1, h4, h5⟩⟩

theorem sweep_back (H : Swept S f k z w L) (H' : Swept S' f' k z' w' L') (R : Res z z' w w' L L') (R' : Res z' z w' w L' L) {n b y p} (h : BehindF S f (k,n,b) k y p) :
    BehindF S' f' (k,n,b) k y p := by
  obtain ⟨-, t, h1, h2⟩ := h
  rw [H.flag] at h1
  obtain ⟨t', h3, -⟩ := R.pair.right h1
  have T : Tw L L' t t' := ⟨n, b, h1, h3⟩
  obtain ⟨s, h4, h5, h6⟩ := (H.slot _ _ _).1 h2
  obtain ⟨u, h7, h8⟩ := (R.dead s p).1 ⟨_, h5, h6⟩
  obtain ⟨d', rfl⟩ := slot_label R' h7
  rw [lab, opp_op] at h5 h6
  have h9 := (R.turn _ (bs S'.map d') _ _ (.inl ⟨s, p, h5, h7⟩) (.inr ⟨t, t', T, rfl, rfl⟩) (.inl h6)).1 (by rw [← flip_bs, P70.tutteFlip_involutive])
  refine ⟨rfl, t', by rw [H'.flag]; exact h3, (H'.slot _ _ _).2 ⟨s, h4, ?_⟩⟩
  rw [lab, opp_op, ← flip_bs, ← h9, P70.tutteFlip_involutive]
  exact ⟨h7, h8⟩

theorem sweep_glue (H : Swept S f k z w L) (H' : Swept S' f' k z' w' L') (R : Res z z' w w' L L') (R' : Res z' z w' w L' L) {y n y' n'} (h : Glued S k y n y' n') : Glued S' k y n y' n' := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨s, h4, h5, h6⟩ := (H.slot _ _ _).1 h1
  obtain ⟨r, g4, g5, g6⟩ := (H.slot _ _ _).1 h2
  obtain ⟨u, h7, h8⟩ := (R.dead s n).1 ⟨_, h5, h6⟩
  obtain ⟨v, g7, g8⟩ := (R.dead r n').1 ⟨_, g5, g6⟩
  obtain ⟨d', rfl⟩ := slot_label R' h7
  obtain ⟨c', rfl⟩ := slot_label R' g7
  rw [lab] at h5 h6
  rw [lab, opp_op] at g5 g6
  have h9 := (R.turn _ (bs S'.map d') _ (bs S'.map c') (.inl ⟨s, n, h5, h7⟩) (.inl ⟨r, n', g5, g7⟩) (.inl h6)).1 (flip_bs t)
  refine ⟨d', (H'.slot _ _ _).2 ⟨s, h4, h7, h8⟩, (H'.slot _ _ _).2 ⟨r, g4, ?_⟩⟩
  rw [lab, opp_op, ← flip_bs, h9]
  exact ⟨g7, g8⟩

theorem mem_stk {z : PeelState S.map} (H : Good z) {v} (h : v ∈ z.disk.boundary) (ht : v ≠ z.frame.target) : ∃ (s : F14.Side) (i : ℕ), (stk z.frame s)[i]? = some v := by
  rw [← P866.slots_boundary H.valid] at h
  have key : v ∈ stk z.frame .left ∨ v ∈ stk z.frame .right := by
    unfold SlotFrame.slots at h
    simp only [stk, SlotFrame.sideList, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at h ⊢
    tauto
  rcases key with h | h
  · exact ⟨_, List.mem_iff_getElem?.1 h⟩
  · exact ⟨_, List.mem_iff_getElem?.1 h⟩

/-- The base of a flag of the sweep which is not open is not on the last rim. -/
theorem not_open (H : Swept S f k z w L) (R : Res z z' w w' L L') {t} (ht : t ∈ Fg L) (ho : ¬ OpF S f t) : lb (bs S.map t) ∉ w.disk.boundary := fun h => by
  have h0 : lb (bs S.map t) ≠ w.frame.target := fun e => off_rim R ht (by
    rw [e, R.aim, ← P866.slots_boundary R.good.1.valid]
    simp [SlotFrame.slots])
  obtain ⟨s, i, h1⟩ := mem_stk R.good.2.2.1 h h0
  obtain ⟨n, b, h2⟩ := ht
  have h3 : f (k,n,b) = some t := by rw [H.flag, h2]
  exact ho ⟨(k,n,b), _, i, h3, t, h3, H.ports _ _ ((H.rims _ _ _).2 ⟨s, rfl, h1, off_rim R ⟨n, b, h2⟩⟩)⟩

theorem sweep_to (H : Swept S f k z w L) (H' : Swept S' f' k z' w' L') (R : Res z z' w w' L L') {a c : Spot} (ha : a.1 = k) (hc : c.1 = k) {i : Fin 3}
    (hi : ∀ t, f a = some t → i = side S t → ¬ OpF S f t ∧ ¬ OpF S f (opp S t)) : ToF S f a i c ↔ ToF S' f' a i c := by
  obtain ⟨k₀, n, b⟩ := a
  obtain ⟨k₁, l, e⟩ := c
  obtain rfl : k₀ = k := ha
  obtain rfl : k₁ = k₀ := hc
  unfold ToF
  rw [H.flag, H'.flag, H.flag, H'.flag]
  rw [H.flag] at hi
  have T (t t') (h : fl L n b = some t) (h' : fl L' n b = some t') : fl L l e = some (ST1.across S.map.1.val i t) ↔ fl L' l e = some (ST1.across S'.map.1.val i t') := by
    have T : Tw L L' t t' := ⟨n, b, h, h'⟩
    refine list_to R.pair T (fun u u' U => ?_) l e
    have hs := fits_side (R.pair.fits T)
    by_cases h1 : i = side S t
    · have ho := not_open H R T.left (hi t h h1).1
      have e1 : ST1.across S.map.1.val i t = op S.map t := by rw [h1, ← opp_op]; rfl
      have e2 : ST1.across S'.map.1.val i t' = op S'.map t' := by rw [h1, hs, ← opp_op]; rfl
      rw [e1, e2]
      have h2 := R.turn _ _ _ _ (.inr ⟨t, t', T, rfl, rfl⟩) (.inr ⟨u, u', U, rfl, rfl⟩) (.inl ho)
      rw [flip_bs, flip_bs] at h2
      have h3 := (R.pair.fits T).1
      have h4 := (R.pair.fits U).1
      constructor
      · rintro rfl
        rcases bs_eq.1 (h2.1 rfl) with h5 | h5
        · exact h5
        · exfalso
          have := congrArg Prod.snd h5
          rw [seam_bit, op_bit] at this
          rw [op_bit] at h4
          rw [this, h3] at h4; simp at h4
      · rintro rfl
        rcases bs_eq.1 (h2.2 rfl) with h5 | h5
        · exact h5
        · exfalso
          have := congrArg Prod.snd h5
          rw [seam_bit, op_bit] at this
          rw [op_bit] at h4
          rw [this, h3] at h4; simp at h4
    · by_cases h2 : i = 1
      · subst h2
        exact ⟨fun e => by subst e; exact R.pair.fun_right U (R.mate t t' T), fun e => by subst e; exact R.pair.fun_left U (R.mate t t' T)⟩
      · have e1 : ST1.across S.map.1.val i t = S03.seam S.map t := by
          unfold S03.seam; unfold side at h1
          split_ifs at h1 ⊢ <;> congr 1 <;> omega
        have e2 : ST1.across S'.map.1.val i t' = S03.seam S'.map t' := by
          rw [hs] at h1
          unfold S03.seam; unfold side at h1
          split_ifs at h1 ⊢ <;> congr 1 <;> omega
        rw [e1, e2]
        exact to_seam R.pair T U
  constructor
  · rintro ⟨t, h1, h2⟩
    obtain ⟨t', h3, -⟩ := R.pair.right h1
    exact ⟨t', h3, (T t t' h1 h3).1 h2⟩
  · rintro ⟨t', h1, h2⟩
    obtain ⟨t, h3, -⟩ := R.pair.left h1
    exact ⟨t, h3, (T t t' h3 h1).2 h2⟩

/-- **Two sweeps with the same word are the same picture.** -/
theorem rigid_sweep (H : Swept S f k z w L) (H' : Swept S' f' k z' w' L') (R : Res z z' w w' L L') (R' : Res z' z w' w L' L) : Rigid S S' f f' 0 k where
  shape := list_shape R.pair H.flag H'.flag
  same := list_same R.pair H.flag H'.flag
  rim n b y p := ⟨fun h => sweep_rim H H' R h fun _ => off_rim R', fun h => sweep_rim H' H R' h fun _ => off_rim R⟩
  slots y n := ⟨sweep_slots H H' R, sweep_slots H' H R'⟩
  back n b y m := ⟨sweep_back H H' R R', sweep_back H' H R' R⟩
  glue y n y' n' := ⟨sweep_glue H H' R R', sweep_glue H' H R' R⟩
  inner := ⟨∅, by simp, fun _ _ ha _ hc _ hi => sweep_to H H' R ha hc hi⟩
end sweep
end CriticalFK.P2128
#print axioms CriticalFK.P2128.rigid_sweep
