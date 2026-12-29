import CriticalFK.P486Carrier
import CriticalFK.P84RingCut
import CriticalFK.P84Sphere

/-! P486: a ring cut seen from each of its two fillings. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData Equiv

/-- The ring read backward, with the colours exchanged. -/
def rev {R I : Type} (G : RingData R I) : RingData R I where
  a := G.a
  p := G.p
  s := G.s⁻¹
  w i := !G.w i
  base := G.base
  inj := G.inj
  b i := G.r (G.s i)
  r i := G.b (G.s i)
  b_true i h := by
    have h' : G.w i = false := by simpa using h
    exact ⟨(G.r_false i h').1, by rw [G.s_inv]; exact (G.r_false i h').2.symm⟩
  b_false i h := by
    have h' : G.w i = true := by simpa using h
    rw [G.s_inv]; exact (G.r_true i h').symm
  r_false i h := by
    have h' : G.w i = true := by simpa using h
    exact ⟨by rw [G.s_inv]; exact (G.b_true i h').1, (G.b_true i h').2.symm⟩
  r_true i h := by
    have h' : G.w i = false := by simpa using h
    rw [G.s_inv]; exact (G.b_false i h').symm
  trans i j := (G.trans i j).inv

def turn {R I : Type} : R ⊕ (I × Bool) ≃ R ⊕ (I × Bool) where
  toFun := Sum.map id (fun y => (y.1, !y.2))
  invFun := Sum.map id (fun y => (y.1, !y.2))
  left_inv := by rintro (x | ⟨i, b⟩) <;> simp
  right_inv := by rintro (x | ⟨i, b⟩) <;> simp

theorem turn_flip {R I : Type} (G : RingData R I) (y : G.Y) : turn (G.gFlip y) = (rev G).gFlip (turn y) := by
  rcases y with x | ⟨i, _ | _⟩
  · rfl
  · rfl
  · change (Sum.inr (G.s i, true) : R ⊕ (I × Bool)) = .inr ((G.s⁻¹)⁻¹ i, true)
    rw [inv_inv]

theorem turn_next {R I : Type} (G : RingData R I) (y : G.Y) : turn (G.gNext y) = (rev G).gNext (turn y) := by
  rcases y with x | ⟨i, b⟩
  · by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [G.gNext_base]
      exact ((rev G).gNext_base i).symm
    · push Not at hx
      rw [G.gNext_out x hx]
      exact ((rev G).gNext_out x hx).symm
  · have hb : b = G.w i ∨ b = !G.w i := by cases b <;> cases G.w i <;> simp
    rcases hb with rfl | rfl
    · rw [G.gNext_same]; exact ((rev G).gNext_same i).symm
    · rw [G.gNext_diff]; exact ((rev G).gNext_diff i).symm

/-- A set of darts closed under the rotation which has one boundary dart has all of them. -/
theorem bd_all {k : ℕ} (D : Disk k) {Q : DiskDart D → Prop} (h : ∀ d, Q d → Q (dP D d)) {d d' : DiskDart D}
    (hd : Bd D d) (hq : Q d) (hd' : Bd D d') : Q d' := by
  rcases disk_cases D with ⟨-, h1⟩ | ⟨r, c, h1, hb⟩
  · exact isEmptyElim d
  · obtain ⟨j, hj⟩ := hd
    obtain ⟨m, hm⟩ := hd'
    rw [hb, Option.some.injEq] at hj hm
    have h2 : ∀ n, Q ((dP D)^[n] d) := by
      intro n
      induction n with
      | zero => exact hq
      | succ n ih => rw [Function.iterate_succ_apply']; exact h _ ih
    have h3 := Function.iterate_minimalPeriod (f := dP D) (x := r)
    rw [h1.per] at h3
    have h4 : ∀ n, (dP D)^[n * k] r = r := by
      intro n
      induction n with
      | zero => rw [Nat.zero_mul]; rfl
      | succ n ih => rw [Nat.succ_mul, Function.iterate_add_apply, h3, ih]
    have h5 := h2 (m + j * k - j)
    have h6 : j ≤ j * k := Nat.le_mul_of_pos_right _ h1.pos
    rw [← hj, ← Function.iterate_add_apply, show m + j * k - j + j = m + j * k by omega, Function.iterate_add_apply, h4, hm] at h5
    exact h5

theorem bd_pos {k : ℕ} (D : Disk k) {d : DiskDart D} (_ : Bd D d) : 0 < k := by
  rcases disk_cases D with ⟨-, h1⟩ | ⟨r, c, h1, hb⟩
  · exact isEmptyElim d
  · exact h1.pos

variable {n : ℕ+} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}

/-- The colouring of the ring by the colourings of the two fillings. -/
def ringCol (D : Disk k) (E : Disk l) : RingDart D E → Bool := Sum.elim (Sum.elim (cD D) (fun x => !cD E x)) (fun x => x.2)

theorem base_true {G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l))} (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) {i}
    (h : w.val i = true) : ∃ d, Bd D d ∧ G.base i = .inl d := by
  obtain ⟨d, h1, h2⟩ := base_blue (hb i) h
  exact ⟨d, ⟨_, h1⟩, h2⟩
theorem base_false {G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l))} (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) {i}
    (h : w.val i = false) : ∃ d, Bd E d ∧ G.base i = .inr d := by
  obtain ⟨d, h1, h2⟩ := base_red (hb i) h
  exact ⟨d, ⟨_, h1⟩, h2⟩

theorem ring_col {G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l))} (ha : G.a = Equiv.sumCongr (dA D) (dA E))
    (hp : G.p = Equiv.sumCongr (dP D) (dP E)) (hw : G.w = w.val) (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) :
    Col G.gFlip G.gNext (ringCrossed D E) (ringCol D E) := by
  have hbc : ∀ i, ringCol D E (.inl (G.base i)) = G.w i := by
    intro i
    rw [hw]
    cases hi : w.val i
    · obtain ⟨d, h1, h2⟩ := base_false hb hi
      rw [h2]; change (!cD E d) = false; rw [bd_col E h1]; rfl
    · obtain ⟨d, h1, h2⟩ := base_true hb hi
      rw [h2]; exact bd_col D h1
  have hcR : ∀ x, ringCol D E (.inl (G.a x)) = ringCol D E (.inl (G.p x)) := by
    rw [ha, hp]
    rintro (x | x)
    · exact (cD_col D).1 x
    · exact congrArg Bool.not ((cD_col E).1 x)
  constructor
  · rintro (x | ⟨i, b⟩)
    · change ringCol D E (.inl (G.a x)) = _
      rw [hcR]
      by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, h1, h2⟩ := G.p_base i
        rw [G.gNext_base, h2, hbc, h1]; rfl
      · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
    · have h1 : ringCol D E (G.gFlip (.inr (i, b))) = !b := by cases b <;> rfl
      rw [h1]
      by_cases hc : b = G.w i
      · subst hc; rw [G.gNext_same]; rfl
      · have : b = !G.w i := by revert hc; cases b <;> cases G.w i <;> simp
        subst this
        rw [G.gNext_diff, Bool.not_not]; exact (hbc i).symm
  · rintro ((x | x) | ⟨i, b⟩)
    · change diskCrossed D x ↔ cD D x ≠ ringCol D E (.inl (G.a (.inl x)))
      rw [ha]; exact (cD_col D).2 x
    · change diskCrossed E x ↔ (!cD E x) ≠ ringCol D E (.inl (G.a (.inr x)))
      rw [ha, (cD_col E).2 x]
      change _ ↔ (!cD E x) ≠ !cD E (dA E x)
      simp
    · refine iff_of_true trivial ?_
      cases b <;> simp [ringCol, gFlip]

/-- Both fillings of a ring cut have their collar. -/
theorem cut_on {M : Decorated n} (hkl : 0 < k + l) (e : TutteSide M ≃ RingDart D E) {t : Flag n} (ht : t.2 = false)
    (h1 : ∀ a, e (tutteFlip M a) = ringFlip D E (e a)) (h2 : ∀ a, e (tutteNext M a) = ringNext w D E (e a))
    (h3 : ∀ a, (∃ s, a = Sum.inl s) ↔ ringCrossed D E (e a)) {i₀} (h0 : e (.inl t) = .inr (i₀, true)) :
    ∃ G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l)), G.w = w.val ∧ G.s = cycP (k+l) ∧
      (∀ i, ringBase w D E i = some (.inl (G.base i))) ∧
      (∃ C : CutOn false M D G, C.e = e ∧ C.emb = Sum.inl) ∧
      ∃ C : CutOn true M E (rev G), C.e = e.trans turn ∧ C.emb = Sum.inr := by
  obtain ⟨G, ha, hp, hw, hs, hb, hf, hn⟩ := glue_exists hkl w D E
  have hiso : Iso (tutteFlip M) (tutteNext M) (linkSide M) G.gFlip G.gNext (ringCrossed D E) e :=
    ⟨fun y => (h1 y).trans (hf _).symm, fun y => (h2 y).trans (hn _).symm, h3⟩
  have hSF := sideFacts_of (P70.tutteSphere_relation M)
  have hcol : ∀ y, P70.sideColor M y = ringCol D E (e y) := by
    refine congrFun (col_unique hSF.conn (side_col M) ((ring_col ha hp hw hb).pull hiso) (x := .inl t) ?_)
    change (!t.2) = ringCol D E (e (.inl t))
    rw [h0, ht]; rfl
  have hcr : ∀ y, (∃ t, e (.inl t) = y) ↔ ringCrossed D E y := by
    intro y
    obtain ⟨a, rfl⟩ := e.surjective y
    rw [← h3]
    exact ⟨fun ⟨t, h⟩ => ⟨t, (e.injective h).symm⟩, fun ⟨t, h⟩ => ⟨t, by rw [h]⟩⟩
  have hbx : ∀ i, ¬ ringCrossed D E (.inl (G.base i)) := fun i => base_uncrossed (hb i)
  have hD : ∀ d, Bd D d ↔ ∃ i, G.base i = .inl d := by
    intro d
    constructor
    · intro hd
      obtain ⟨i, hi⟩ := (word_blue w).2 (bd_pos D hd)
      obtain ⟨d', h4, h5⟩ := base_true hb hi
      refine bd_all D (Q := fun d => ∃ i, G.base i = .inl d) ?_ h4 ⟨i, h5⟩ hd
      rintro d ⟨i, hi⟩
      obtain ⟨j, -, hj⟩ := G.p_base i
      exact ⟨j, by rw [← hj, hi, hp]; rfl⟩
    · rintro ⟨i, hi⟩
      cases hj : w.val i
      · obtain ⟨d', h4, h5⟩ := base_false hb hj
        rw [hi] at h5; cases h5
      · obtain ⟨d', h4, h5⟩ := base_true hb hj
        rw [hi] at h5; cases h5; exact h4
  have hE : ∀ d, Bd E d ↔ ∃ i, G.base i = .inr d := by
    intro d
    constructor
    · intro hd
      obtain ⟨i, hi⟩ := (word_red w).2 (bd_pos E hd)
      obtain ⟨d', h4, h5⟩ := base_false hb hi
      refine bd_all E (Q := fun d => ∃ i, G.base i = .inr d) ?_ h4 ⟨i, h5⟩ hd
      rintro d ⟨i, hi⟩
      obtain ⟨j, -, hj⟩ := G.p_base i
      exact ⟨j, by rw [← hj, hi, hp]; rfl⟩
    · rintro ⟨i, hi⟩
      cases hj : w.val i
      · obtain ⟨d', h4, h5⟩ := base_false hb hj
        rw [hi] at h5; cases h5; exact h4
      · obtain ⟨d', h4, h5⟩ := base_true hb hj
        rw [hi] at h5; cases h5
  refine ⟨G, hw, hs, hb, ⟨{
    e := e
    flip := hiso.flip
    next := hiso.face
    emb := Sum.inl
    emb_inj := Sum.inl_injective
    emb_a := fun d => by rw [ha]; rfl
    emb_p := fun d => by rw [hp]; rfl
    cross := fun d => hcr _
    ring := fun y => (hcr _).2 trivial
    bcross := fun i t h => hbx i ((hcr _).1 ⟨t, h⟩)
    col := fun d y h => by rw [Bool.false_xor, hcol, h]; rfl
    colr := fun i x y h => by rw [Bool.false_xor, hcol, h]; rfl
    base := fun i => ?_
    bd := hD }, rfl, rfl⟩, ⟨{
    e := e.trans turn
    flip := fun y => (congrArg turn (hiso.flip y)).trans (turn_flip G _)
    next := fun y => (congrArg turn (hiso.face y)).trans (turn_next G _)
    emb := Sum.inr
    emb_inj := Sum.inr_injective
    emb_a := fun d => by change G.a _ = _; rw [ha]; rfl
    emb_p := fun d => by change G.p _ = _; rw [hp]; rfl
    cross := fun d => by
      refine Iff.trans ?_ (hcr (.inl (.inr d)))
      refine exists_congr fun t => ?_
      change turn (e (.inl t)) = _ ↔ _
      rw [show (Sum.inl (Sum.inr d) : RingDart D E) = turn (.inl (.inr d)) from rfl, turn.apply_eq_iff_eq]; rfl
    ring := fun y => by
      obtain ⟨t, ht⟩ := (hcr (.inr (y.1, !y.2))).2 trivial
      exact ⟨t, by change turn (e (.inl t)) = _; rw [ht]; simp [turn]⟩
    bcross := fun i t h => by
      refine hbx i ((hcr _).1 ⟨t, turn.injective (h.trans ?_)⟩); rfl
    col := fun d y h => by
      have h4 : e y = .inl (.inr d) := turn.injective h
      rw [hcol, h4]; change (true ^^ !cD E d) = _; simp
    colr := fun i x y h => by
      have h4 : e y = .inr (i, !x) := turn.injective (h.trans (by simp [turn]))
      rw [hcol, h4]; change (true ^^ !x) = _; simp
    base := fun i => ?_
    bd := hE }, rfl, rfl⟩⟩
  · rw [hw]
    constructor
    · intro h; obtain ⟨d, -, h4⟩ := base_true hb h; exact ⟨d, h4⟩
    · rintro ⟨d, h4⟩
      by_contra h
      obtain ⟨d', -, h5⟩ := base_false hb (Bool.not_eq_true _ ▸ h)
      rw [h4] at h5; cases h5
  · change (!G.w i) = true ↔ ∃ d, G.base i = .inr d
    rw [hw]
    constructor
    · intro h; obtain ⟨d, -, h4⟩ := base_false hb (by simpa using h); exact ⟨d, h4⟩
    · rintro ⟨d, h4⟩
      by_contra h
      obtain ⟨d', -, h5⟩ := base_true hb (i := i) (by simpa using h)
      rw [h4] at h5; cases h5

#print axioms cut_on
end CriticalFK.P486
