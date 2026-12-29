import CriticalFK.P1885Plan
import CriticalFK.P1933Own

/-! P1937, for `P1885.Gap6` (two ends of different callers). One sample: `z` is an end of the caller `a`, its neighbour `t` goes into the child of a bridge of `a`. Then the pair is
forced, or `t` is the first (last) slot of the rim of the child, or its place there is the difference of two least lengths of `a` (`above`, `under`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1937
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low rimLen)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump Under Occurs)

variable {c : FiniteChartCode} {A : Smp c} {v w z t δ k L u : ℕ} {n a b : S12.Address} {i j i0 : ℕ} {r r' r0 : MosaicRequest} {s : BoundaryPort} {x : PalmSample} {σ : F14.Side}

/-- Nothing comes after a terminal. -/
theorem after_stop (A : Smp c) {q : MosaicTime} (h0 : (P865.reqs c)[i]? = some (.terminal n q)) (h : Op c n i0 r) : A.U i0 ≤ A.T i := by
  have hne : i0 ≠ i := by
    rintro rfl
    cases h.1.symm.trans h0
    rcases h.2.2 with h | h <;> cases h
  have hs := A.adm.separate i0 r i _ h.1 h0 hne
  obtain ⟨h1, h2, h3⟩ := h
  rw [show A.T i = _ from firstAt_eq h0, show A.U i0 = _ from lastAt_eq h1]
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]

/-- The child `u` of `a` is cut off by the bridge number `i0`, of size `k` on the side `σ`. -/
structure Kid (A : Smp c) (a : S12.Address) (u i0 : ℕ) (r0 : MosaicRequest) (σ : F14.Side) (k : ℕ) : Prop where
  op : Op c a i0 r0
  jump : r0.isJump = true
  flat : ¬ isRing r0 = true
  time : A.T i0 = birthStep A.x a u
  ex : ∃ d, mosaicCaller A.x (child a u) = some d
  ev : ∃ e, (mosaicTrace A.x a)[A.T i0]? = some e ∧ e.step = .bridge σ k
  after : sideLen A.x a (A.U i0) σ + k + 2 = sideLen A.x a (A.T i0) σ
  len : rimLen A.x (child a u) = k
  slots : ∀ p v, Rim A.x (child a u) p v ↔ p < k ∧ On A.x a (A.T i0) σ (if σ = .left then sideLen A.x a (A.T i0) σ - 1 - p else sideLen A.x a (A.T i0) σ - k + p) v

theorem kid_of (hop : Op c a i0 r0) (hr : r0.isJump = true) (hb : ¬ isRing r0 = true) (hT : A.T i0 = birthStep A.x a u) (hd : ∃ d, mosaicCaller A.x (child a u) = some d) :
    ∃ σ k, Kid A a u i0 r0 σ k := by
  have H := (hop.states A).1
  obtain ⟨e, h1, -, -, h2⟩ := child_rel H hd
  rw [← hT] at h1 h2
  obtain ⟨⟨σ, k, hs⟩, -⟩ | g := P865.jump_kind A.adm hop.1 hr hop.2.1 h1
  swap
  · exact (hb g.2.2).elim
  obtain ⟨g1, g2, g3, g4⟩ := h2 σ k hs
  have hU : A.U i0 = A.T i0 + 1 := jump_U A hop hr
  refine ⟨σ, k, hop, hr, hb, hT, hd, ⟨e, h1, hs⟩, by rw [hU]; omega, ?_, g4⟩
  obtain ⟨d, hd⟩ := hd
  simp [rimLen, hd, g3 d hd]

/-- The slots which go into the child: heights at least `sideLen - k`, and they are gone after the bridge. -/
theorem Kid.slot (K : Kid A a u i0 r0 σ k) (ht : t ∈ rim A.x (child a u)) : ∃ g p, On A.x a (A.T i0) σ g t ∧ Rim A.x (child a u) p t ∧ g < sideLen A.x a (A.T i0) σ ∧
    sideLen A.x a (A.T i0) σ ≤ g + k ∧ p < k ∧ (σ = .left ∧ p + g + 1 = sideLen A.x a (A.T i0) σ ∨ σ = .right ∧ p + sideLen A.x a (A.T i0) σ = g + k) := by
  obtain ⟨p, hp⟩ := P1805.place_rim ht
  obtain ⟨h1, h2⟩ := (K.slots _ _).1 hp
  have := K.after
  have := h2.len
  refine ⟨_, p, h2, hp, h2.len, ?_, h1, ?_⟩
  · split_ifs <;> omega
  · cases σ
    · refine .inl ⟨rfl, ?_⟩; simp only [ite_true] at *; omega
    · refine .inr ⟨rfl, ?_⟩; simp only [reduceCtorEq, ite_false] at *; omega

theorem Kid.gone (K : Kid A a u i0 r0 σ k) {g : ℕ} (h : On A.x a (A.T i0) σ g t) (hg : sideLen A.x a (A.T i0) σ ≤ g + k + 1) : ¬ Bd A.x a (A.U i0) t := by
  obtain ⟨H, hlt, -, hU⟩ := K.op.states A
  have h1 := K.after
  have h2 : low A.x a (A.T i0) (A.U i0) σ ≤ sideLen A.x a (A.U i0) σ := P1649.low_le hlt.le le_rfl σ
  obtain ⟨a1, a2⟩ := h.later H hlt hU
  intro hb
  rcases a1.1 hb with h3 | h3
  · omega
  · have := (a2 h3).1; omega

/-- **An end of a caller which has the bridge `i0`**, and which does not stand on it at a later operation: the operation where it is an end is a sweep or a jump, not after the bridge. -/
inductive Gone0 (A : Smp c) (a : S12.Address) (i0 z : ℕ) : Prop
  | act {i' r'} (h : Op c a i' r') (hle : A.T i' ≤ A.T i0) (hA : IsA A.x a (A.T i') z)
  | low {i' r' q'} (h : Op c a i' r') (hle : A.U i' ≤ A.T i0) (hk : q' = 0 ∨ q' = 1) (h1 : On A.x a (A.T i') (sd q') (low A.x a (A.T i') (A.U i') (sd q')) z) (h2 : ¬ Bd A.x a (A.U i') z)
  | paired {i' ε q'} (h : Op c a i' (.bridge a ε)) (hle : A.T i' ≤ A.T i0) (hk : q' = 0 ∨ q' = 1) (h1 : On A.x a (A.T i') (sd q') (sideLen A.x a (A.U i') (sd q') + 1) z)
      (h2 : endOf (A.L (i', false, q')) true = some z) (h3 : endOf (A.L (i', false, q')) false ≠ some z)

theorem early (hop : Op c a i0 r0) (hr : r0.isJump = true) (hp : Plc A a z) (hle : ∀ i r, Work c A.x i r a → Bd A.x a (A.T i) z → A.T i ≤ A.T i0) : Gone0 A a i0 z := by
  have H := (hop.states A).1
  have h0 := op_lt A hop
  have alone : ∀ {i : ℕ}, (P865.reqs c)[i]? = some (.terminal a .start) → False := fun hi => by
    have h1 := after_stop A hi hop
    rw [show A.T _ = _ from firstAt_eq hi] at h1
    have h2 : requestStep A.x A.P (P865.reqs c) A.m a .start = 0 := rfl
    have h3 : A.U i0 ≤ 0 := h1.trans h2.le
    omega
  cases hp with
  | @act i r h hA =>
    have h1 := hle i r h (hA.bd H)
    refine .act ⟨h.1, h.2.1, ?_⟩ h1 hA
    rcases P1803.moves_cases h.2.2.1 with h2 | h2 | ⟨b, q, rfl⟩
    · exact .inl h2
    · exact .inr h2
    · obtain rfl : b = a := h.2.1
      have := after_stop A h.1 hop; omega
  | @low i r k h hs hk h1 h2 =>
    have h3 := hle i r h.work (h1.bd H)
    refine .low h ?_ hk h1 h2
    have hne : i ≠ i0 := by
      rintro rfl
      cases h.1.symm.trans hop.1
      cases r0 <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump]
    rcases op_apart A h hop hne with g | g | ⟨-, g, -⟩
    · exact g
    · omega
    · cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump]
  | paired h hk h1 h2 h3 => exact .paired h (hle _ _ h.work (h1.bd H)) hk h1 h2 h3
  | target h h1 h2 => have := hle _ _ h (h1.bd H); have := after_stop A h.1 hop; omega
  | bottom h h1 => have := hle _ _ h (h1.bd H); have := after_stop A h.1 hop; omega
  | first hi => exact (alone hi).elim
  | last hi => exact (alone hi).elim

/-- An end of the mother does not go into the child. -/
theorem Kid.no_end (K : Kid A a u i0 r0 σ k) (hp : Plc A a z) {g : ℕ} (h : On A.x a (A.T i0) σ g z) (hg : sideLen A.x a (A.T i0) σ ≤ g + k) : False := by
  obtain ⟨H, hlt, -, hU⟩ := K.op.states A
  have hgone := K.gone h (by omega)
  have hE : Gone0 A a i0 z := early K.op K.jump hp fun i r hw hb => by
    by_contra h1
    exact hgone (Bd.mid H hlt.le (last_le A K.op hw (not_le.1 h1)) (h.bd H) hb)
  cases hE with
  | act h1 hle hA =>
    rcases hle.lt_or_eq with h2 | h2
    · exact hA.gone H h2 (h.bd H)
    · rw [h2] at hA; exact h.not_a H hA
  | low h1 hle hk h2 h3 => exact h3 (Bd.mid H (op_lt A h1).le hle (h2.bd H) (h.bd H))
  | @paired i ε q h1 hle hk h2 h3 h4 =>
    have hU1 : A.U i = A.T i + 1 := jump_U A h1 rfl
    have hU0 : A.U i0 = A.T i0 + 1 := jump_U A K.op K.jump
    rcases hle.lt_or_eq with h5 | h5
    · obtain ⟨a1, a2⟩ := h2.later H (op_lt A h1) (h1.states A).2.2.2
      have h6 := P1649.low_le (x := A.x) (n := a) (op_lt A h1).le le_rfl (sd q)
      rcases a1.1 (Bd.mid H (op_lt A h1).le (last_le A h1 K.op.work h5) (h2.bd H) (h.bd H)) with h7 | h7
      · omega
      · have := (a2 h7).1; omega
    · rw [hU1, h5, ← hU0] at h2
      obtain ⟨e1, e2⟩ := h.uniq H h2
      rw [← e1] at e2
      have := K.after
      omega

/-! ### Neighbours -/

theorem cd_on (H : Alive x n) {T g : ℕ} {y : ℤ} (h : On x n T σ g v) (hy : Cd x n T y v) : σ = .left ∧ y = -((g : ℤ) + 1) ∨ σ = .right ∧ y = (g : ℤ) + 1 := by
  rcases hy with ⟨-, h1⟩ | ⟨g', h1, h2⟩ | ⟨g', h1, h2⟩ | ⟨h1, -⟩
  · exact (h.not_t H h1).elim
  · obtain ⟨rfl, rfl⟩ := h.uniq H h1; exact .inl ⟨rfl, h2⟩
  · obtain ⟨rfl, rfl⟩ := h.uniq H h1; exact .inr ⟨rfl, h2⟩
  · exact (h.not_a H h1).elim

theorem cd_act (H : Alive x n) {T : ℕ} {y : ℤ} (h : IsA x n T v) (hy : Cd x n T y v) : y = -((sideLen x n T .left : ℤ) + 1) ∨ y = (sideLen x n T .right : ℤ) + 1 := by
  rcases hy with ⟨-, h1⟩ | ⟨g', h1, h2⟩ | ⟨g', h1, h2⟩ | ⟨-, h1⟩
  · exact (h.not_t H h1).elim
  · exact (h1.not_a H h).elim
  · exact (h1.not_a H h).elim
  · exact h1

/-- What is used of the pair at the time of an operation where both stand on `a`. -/
def Side (A : Smp c) (a : S12.Address) (dir : Bool) (T z t : ℕ) : Prop := if dir = true then Adj A.x a T z t else Adj A.x a T t z

/-- `z` is before `t` (`dir = true`) or after `t`, at the bridge itself: then `t` is the first (last) slot of the rim. -/
theorem Kid.now (K : Kid A a u i0 r0 σ k) (hp : Plc A a z) (ht : t ∈ rim A.x (child a u)) {dir : Bool} (hA : Side A a dir (A.T i0) z t) :
    ∃ p, Rim A.x (child a u) p t ∧ if dir = true then p = 0 else p + 1 = k := by
  have H := (K.op.states A).1
  obtain ⟨g, p, h1, h2, h3, h4, h5, h6⟩ := K.slot ht
  have h0 := K.after
  refine ⟨p, h2, ?_⟩
  have key : ∀ {y y' : ℤ}, Cd A.x a (A.T i0) y z → Cd A.x a (A.T i0) y' t → (y' = y + 1 ∨ y = y' + 1) →
      IsA A.x a (A.T i0) z ∨ ∃ g', On A.x a (A.T i0) σ g' z ∧ g' + k < sideLen A.x a (A.T i0) σ := by
    intro y y' c1 c2 c3
    have c4 := cd_on H h1 c2
    rcases c1 with ⟨c5, -⟩ | ⟨g', c5, c6⟩ | ⟨g', c5, c6⟩ | ⟨c5, -⟩
    · omega
    · rcases c4 with ⟨rfl, c4⟩ | ⟨rfl, c4⟩
      · exact .inr ⟨g', c5, not_le.1 fun h => K.no_end hp c5 h⟩
      · omega
    · rcases c4 with ⟨rfl, c4⟩ | ⟨rfl, c4⟩
      · omega
      · exact .inr ⟨g', c5, not_le.1 fun h => K.no_end hp c5 h⟩
    · exact .inl c5
  cases dir with
  | true =>
    obtain ⟨y, c1, c2⟩ : ∃ y, Cd A.x a (A.T i0) y z ∧ Cd A.x a (A.T i0) (y + 1) t := hA
    have c4 := cd_on H h1 c2
    simp only [ite_true]
    rcases key c1 c2 (.inl rfl) with c5 | ⟨g', c5, c6⟩
    · have := cd_act H c5 c1
      rcases c4 with ⟨rfl, c4⟩ | ⟨rfl, c4⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 <;> omega
    · have := cd_on H c5 c1
      rcases c4 with ⟨rfl, c4⟩ | ⟨rfl, c4⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 this <;> omega
  | false =>
    obtain ⟨y, c1, c2⟩ : ∃ y, Cd A.x a (A.T i0) y t ∧ Cd A.x a (A.T i0) (y + 1) z := hA
    have c4 := cd_on H h1 c1
    simp only [Bool.false_eq_true, ite_false]
    rcases key c2 c1 (.inr rfl) with c5 | ⟨g', c5, c6⟩
    · have := cd_act H c5 c2
      rcases c4 with ⟨rfl, c4⟩ | ⟨rfl, c4⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 <;> omega
    · have := cd_on H c5 c2
      rcases c4 with ⟨rfl, c4⟩ | ⟨rfl, c4⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 this <;> omega

/-- A least length of the operation number `i`: at its begin or over it. -/
def Lv (A : Smp c) (a : S12.Address) (i : ℕ) (σ : F14.Side) (o : Bool) : ℕ := if o = true then low A.x a (A.T i) (A.U i) σ else sideLen A.x a (A.T i) σ

/-- `z` went before the bridge: the pair is forced, or the place of `t` in the child is a difference of least lengths. -/
theorem Kid.past (K : Kid A a u i0 r0 σ k) (hE : Gone0 A a i0 z) (hz : ¬ Bd A.x a (A.T i0) z) (ht : t ∈ rim A.x (child a u)) {dir : Bool}
    (hA : ∀ i r, Op c a i r → A.T i < A.T i0 → Bd A.x a (A.T i) z → Bd A.x a (A.T i) t ∧ Side A a dir (A.T i) z t) :
    Ty c A.x A.P A.m z dir ∨ ∃ p i r o, Op c a i r ∧ Rim A.x (child a u) p t ∧
      if dir = true then σ = .left ∧ p + Lv A a i .left o = sideLen A.x a (A.T i0) .left else σ = .right ∧ p + sideLen A.x a (A.U i0) .right + 3 = Lv A a i .right o := by
  have H := (K.op.states A).1
  obtain ⟨g, p, h1, h2, h3, h4, h5, h6⟩ := K.slot ht
  have h0 := K.after
  -- the slot `t` at the earlier operation
  have old : ∀ {i r}, Op c a i r → A.T i < A.T i0 → Bd A.x a (A.T i) z → On A.x a (A.T i) σ g t ∧ Side A a dir (A.T i) z t ∧ A.U i ≤ A.T i0 ∧
      (g < low A.x a (A.T i) (A.U i) σ ∨ g = sideLen A.x a (A.U i) σ ∧ low A.x a (A.T i) (A.U i) σ = sideLen A.x a (A.U i) σ) := by
    intro i r h hlt hb
    obtain ⟨c1, c2⟩ := hA i r h hlt hb
    obtain ⟨d1, d2⟩ := h1.old H hlt.le (h.states A).2.2.1
    have c3 := d2 (d1.1 c1)
    have c4 := last_le A h K.op.work hlt
    obtain ⟨d3, d4⟩ := c3.later H (op_lt A h) (h.states A).2.2.2
    exact ⟨c3, c2, c4, (d3.1 (Bd.mid H (op_lt A h).le c4 c1 (h1.bd H))).imp_right d4⟩
  have lt : ∀ {i}, A.T i ≤ A.T i0 → Bd A.x a (A.T i) z → A.T i < A.T i0 := fun h1 h2 => h1.lt_of_ne fun h3 => hz (h3 ▸ h2)
  have hle : ∀ {i r}, Op c a i r → low A.x a (A.T i) (A.U i) σ ≤ sideLen A.x a (A.U i) σ := fun h => P1649.low_le (op_lt A h).le le_rfl σ
  cases hE with
  | @act i r h hT hI =>
    obtain ⟨c1, c2, c3, c4⟩ := old h (lt hT (hI.bd H)) (hI.bd H)
    have c5 := c1.len
    refine .inr ⟨p, i, r, false, h, h2, ?_⟩
    cases dir with
    | true =>
      obtain ⟨y, e1, e2⟩ : ∃ y, Cd A.x a (A.T i) y z ∧ Cd A.x a (A.T i) (y + 1) t := c2
      have e3 := cd_on H c1 e2; have e4 := cd_act H hI e1
      simp only [ite_true, Lv, Bool.false_eq_true, ite_false]
      rcases e3 with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 ⊢ <;> omega
    | false =>
      obtain ⟨y, e1, e2⟩ : ∃ y, Cd A.x a (A.T i) y t ∧ Cd A.x a (A.T i) (y + 1) z := c2
      have e3 := cd_on H c1 e1; have e4 := cd_act H hI e2
      simp only [Lv, Bool.false_eq_true, ite_false]
      rcases e3 with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 ⊢ <;> omega
  | @low i r q h hT hk hO hn =>
    obtain ⟨c1, c2, c3, c4⟩ := old h ((op_lt A h).trans_le hT) (hO.bd H)
    have c5 := c1.len
    have c6 := hle h
    refine .inr ⟨p, i, r, true, h, h2, ?_⟩
    cases dir with
    | true =>
      obtain ⟨y, e1, e2⟩ : ∃ y, Cd A.x a (A.T i) y z ∧ Cd A.x a (A.T i) (y + 1) t := c2
      have e3 := cd_on H c1 e2; have e4 := cd_on H hO e1
      simp only [ite_true, Lv]
      rcases e4 with ⟨e5, e4⟩ | ⟨e5, e4⟩ <;> rw [e5] at e4 <;>
        rcases e3 with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 ⊢ <;> omega
    | false =>
      obtain ⟨y, e1, e2⟩ : ∃ y, Cd A.x a (A.T i) y t ∧ Cd A.x a (A.T i) (y + 1) z := c2
      have e3 := cd_on H c1 e1; have e4 := cd_on H hO e2
      simp only [Lv, Bool.false_eq_true, ite_false, ite_true]
      rcases e4 with ⟨e5, e4⟩ | ⟨e5, e4⟩ <;> rw [e5] at e4 <;>
        rcases e3 with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false, false_or] at h6 ⊢ <;> omega
  | @paired i ε q h hT hk hO e1 e2 =>
    obtain ⟨c1, c2, c3, c4⟩ := old h (lt hT (hO.bd H)) (hO.bd H)
    have c6 := hle h
    left
    have key := Ty.paired (P := A.P) (m := A.m) h.1 hk e1 e2
    suffices hd : decide (q = 0) = dir by rw [hd] at key; exact key
    cases dir with
    | true =>
      obtain ⟨y, e1, e2⟩ : ∃ y, Cd A.x a (A.T i) y z ∧ Cd A.x a (A.T i) (y + 1) t := c2
      have e3 := cd_on H c1 e2; have e4 := cd_on H hO e1
      rcases hk with rfl | rfl
      · rfl
      · change (F14.Side.right = _ ∧ _) ∨ F14.Side.right = _ ∧ _ = ((sideLen A.x a (A.U i) .right + 1 : ℕ) : ℤ) + 1 at e4
        exfalso
        rcases e3 with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;> simp only [reduceCtorEq, true_and, false_and, false_or] at e4 <;> omega
    | false =>
      obtain ⟨y, e1, e2⟩ : ∃ y, Cd A.x a (A.T i) y t ∧ Cd A.x a (A.T i) (y + 1) z := c2
      have e3 := cd_on H c1 e1; have e4 := cd_on H hO e2
      rcases hk with rfl | rfl
      · change (F14.Side.left = _ ∧ _ = -(((sideLen A.x a (A.U i) .left + 1 : ℕ) : ℤ) + 1)) ∨ F14.Side.left = _ ∧ _ at e4
        exfalso
        rcases e3 with ⟨rfl, e3⟩ | ⟨rfl, e3⟩ <;> simp only [reduceCtorEq, true_and, false_and, or_false] at e4 <;> omega
      · rfl

end CriticalFK.P1937
