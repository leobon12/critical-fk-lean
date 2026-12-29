import CriticalFK.P2190Key
import CriticalFK.P2114Plan

/-! P2190, part 3: the places of one surface. `Here` on a side is a birth and a survival (`side_iff`); a point of a ring determines its height (`here_one`); the places are dense (`rim_dense`, `side_dense`). -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open I01 P2114 P2069 P1995 P598 P2067 P1645
open P1153 (path)

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit}

/-! ### Births -/

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] := by
  unfold kid below'; split_ifs <;> simp

theorem kid_len (a : S12.Address) (i : ℕ) : (kid a i).length = a.length + 1 := by
  unfold kid below'; split_ifs with h
  · simp [h]
  · simp

theorem kid_ne_red (a : S12.Address) (i : ℕ) : kid a i ≠ [0] := by
  unfold kid below'; split_ifs with h
  · simp
  · intro e
    have := congrArg List.length e
    simp at this
    exact h this

/-- An address is the child of one mother only. -/
theorem kid_inj2 {a b : S12.Address} {i j : ℕ} (h : kid a i = kid b j) : a = b ∧ i = j := by
  have hl : a.length = b.length := by have := congrArg List.length h; rwa [kid_len, kid_len, Nat.add_right_cancel_iff] at this
  by_cases ha : a = []
  · subst ha
    obtain rfl : b = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    exact ⟨rfl,kid_inj h⟩
  · have hb : b ≠ [] := fun e => ha (List.length_eq_zero_iff.1 (by rw [hl, e]; rfl))
    unfold kid below' at h
    rw [ite_eq_right ha, ite_eq_right hb] at h
    exact ⟨(List.append_inj h hl).1,by simpa using (List.append_inj h hl).2⟩

/-- **A birth has one side.** -/
theorem born_side (R : Ready v D V) {b : S12.Address} {n : ℕ} {k k' : Fin 2} {τ : ℝ≥0} (h : BornAt v b n k τ) (h' : BornAt v b n k' τ) : k = k' := by
  have Q := R.toured.ready R.facts
  exact sideIx_inj (congrArg Prod.snd (K13.cut_unique ((Q.born b n k τ).1 h) ((Q.born b n k' τ).1 h')))

/-- **Every child is born.** -/
theorem born_all (R : Ready v D V) (b : S12.Address) (n : ℕ) : ∃ k τ, BornAt v b n k τ := by
  have Q := R.toured.ready R.facts
  obtain ⟨j,h1,-⟩ := R.toured.tour.children b n
  obtain ⟨τ,g1,g2⟩ := R.facts.kid b n
  have e := Q.time h1 g1 g2
  have : ∃ k, P1552.sideIx k = j.2 := by
    cases j.2
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨k,hk⟩ := this
  refine ⟨k,τ,(Q.born b n k τ).2 ?_⟩
  rw [hk, ← e]; exact h1

theorem ix_inj {s s' : F14.Side} (h : ix s = ix s') : s = s' := by cases s <;> cases s' <;> first | rfl | (simp [ix] at h)

theorem kid_uniq (R : Ready v D V) {b : S12.Address} {n n' : ℕ} {s s' : F14.Side} {τ τ' : ℝ≥0} {f f' : Bool} {L L' : ℝ} (h : Kid v b n s τ f L) (h' : Kid v b n' s' τ' f' L') (e : n = n' ∨ τ = τ') :
    n = n' ∧ s = s' ∧ τ = τ' ∧ f = f' ∧ L = L' := by
  obtain ⟨h1,c,h2,h3,h4⟩ := h
  obtain ⟨h1',c',h2',h3',h4'⟩ := h'
  have hn : n = n' := e.elim id fun e => R.fine.apart _ _ _ _ _ _ h1 (e ▸ h1')
  subst hn
  obtain rfl := R.fine.once _ _ _ _ _ _ h1 h1'
  cases Option.some.inj (h2.symm.trans h2')
  exact ⟨rfl,ix_inj (born_side R h1 h1'),rfl,h3.symm.trans h3',h4.symm.trans h4'⟩

/-- What a birth does to the side. -/
theorem kid_facts {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {f : Bool} {L : ℝ} (h : Kid v b n s τ f L) :
    0 < τ ∧ (τ : ℝ≥0∞) < lifeOf p ∧ 0 < L ∧ Function.leftLim (sideVal (path p) s) τ = sideVal (path p) s τ + if f = true then -L else L := by
  obtain ⟨⟨p',c',h1,h2,h3,h4,h5,h6⟩,c,g1,g2,g3⟩ := h
  cases Option.some.inj (hp.symm.trans h1)
  cases Option.some.inj (h2.symm.trans g1)
  subst g2 g3
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h4⟩
  exact ⟨h4,h5,h3,tendsto_nhds_unique (left_lim _ s τ) h6⟩

/-! ### The rim and the start -/

theorem len_pos (R : Ready v D V) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) : 0 < lifeOf p ∧ 0 < perimOf p := by
  obtain ⟨q,h1,h2⟩ := R.fine.live b
  cases Option.some.inj (hp.symm.trans h1); exact h2

theorem side_pos (R : Ready v D V) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < lifeOf p) (s : F14.Side) : ∀ r ≤ t, 0 ≤ sideVal (path p) s r :=
  fun r hr => (R.sides.pos b p s r hp ((ENNReal.coe_le_coe.2 hr).trans_lt ht)).le

theorem ring_mem (s : F14.Side) {L c : ℝ} (hL : 0 < L) (h0 : 0 < c) (h1 : c < 1) : 0 < onRing s L c ∧ onRing s L c < L := by
  cases s <;> simp only [onRing]
  · exact ⟨mul_pos (by linarith) hL,by nlinarith⟩
  · exact ⟨mul_pos h0 hL,by nlinarith⟩

theorem kid_mem (s : F14.Side) {a b H L : ℝ} (e : a = b + L) (h1 : b < H) (h2 : H < a) : 0 < onKid s a b H ∧ onKid s a b H < L := by
  cases s <;> simp only [onKid] <;> constructor <;> linarith

/-- Fractions and positions on rims are inner. -/
theorem here_rim (R : Ready v D V) {b : S12.Address} {l : At} {H : ℝ} {d : S12.Address} {c : ℝ} (h : Here v b l H d c) :
    (IsRing v d ∧ c ∈ Ioo (0:ℝ) 1) ∧ (l = none → ∀ p, nodeAt v b = some p → 0 < H ∧ H < perimOf p) := by
  induction h with
  | blue h h0 h1 =>
    refine ⟨⟨.inl rfl,h0,h1⟩,fun _ q hq => ?_⟩
    cases Option.some.inj (hq.symm.trans h)
    have := (len_pos R h).2
    exact ⟨by positivity,by nlinarith⟩
  | red h h0 h1 =>
    refine ⟨⟨.inl rfl,h0,h1⟩,fun _ q hq => ?_⟩
    cases Option.some.inj (hq.symm.trans h)
    have := (len_pos R h).2
    exact ⟨mul_pos (by linarith) this,by nlinarith⟩
  | whole h h0 h1 =>
    refine ⟨⟨.inr ⟨_,_,_,_,_,rfl,h⟩,h0,h1⟩,fun _ q hq => ?_⟩
    obtain ⟨-,c',g1,-,g3⟩ := id h
    cases Option.some.inj (hq.symm.trans g1)
    rw [g3]
    have := (kid_facts (R.fine.live _).choose_spec.1 h).2.2.1
    exact ring_mem _ this h0 h1
  | start _ _ _ ih => exact ⟨ih.1,by simp⟩
  | ring _ h h0 h1 => exact ⟨⟨.inr ⟨_,_,_,_,_,rfl,h⟩,h0,h1⟩,by simp⟩
  | stay _ _ _ _ _ ih => exact ⟨ih.1,by simp⟩
  | born hp h _ h1 h2 ih =>
    refine ⟨ih.1,fun _ q hq => ?_⟩
    obtain ⟨-,c',g1,-,g3⟩ := id h
    cases Option.some.inj (hq.symm.trans g1)
    have e := (kid_facts hp h).2.2.2
    rw [ite_eq_right (by decide)] at e
    rw [g3]
    exact kid_mem _ e h1 h2

/-- The rim of b shows only older rings. -/
theorem here_old {b : S12.Address} {l : At} {H : ℝ} {d : S12.Address} {c : ℝ} (h : Here v b l H d c) : d.length ≤ b.length + 1 ∧ (l = none → d.length ≤ b.length) := by
  induction h with
  | blue => simp
  | red => simp
  | whole => simp
  | start _ _ _ ih => exact ⟨ih.1,by simp⟩
  | ring => simp [kid_len]
  | stay _ _ _ _ _ ih => exact ⟨ih.1,by simp⟩
  | born _ _ _ _ _ ih => simp only [kid_len] at *; omega

/-! Heights on the two sides at the start. -/
section Fall
variable {L T : ℝ}

theorem fall_mem (s : F14.Side) (hT : 0 < T) (hT' : T < L) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < L) (hr : r ≠ T) : 0 < fall s L T r ∧ fall s L T r ≤ L := by
  cases s <;> simp only [fall, fallLeft, fallRight] <;> split_ifs with h <;> [skip; have h := lt_of_le_of_ne (not_lt.1 h) hr.symm; skip; have h := lt_of_le_of_ne (not_lt.1 h) hr] <;>
    constructor <;> linarith

/-- **The order on a side is the cyclic order from the target.** -/
theorem fall_order (s : F14.Side) {L' T' r₁ r₂ r₁' r₂' : ℝ} (a₁ : 0 ≤ r₁) (b₁ : r₁ < L) (a₂ : 0 ≤ r₂) (b₂ : r₂ < L) (a₁' : 0 ≤ r₁') (b₁' : r₁' < L') (a₂' : 0 ≤ r₂') (b₂' : r₂' < L')
    (h₁ : r₁ ≠ T) (h₂ : r₂ ≠ T) (h₁' : r₁' ≠ T') (h₂' : r₂' ≠ T') (o₁ : r₁ < T ↔ r₁' < T') (o₂ : r₂ < T ↔ r₂' < T') (o : r₁ < r₂ ↔ r₁' < r₂') (o' : r₂ < r₁ ↔ r₂' < r₁') :
    fall s L T r₁ < fall s L T r₂ ↔ fall s L' T' r₁' < fall s L' T' r₂' := by
  have flip : ∀ {x y : ℝ}, x ≠ y → (y < x ↔ ¬x < y) := fun h => ⟨fun h1 => h1.le.not_gt,fun h1 => lt_of_le_of_ne (not_lt.1 h1) h.symm⟩
  cases s <;> simp only [fall, fallLeft, fallRight, flip h₁, flip h₂, flip h₁', flip h₂']
  all_goals
    by_cases p₁ : r₁ < T <;> by_cases p₂ : r₂ < T <;> have q₁ := p₁ <;> have q₂ := p₂ <;> rw [o₁] at q₁ <;> rw [o₂] at q₂ <;>
      simp only [p₁, p₂, q₁, q₂, ite_true, ite_false, not_true_eq_false, not_false_eq_true]
    · constructor <;> intro h
      · first | (have := o'.1 (by linarith); linarith) | (have := o.1 (by linarith); linarith)
      · first | (have := o'.2 (by linarith); linarith) | (have := o.2 (by linarith); linarith)
    · constructor <;> intro h <;> linarith [not_lt.1 p₂, not_lt.1 q₂, p₁, q₁]
    · constructor <;> intro h <;> linarith [not_lt.1 p₁, not_lt.1 q₁, p₂, q₂]
    · constructor <;> intro h
      · first | (have := o'.1 (by linarith); linarith) | (have := o.1 (by linarith); linarith)
      · first | (have := o'.2 (by linarith); linarith) | (have := o.2 (by linarith); linarith)
end Fall

/-- The target is an inner position; the source is a position, and the sides begin at the source. -/
theorem start_facts (R : Ready v D V) {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) :
    (0 < aimOf p ∧ aimOf p < perimOf p) ∧ (0 ≤ srcOf p ∧ srcOf p < perimOf p) ∧ srcOf p ≠ aimOf p ∧ ∀ s, sideVal (path p) s 0 = fall s (perimOf p) (aimOf p) (srcOf p) := by
  obtain ⟨hl,hL⟩ := len_pos R hp
  have h0 : ∀ s, 0 < sideVal (path p) s 0 := fun s => R.sides.pos b p s 0 hp (by simpa using hl)
  have e : sideVal (path p) .left 0 + sideVal (path p) .right 0 = perimOf p := rfl
  have a := h0 .left
  have b' := h0 .right
  have hA : 0 < aimOf p ∧ aimOf p < perimOf p := by
    obtain ⟨d,c,h1,-⟩ := R.land.aim b p hp
    exact (here_rim R h1).2 rfl p hp
  have hS : 0 ≤ srcOf p ∧ srcOf p < perimOf p := by
    by_cases h : sourceOf p = 0
    · simp only [srcOf, h, zero_mul]; exact ⟨le_rfl,hL⟩
    · obtain ⟨d,c,h1,-⟩ := R.land.source b p hp h
      have := (here_rim R h1).2 rfl p hp
      exact ⟨this.1.le,this.2⟩
  have key : aimOf p = srcOf p + sideVal (path p) .left 0 ∨ aimOf p = srcOf p + sideVal (path p) .left 0 - perimOf p := by
    have c1 : sideOf p 0 0 = sideVal (path p) .left 0 := rfl
    have u1 : (sourceOf p + sideOf p 0 0 / perimOf p) * perimOf p = srcOf p + sideVal (path p) .left 0 := by
      rw [add_mul, div_mul_cancel₀ _ hL.ne']; rfl
    have hf : (Int.fract (sourceOf p + sideOf p 0 0 / perimOf p)) * perimOf p = srcOf p + sideVal (path p) .left 0 - (⌊sourceOf p + sideOf p 0 0 / perimOf p⌋ : ℝ) * perimOf p := by
      rw [Int.fract, sub_mul, u1]
    have g1 : aimOf p = srcOf p + sideVal (path p) .left 0 - (⌊sourceOf p + sideOf p 0 0 / perimOf p⌋ : ℝ) * perimOf p := hf
    set N := ⌊sourceOf p + sideOf p 0 0 / perimOf p⌋
    have n0 : N < 2 := by
      by_contra hn
      have : (2:ℝ) ≤ N := by exact_mod_cast not_lt.1 hn
      nlinarith [hA.1]
    have n1 : -1 < N := by
      by_contra hn
      have : (N:ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hn
      nlinarith [hA.2]
    obtain h | h : N = 0 ∨ N = 1 := by omega
    · left; rw [g1, h]; simp
    · right; rw [g1, h]; simp
  refine ⟨hA,hS,by rcases key with k | k <;> intro h <;> linarith,fun s => ?_⟩
  cases s <;> simp only [fall, fallLeft, fallRight] <;> rcases key with k | k <;> split_ifs <;> linarith

end CriticalFK.P2190
