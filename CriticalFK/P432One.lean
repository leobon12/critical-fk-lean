import CriticalFK.P432CDef

/-! P432, part 25: in the sums over the beads only one bead counts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen afterBead beforeBead pointAt moveStart viewFrom)
open CriticalFK.P291 (Nice bank_atom bank_full bank_apply len_bank)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

/-! ## Lengths in one bead -/

theorem bank_pos {g : HField} (H : Nice g) (s : Side) {x : ℝ} (hx : 0 < x) : 0 < bank 2 g s (Ioc 0 x) :=
  (bank_full H s isOpen_Ioo (nonempty_Ioo.2 hx) fun _ h => h.1).trans_le (measure_mono Ioo_subset_Ioc_self)

theorem bank_Ioi (g : HField) (s : Side) : bank 2 g s (Ioi 0) = len 2 s g := by
  rw [len_bank]
  unfold S41.bank
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_self]

theorem bank_split (g : HField) (s : Side) {x : ℝ} (hx : 0 < x) : bank 2 g s (Ioc 0 x) + bank 2 g s (Ioi x) = len 2 s g := by
  rw [← bank_Ioi, ← measure_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hx.le]

theorem bank_lt {g : HField} (H : Nice g) (s : Side) (hf : len 2 s g < ⊤) {x : ℝ} (hx : 0 < x) : bank 2 g s (Ioc 0 x) < len 2 s g := by
  rw [← bank_split g s hx]
  have h1 : 0 < bank 2 g s (Ioi x) := bank_full H s isOpen_Ioi nonempty_Ioi fun y hy => hx.trans hy
  exact ENNReal.lt_add_right ((measure_mono Ioc_subset_Ioi_self).trans_lt ((bank_Ioi g s).trans_lt hf)).ne h1.ne'

theorem point_of {g : HField} (H : Nice g) (s : Side) (hf : len 2 s g < ⊤) {x : ℝ} (hx : 0 < x) :
    pointAt 2 s (bank 2 g s (Ioc 0 x)).toReal g = s.sign * x := by
  rw [P430.pointAt_eq]
  congr 1
  have hb := bank_lt H s hf hx
  have h0 := bank_pos H s hx
  have e : ENNReal.ofReal (bank 2 g s (Ioc 0 x)).toReal = bank 2 g s (Ioc 0 x) := ENNReal.ofReal_toReal (hb.trans hf).ne
  refine le_antisymm (csInf_le (P430.level_bdd _ _) ⟨hx, e.le⟩) (le_csInf ⟨x, hx, e.le⟩ fun y hy => ?_)
  by_contra! hyx
  have h1 : bank 2 g s (Ioc 0 x) ≤ bank 2 g s (Ioc 0 y) := e ▸ hy.2
  have h2 : bank 2 g s (Ioc 0 y) + bank 2 g s (Ioo y x) ≤ bank 2 g s (Ioc 0 x) := by
    rw [← measure_union (Set.disjoint_left.2 fun z hz hz' => not_lt.2 hz.2 hz'.1) measurableSet_Ioo]
    refine measure_mono (union_subset (Ioc_subset_Ioc_right hyx.le) fun z hz => ⟨hy.1.trans hz.1, hz.2.le⟩)
  have h3 : 0 < bank 2 g s (Ioo y x) := bank_full H s isOpen_Ioo (nonempty_Ioo.2 hyx) fun z hz => hy.1.trans hz.1
  have h4 : bank 2 g s (Ioc 0 y) < ⊤ := (measure_mono (Ioc_subset_Ioc_right hyx.le)).trans_lt (hb.trans hf)
  exact absurd (h2.trans h1) (not_le.2 (ENNReal.lt_add_right h4.ne h3.ne'))

theorem point_neg {g : HField} (hf : len 2 .left g < ⊤) {b : ℝ} (hb : 0 < b) (hb' : b < rl .left g) : pointAt 2 .left b g < 0 := by
  rw [P430.pointAt_eq]
  have h : ENNReal.ofReal b < bank 2 g .left (Ioi 0) := by
    rw [bank_Ioi, ← ENNReal.ofReal_toReal hf.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (hb.trans hb')).2 hb'
  have : IsFiniteMeasure (bank 2 g .left) := ⟨by rw [← len_bank]; exact hf⟩
  have h1 := (P430.q_mem h hb).1
  show Side.left.sign * _ < 0
  simp only [Side.sign]; linarith

/-! ## Order of the intervals -/

theorem pre_step {r : RawChain HField} (hr : Diff r) (s : Side) {i j : ℕ} (hi : (r i).isSome) (h : lab r i < lab r j) :
    pre r s i + len 2 s (fieldAt r i) ≤ pre r s j := by
  unfold pre
  have e : len 2 s (fieldAt r i) = ∑' k, if k = i then len 2 s (fieldAt r k) else 0 := by rw [tsum_eq_single i fun k hk => ite_eq_right hk, ite_eq_left rfl]
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_right fun h' => lt_irrefl _ h'.2, ite_eq_left rfl, ite_eq_left ⟨hi, h⟩, zero_add]
  · rw [ite_eq_right hk, add_zero]
    by_cases h1 : (r k).isSome ∧ lab r k < lab r i
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans h⟩]
    · rw [ite_eq_right h1]; exact zero_le

theorem post_step {r : RawChain HField} (hr : Diff r) (s : Side) {i j : ℕ} (hj : (r j).isSome) (h : lab r i < lab r j) :
    len 2 s (fieldAt r j) + chainLen 2 s (afterBead r j) ≤ chainLen 2 s (afterBead r i) := by
  rw [after_len, after_len]
  have e : len 2 s (fieldAt r j) = ∑' k, if k = j then len 2 s (fieldAt r k) else 0 := by rw [tsum_eq_single j fun k hk => ite_eq_right hk, ite_eq_left rfl]
  rw [e, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = j
  · subst hk
    rw [ite_eq_right (c := (r k).isSome ∧ lab r k < lab r k) fun h' => lt_irrefl _ h'.2, ite_eq_left rfl, ite_eq_left ⟨hj, h⟩, add_zero]
  · rw [ite_eq_right hk, zero_add]
    by_cases h1 : (r k).isSome ∧ lab r j < lab r k
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h.trans h1.2⟩]
    · rw [ite_eq_right h1]; exact zero_le

theorem Gd.pre_lt {r : RawChain HField} (H : Gd G r) (s : Side) (n : ℕ) : pre r s n < ⊤ := by rw [← before_len]; exact (H.before n).fin s

/-- A mark lies in only one interval. -/
theorem Gd.uniq (hG : Ok3 G) {r : RawChain HField} (H : Gd G r) (s : Side) {i j : ℕ} (hi : (r i).isSome) (hj : (r j).isSome) {b : ℝ}
    (h1 : tl hG s (plainBeads 2 (beforeBead r i)) < b ∧ b < tl hG s (plainBeads 2 (beforeBead r i)) + rl s (fieldAt r i))
    (h2 : tl hG s (plainBeads 2 (beforeBead r j)) < b ∧ b < tl hG s (plainBeads 2 (beforeBead r j)) + rl s (fieldAt r j)) : i = j := by
  have key : ∀ {i j : ℕ}, (r i).isSome → (r j).isSome → lab r i < lab r j →
      b < tl hG s (plainBeads 2 (beforeBead r i)) + rl s (fieldAt r i) → tl hG s (plainBeads 2 (beforeBead r j)) < b → False := fun {i j} hi hj hl k1 k2 => by
    rw [H.before_tl hG] at k1 k2
    have h3 := ENNReal.toReal_mono (H.pre_lt s j).ne (pre_step H.diff s hi hl)
    rw [ENNReal.toReal_add (H.pre_lt s i).ne (hG.fin _ (H.at hi) s).ne] at h3
    unfold rl at k1
    linarith
  rcases lt_trichotomy (lab r i) (lab r j) with h | h | h
  · exact (key hi hj h h1.2 h2.1).elim
  · exact H.diff i j hi hj h
  · exact (key hj hi h h2.2 h1.1).elim

theorem Gd.uniq_after (hG : Ok3 G) {r : RawChain HField} (H : Gd G r) (s : Side) {i j : ℕ} (hi : (r i).isSome) (hj : (r j).isSome) {b : ℝ}
    (h1 : tl hG s (plainBeads 2 (afterBead r i)) < b ∧ b < rl s (fieldAt r i) + tl hG s (plainBeads 2 (afterBead r i)))
    (h2 : tl hG s (plainBeads 2 (afterBead r j)) < b ∧ b < rl s (fieldAt r j) + tl hG s (plainBeads 2 (afterBead r j))) : i = j := by
  have key : ∀ {i j : ℕ}, (r i).isSome → (r j).isSome → lab r i < lab r j →
      tl hG s (plainBeads 2 (afterBead r i)) < b → b < rl s (fieldAt r j) + tl hG s (plainBeads 2 (afterBead r j)) → False := fun {i j} hi hj hl k1 k2 => by
    rw [tl_eq hG s (H.after _)] at k1 k2
    have h3 := ENNReal.toReal_mono ((H.after i).fin s).ne (post_step H.diff s hj hl)
    rw [ENNReal.toReal_add (hG.fin _ (H.at hj) s).ne ((H.after j).fin s).ne] at h3
    unfold rl at k2
    linarith
  rcases lt_trichotomy (lab r i) (lab r j) with h | h | h
  · exact (key hi hj h h1.1 h2.2).elim
  · exact H.diff i j hi hj h
  · exact (key hj hi h h2.1 h1.2).elim

/-! ## The first side with its mark -/

variable {F : ℝ × Cn × Cn → ℝ≥0∞} {S : HField × Curve → Cn × Cn}

/-- The bead with the mark `b` and the line `Z`. -/
def Eb (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (S : HField × Curve → Cn × Cn) (q : ((ℝ × ℝ) × Curve) × Cn × HField × Cn) : ℝ≥0∞ :=
  if q.2.2.1 ∈ G ∧ q.1.1.1 < M * rl .right q.2.2.1 ∧ tl hG .left q.2.1 < q.1.1.2 ∧ q.1.1.2 < tl hG .left q.2.1 + rl .left q.2.2.1 then
    F (rl .right q.2.2.1, S (viewFrom 2 (q.1.1.2 - tl hG .left q.2.1) q.2.2.1, q.1.2)) else 0

theorem inv_Eb (hG : Ok3 G) (M : ℝ) : DInv (Eb hG M F S) := by
  intro y A B a ha h
  have h1 := hG.inv.dil a ha h
  unfold Eb
  dsimp only
  by_cases hh : h ∈ G
  · rw [rl_dil hG .right hh ha, rl_dil hG .left hh ha]
    by_cases k : y.1.1 < M * rl .right h ∧ tl hG .left A < y.1.2 ∧ y.1.2 < tl hG .left A + rl .left h
    · rw [ite_eq_left ⟨h1.2 hh, k⟩, ite_eq_left ⟨hh, k⟩, view_dil (hG.inv.nice h hh) (point_neg (hG.fin h hh .left) (sub_pos.2 k.2.1) (by linarith [k.2.2])) ha]
    · rw [ite_eq_right fun k' => k k'.2, ite_eq_right fun k' => k k'.2]
  · rw [ite_eq_right fun k => hh (h1.1 k.1), ite_eq_right fun k => hh k.1]

theorem Eb_val (hG : Ok3 G) (M : ℝ) {r : RawChain HField} (H : Gd G r) {n : ℕ} (hn : (r n).isSome) {ρ b : ℝ} {Z : Curve}
    (hb : tl hG .left (plainBeads 2 (beforeBead r n)) < b ∧ b < tl hG .left (plainBeads 2 (beforeBead r n)) + rl .left (fieldAt r n)) :
    pal (Eb hG M F S) (((ρ, b), Z), plainBeads 2 r) = if ρ < M * rl .right (fieldAt r n) then
      F (rl .right (fieldAt r n), S (viewFrom 2 (b - tl hG .left (plainBeads 2 (beforeBead r n))) (fieldAt r n), Z)) else 0 := by
  rw [pal_eq (inv_Eb hG M) _ (H.cod hG.toOk), pick_single _ r hn fun j hj hjn => ?_]
  · unfold Eb
    dsimp only
    by_cases k : ρ < M * rl .right (fieldAt r n)
    · rw [ite_eq_left ⟨H.at hn, k, hb⟩, ite_eq_left k]
    · rw [ite_eq_right fun k' => k k'.2.1, ite_eq_right k]
  · unfold Eb
    exact ite_eq_right fun k => hjn (H.uniq hG .left hj hn k.2.2 hb)

/-- Outside the total length there is nothing. -/
theorem Eb_zero (hG : Ok3 G) (M : ℝ) {r : RawChain HField} (H : Gd G r) {ρ b : ℝ} {Z : Curve} (hb : ¬(0 < b ∧ b < tl hG .left (plainBeads 2 r))) :
    pal (Eb hG M F S) (((ρ, b), Z), plainBeads 2 r) = 0 := by
  rw [pal_eq (inv_Eb hG M) _ (H.cod hG.toOk)]
  unfold pick
  simp only [elim_ite]
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  split_ifs with hn
  · unfold Eb
    refine ite_eq_right fun k => hb ⟨lt_of_le_of_lt ENNReal.toReal_nonneg k.2.2.1, ?_⟩
    rw [H.split hG .left hn]
    have : 0 ≤ tl hG .left (plainBeads 2 (afterBead r n)) := ENNReal.toReal_nonneg
    linarith [k.2.2.2]
  · rfl

/-! ## The second side -/

theorem Uc_val (hG : Ok3 G) (M : ℝ) {r r' : RawChain HField} (H : Gd G r) (H' : Gd G r') {m n : ℕ} (hm : (r m).isSome) (hn : (r' n).isSome) {b t : ℝ}
    (hb : tl hG .right (plainBeads 2 (beforeBead r' n)) < b ∧ b < tl hG .right (plainBeads 2 (beforeBead r' n)) + rl .right (fieldAt r' n))
    (ht : tt hG (fieldAt r m) (plainBeads 2 (afterBead r m)) (plainBeads 2 (afterBead r' n)) = t) (h0 : 0 < t) (h1 : t < rl .right (fieldAt r m)) :
    Uc hG M F ((plainBeads 2 r, plainBeads 2 r'), b) = if b < M * t then
      F (t, jn (moveStart 2 .right t (fieldAt r m), plainBeads 2 (afterBead r m)), plainBeads 2 (afterBead r' n)) else 0 := by
  -- the inner sum
  have key : ∀ j, (r j).isSome → E1 hG M F ((plainBeads 2 r', b), plainBeads 2 (beforeBead r j), fieldAt r j, plainBeads 2 (afterBead r j)) =
      Fv hG F (fieldAt r j) (plainBeads 2 (afterBead r j)) (plainBeads 2 (afterBead r' n)) *
        if b < M * tt hG (fieldAt r j) (plainBeads 2 (afterBead r j)) (plainBeads 2 (afterBead r' n)) then 1 else 0 := fun j hj => by
    unfold E1
    dsimp only
    rw [pal_eq (inv_E2 hG M) _ (H'.cod hG.toOk), pick_single _ r' hn fun i hi hin => ?_]
    · unfold E2
      dsimp only
      rw [ite_eq_left (H'.at hn)]
      by_cases k : b < M * tt hG (fieldAt r j) (plainBeads 2 (afterBead r j)) (plainBeads 2 (afterBead r' n))
      · rw [ite_eq_left ⟨hb.1, hb.2, k⟩, ite_eq_left k]
      · rw [ite_eq_right fun k' => k k'.2.2, ite_eq_right k]
    · unfold E2
      dsimp only
      rw [ite_eq_left (H'.at hi), ite_eq_right fun k => hin (H'.uniq hG .right hi hn ⟨k.1, k.2.1⟩ hb), mul_zero]
  unfold Uc
  dsimp only
  rw [pal_eq (inv_E1 hG M) _ (H.cod hG.toOk), pick_single _ r hm fun j hj hjm => ?_]
  · rw [key m hm, ht]
    unfold Fv
    rw [ht, ite_eq_left ⟨H.at hm, h0, h1⟩]
    by_cases k : b < M * t
    · rw [ite_eq_left k, ite_eq_left k, mul_one]
    · rw [ite_eq_right k, ite_eq_right k, mul_zero]
  · rw [key j hj]
    have : Fv hG F (fieldAt r j) (plainBeads 2 (afterBead r j)) (plainBeads 2 (afterBead r' n)) = 0 := by
      unfold Fv
      refine ite_eq_right fun k => hjm (H.uniq_after hG .right (b := tl hG .left (plainBeads 2 (afterBead r' n))) hj hm ?_ ?_)
      · have k1 := k.2.1; have k2 := k.2.2
        unfold tt at k1 k2
        exact ⟨by linarith, by linarith⟩
      · unfold tt at ht
        exact ⟨by linarith, by linarith⟩
    rw [this, zero_mul]

theorem Uc_zero (hG : Ok3 G) (M : ℝ) {r r' : RawChain HField} (H : Gd G r) (H' : Gd G r') {b : ℝ} (hb : ¬(0 < b ∧ b < tl hG .right (plainBeads 2 r'))) :
    Uc hG M F ((plainBeads 2 r, plainBeads 2 r'), b) = 0 := by
  have key : ∀ q, E1 hG M F ((plainBeads 2 r', b), q) = 0 := fun q => by
    unfold E1
    dsimp only
    rw [pal_eq (inv_E2 hG M) _ (H'.cod hG.toOk)]
    unfold pick
    simp only [elim_ite]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    split_ifs with hn
    · unfold E2
      dsimp only
      rw [ite_eq_right (c := tl hG .right (plainBeads 2 (beforeBead r' n)) < b ∧ _) fun k => hb ⟨lt_of_le_of_lt ENNReal.toReal_nonneg k.1, ?_⟩, mul_zero, ite_self]
      rw [H'.split hG .right hn]
      have : 0 ≤ tl hG .right (plainBeads 2 (afterBead r' n)) := ENNReal.toReal_nonneg
      linarith [k.2.1]
    · rfl
  unfold Uc
  dsimp only
  rw [pal_eq (inv_E1 hG M) _ (H.cod hG.toOk)]
  unfold pick
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  simp only [key]
  cases r n <;> rfl

end CriticalFK.P432
