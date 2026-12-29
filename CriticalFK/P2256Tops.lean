import CriticalFK.P2256Seen
import CriticalFK.P2256List
import CriticalFK.P2254

/-! P2256, part 8: the active slot as the place `length + 1` of a side (`ExtA`), and the arcs of labels on such a prolonged side (`Tops`): at a mark at which the passage ends (`tops_end`), at a later mark (`tops_mark`), after a later jump which changes this side (`tops_jump`).
In the first and the third case the active slot may be labelled, then it continues the arc; the ends of the arcs are equal to `length + 2` or far from it. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P2180 (Con)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)} {X : ℕ → List ℕ} {s : F14.Side}

/-- The labels of `S` on the side `s`, prolonged by the target (place 0) and the active slot (place `length + 1`). -/
def ExtA (b : SlotFrame) (s : F14.Side) (S : List (ℕ × ℕ)) (k d : ℤ) : Prop := Ext b s S k d ∨ (k = (b.sideList s).length + 1 ∧ Has S b.active d)

/-- Ends of an arc on a prolonged side at the cut `t`. -/
structure QT (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (t : MosaicTime) (lo hi : ℕ → ℤ) : Prop where
  len : Clear p.scale fun j => hi j - lo j
  top : Clear p.scale hi
  below : ∀ u, Wn p ω h m n t u → (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j) → Clear p.scale fun j => hi j - lw p ω h m n s t u j - 1
  up : Clear p.scale fun j => lw p ω h m n s t t j + 2 - hi j
  le : ∀ᶠ j in atTop, hi j ≤ lw p ω h m n s t t j + 2

/-- **The labels on a prolonged side** are finitely many arcs. -/
def Tops (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (s : F14.Side) (t : MosaicTime) : Prop :=
  ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Runs (QT p ω h m n s t) τ fun j k d => AtS p ω h m n t j fun z => ExtA z.frame s (S j) k d

/-- T is read from the side s at the cut t, from the place u on, with the numbers `length + 1 - place`. -/
def Eats (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (t : MosaicTime) (T : ℕ → List (ℕ × ℕ)) : Prop := ∃ u : ℕ → ℤ,
  (∀ᶠ j in atTop, u j ≤ lw p ω h m n s t t j + 1) ∧ (∀ lo hi, QT p ω h m n s t lo hi → Clear p.scale fun j => hi j - u j) ∧
  ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ v b : ℕ, (v, b) ∈ T j ↔ (b = 0 ∧ v = z.frame.active) ∨ (0 < b ∧
      u j ≤ (z.frame.sideList s).length + 1 - b ∧ (((z.frame.sideList s).length + 1 - b = (0 : ℤ) ∧ v = z.frame.target) ∨
        ∃ k : ℕ, k + b = (z.frame.sideList s).length ∧ (z.frame.sideList s)[k]? = some v))

/-- **What is read from a prolonged side** lies in long arcs, which reach the number 0 if they come near it. -/
theorem Tops.whole (hP : Tendsto p.scale atTop atTop) {t : MosaicTime} {T : ℕ → List (ℕ × ℕ)} (A : Tops p ω h m S n s t) (hl : Live p ω h m n t) (B : Eats p ω h m n s t T) : Whole p.scale S T := by
  obtain ⟨τ, hτ, a⟩ := A
  obtain ⟨u, hu, hc, hT⟩ := B
  refine ⟨-τ, by omega, (a.bwd (u := fun j => lw p ω h m n s t t j + 1) (v := fun _ => 0) (w := fun j => lw p ω h m n s t t j + 2 - u j) fun lo hi q => ⟨?_, ?_⟩).congr ?_⟩
  · filter_upwards [hl, hT, hu] with j ⟨c, z, k2, k3, k4⟩ k5 k6 b d
    rw [AtS.iff k4, lw_len, sideLen_eq k4]
    rw [lw_len, sideLen_eq k4] at k6
    constructor
    · rintro ⟨⟨k7, k0⟩, k8⟩
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le k0
      rcases k7 with (⟨k7, e, k9, k10⟩ | ⟨q, v, e, k7, k9, k10, k11⟩) | ⟨k7, e, k9, k10⟩
      · exact ⟨e, b, ⟨_, k10, (k5 z k4 _ b).2 (.inr ⟨by omega, by omega, .inl ⟨k7, rfl⟩⟩)⟩, k9, rfl⟩
      · have := (List.getElem?_eq_some_iff.1 k10).1
        exact ⟨e, b, ⟨v, k11, (k5 z k4 _ b).2 (.inr ⟨by omega, by omega, .inr ⟨q, by omega, k10⟩⟩)⟩, k9, rfl⟩
      · exact ⟨e, b, ⟨_, k10, (k5 z k4 _ b).2 (.inl ⟨by omega, rfl⟩)⟩, k9, rfl⟩
    · rintro ⟨d, b, ⟨v, k7, k8⟩, rfl, rfl⟩
      rcases (k5 z k4 v b).1 k8 with ⟨rfl, rfl⟩ | ⟨k0, k9, k10⟩
      · exact ⟨⟨.inr ⟨by push_cast; omega, d, rfl, k7⟩, by simp⟩, by push_cast; omega⟩
      · refine ⟨⟨.inl ?_, by omega⟩, by omega⟩
        rcases k10 with ⟨k10, rfl⟩ | ⟨k, k10, k11⟩
        · exact .inl ⟨k10, d, rfl, k7⟩
        · exact .inr ⟨k, v, d, by omega, rfl, k11, k7⟩
  · exact (q.len.min hP (hc _ _ q)).congr (q.le.mono fun j hj => by dsimp only; omega)
  · exact (clear_max hP q.up (clear_const le_rfl)).congr (.of_forall fun j => by omega)

/-- The active slot is on no side. -/
theorem active_side {b : SlotFrame} (hb : b.Valid) {s : F14.Side} {k : ℕ} (h1 : (b.sideList s)[k]? = some b.active) : False := by
  have h4 := List.mem_of_getElem? h1
  unfold SlotFrame.Valid SlotFrame.slots at hb
  cases s <;> simp [SlotFrame.sideList] at hb h4 <;> grind

/-- The active slot at a later cut is new, if the least lengths of both sides up to this cut are not their last lengths. -/
theorem act_new {t t' : MosaicTime} (hl : Live p ω h m n t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j)
    (ne : ∀ s, ∀ᶠ j in atTop, lw p ω h m n s t t' j ≠ lw p ω h m n s t' t' j) :
    ∀ᶠ j in atTop, ∀ z w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some w → w.frame.active ∉ z.disk.boundary := by
  filter_upwards [hl, hlt, ne .left, ne .right] with j ⟨c, z', h1, h2, _⟩ h3 h4 h5 z w hz hw hm
  obtain ⟨s, hs⟩ := top_old h1 h2 h3 hz hw hm
  obtain ⟨r, hr⟩ : ∃ r, stp p ω h m n t' j = r + 1 := ⟨stp p ω h m n t' j - 1, by omega⟩
  have k1 := top_low h1 h2 (k := r) (by omega) hz (hr ▸ hw) hs
  have k2 : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n t' j) s = (w.frame.sideList s).length := by
    rw [hr, low_succ (by omega), sideLen_eq (hr ▸ hw)]
    exact min_eq_right k1.le
  have k3 : lw p ω h m n s t t' j = lw p ω h m n s t' t' j := by
    rw [lw_len, sideLen_eq hw, ← k2]; rfl
  cases s
  · exact h4 k3
  · exact h5 k3

variable (E : Gem p ω h m)
include E

/-- **A mark at which the passage ends**, on the side s of the labels. -/
theorem tops_end {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) (hu' : Late u) {t' : MosaicTime} (he : Early t')
    (ht : ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n t' j) : Tops p ω h m (made p ω h m n t u s0) n s0 t' := by
  have P := E.gen.scale
  have hm := List.mem_of_getElem? hi
  have G := sweep_states E.gen.env hi
  have hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n u j := G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h
  have W : Wn p ω h m n t u := ⟨.sweep_first hm, .sweep_last hm, hlt.mono fun j h => h.le⟩
  have hn : Here p ω n := G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩
  have hl : Live p ω h m n t := G.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, z, h1, h2, h3⟩
  have hl' : Live p ω h m n u := G.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, w, h1, h2, h4⟩
  have ne := fun s => last_ne E hn W.fst W.lst hu' hlt s
  have U := Wn.one (p := p) (ω := ω) (m := m) W.lst
  have el' : ∀ᶠ j in atTop, lw p ω h m n s0 t' t' j = lw p ω h m n s0 u u j := ht.mono fun j hj => by rw [lw_len, lw_len, hj]
  refine ⟨-1, .inr rfl, .one (lo := fun j => lw p ω h m n s0 t u j + 1) (hi := fun j => lw p ω h m n s0 u u j + 2) (c := fun j => lw p ω h m n s0 u u j + 1) ⟨?_, ?_, fun v V hv => ?_, ?_, ?_⟩ ?_⟩
  · refine (clear_succ P (lows_clear (s := s0) E.gen hn U W) ((ne s0).mono fun j hj => by omega)).congr (.of_forall fun j => by ring)
  · exact lw_top E.gen hn s0 U 2
  · have C := Wn.one (p := p) (ω := ω) (m := m) V.fst
    refine (clear_succ P (lows_clear (s := s0) E.gen hn C V) ((first_ne E hn V.fst V.lst he hv s0).mono fun j hj => by omega)).congr (el'.mono fun j hj => by rw [hj]; ring)
  · exact (clear_const (c := 0) le_rfl).congr (el'.mono fun j hj => by rw [hj]; ring)
  · exact el'.mono fun j hj => by rw [hj]
  · filter_upwards [G, act_new hl hlt ne, ht] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 k d
    rw [AtS.iff (h7 ▸ h4), ExtA, ext_sweep h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4), lw_len, sideLen_eq h4, made, newLabels_eq h3 h4]
    have h8 : low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s0 ≤ (w.frame.sideList s0).length := by rw [← sideLen_eq h4]; exact low_le h5.le le_rfl s0
    have h9 : ∀ d : ℤ, Has ((sideLabels w.frame s0).filter fun a => a.1 ∉ z.disk.boundary) w.frame.active d ↔ d = 0 := fun d => by
      constructor
      · rintro ⟨e, rfl, he⟩
        rcases mem_sideLabels.1 (List.mem_filter.1 he).1 with ⟨r, -⟩ | ⟨q, -, r⟩
        · exact_mod_cast r
        · exact (active_side (valid_state h1 h2 h4).2.1 r).elim
      · rintro rfl
        exact ⟨0, rfl, List.mem_filter.2 ⟨mem_sideLabels.2 (.inl ⟨rfl, rfl⟩), by simpa using h6 z w h3 h4⟩⟩
    rw [h9]
    change _ ↔ (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s0 : ℤ) + 1 ≤ k ∧ _
    simp only [true_and]
    omega

/-- **A later mark**: the active slot is new. -/
theorem tops_mark {t t' : MosaicTime} (A : Own p ω h m X S n t) (ht : IsCut h n t') (hl : Live p ω h m n t') (h2 : Late t')
    (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) (s : F14.Side) : Tops p ω h m S n s t' ∧ ∀ᶠ j in atTop, AtS p ω h m n t' j fun z => z.frame.active ∉ Lb (S j) := by
  have P := E.gen.scale
  have hn : Here p ω n := live_here hl
  have W : Wn p ω h m n t t' := ⟨A.mine.anch.cut, ht, hlt.mono fun j h => h.le⟩
  have U := Wn.one (p := p) (ω := ω) (m := m) ht
  have ne := fun s => last_ne E hn W.fst W.lst h2 hlt s
  have new : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some z → z.frame.active ∉ Lb (S j) := by
    filter_upwards [act_new A.mine.anch.live hlt ne, A.mine.anch.old, A.mine.anch.live, hlt] with j k1 k2 ⟨c, y, k3, k4, k5⟩ k6 z hz hm
    exact k1 y z k5 hz (old_later k3 k6.le k5 hz ((AtS.iff k5).1 k2) ((mem_boundary (valid_state k3 k4 hz)).2 (.inl rfl)) hm)
  refine ⟨?_, by filter_upwards [new, hl] with j k1 ⟨_, z, _, _, k2⟩; exact ⟨z, k2, k1 z k2⟩⟩
  have key : ∀ᶠ j in atTop, ∀ s k d, AtS p ω h m n t' j (fun z => Ext z.frame s (S j) k d) ↔ AtS p ω h m n t j (fun z => Ext z.frame s (S j) k d) ∧ k < lw p ω h m n s t t' j + 1 := by
    filter_upwards [A.mine.anch.live, hl, W.le, A.mine.anch.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6 s k d
    rw [AtS.iff h3, AtS.iff h4, ext_later h1 h2 h5 h3 h4 ((AtS.iff h3).1 h6)]
    rfl
  obtain ⟨τ, hτ, a⟩ := A.arcs s
  refine ⟨τ, hτ, (a.lt (w := fun j => lw p ω h m n s t t' j + 1) fun lo hi q => ?_).congr ?_⟩
  · have q' := q.move E hn W
    have le : ∀ᶠ j in atTop, lw p ω h m n s t t' j < lw p ω h m n s t' t' j := by
      filter_upwards [ne s, W.le] with j k1 k2
      refine lt_of_le_of_ne ?_ k1
      rw [lw_len]; exact Int.ofNat_le.2 (low_le (x := p.finite j ω) (n := n) k2 le_rfl s)
    refine ⟨q'.base.len, q'.base.top, fun v V hv => q'.base.below _ _ V, ?_, le.mono fun j hj => by omega⟩
    exact (clear_succ P (q'.dn _ _ U) (le.mono fun j hj => by omega)).congr (.of_forall fun j => by ring)
  · filter_upwards [key, new, hl] with j k1 k2 ⟨c, z, _, _, k3⟩ k d
    rw [← k1, AtS.iff k3, AtS.iff k3, ExtA, or_iff_left]
    rintro ⟨-, e, -, h4⟩
    exact k2 z k3 (List.mem_map.2 ⟨_, h4, rfl⟩)

/-- **After a jump which changes the side s.** -/
theorem tops_jump {i : ℕ} (A : Own p ω h m X S n (.beforeJump i)) (J : Turn p ω h m n s i) (hl : Live p ω h m n (.afterJump i))
    (one : ∀ᶠ j in atTop, ∀ s', s' ≠ s → lw p ω h m n s' (.beforeJump i) (.beforeJump i) j = lw p ω h m n s' (.afterJump i) (.afterJump i) j) : Tops p ω h m S n s (.afterJump i) ∧
    ∀ᶠ j in atTop, ∀ y z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some y → mosaicState (p.finite j ω) n (stp p ω h m n (.afterJump i) j) = some z →
      (z.frame.active ∈ Lb (S j) → (y.frame.sideList s)[(z.frame.sideList s).length]? = some z.frame.active) := by
  have P := E.gen.scale
  have hn : Here p ω n := live_here hl
  have B := Wn.one (p := p) (ω := ω) (m := m) J.before
  have C := Wn.one (p := p) (ω := ω) (m := m) J.after
  have LL := fun W W' => lows_clear (s := s) E.gen hn (t := .beforeJump i) (u := .beforeJump i) (t' := .afterJump i) (u' := .afterJump i) W W'
  -- the difference of the lengths is large
  have gap : ∀ᶠ j in atTop, (lw p ω h m n s (.afterJump i) (.afterJump i) j + 2 ≤ lw p ω h m n s (.beforeJump i) (.beforeJump i) j) ∨ lw p ω h m n s (.beforeJump i) (.beforeJump i) j < lw p ω h m n s (.afterJump i) (.afterJump i) j := by
    rcases LL B C with h1 | ⟨c, hc, h1⟩
    · filter_upwards [h1, J.moves] with j a b; right; omega
    · filter_upwards [h1.eventually_const_lt (half_lt_self hc), P.eventually_gt_atTop (4 / c)] with j a b
      left
      rw [div_lt_iff₀ hc] at b
      have p0 : 0 < p.scale j := by nlinarith
      rw [lt_div_iff₀ p0] at a
      have : (2:ℝ) < ((lw p ω h m n s (.beforeJump i) (.beforeJump i) j - lw p ω h m n s (.afterJump i) (.afterJump i) j : ℤ) : ℝ) := lt_of_le_of_lt (by linarith) a
      have : (2 : ℤ) < lw p ω h m n s (.beforeJump i) (.beforeJump i) j - lw p ω h m n s (.afterJump i) (.afterJump i) j := by exact_mod_cast this
      omega
  have key : ∀ᶠ j in atTop, ∀ y z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some y → mosaicState (p.finite j ω) n (stp p ω h m n (.afterJump i) j) = some z →
      (z.frame.active ∈ Lb (S j) → (y.frame.sideList s)[(z.frame.sideList s).length]? = some z.frame.active) ∧
      ∀ k d, ExtA z.frame s (S j) k d ↔ Ext y.frame s (S j) k d ∧ k < (z.frame.sideList s).length + 2 := by
    filter_upwards [A.mine.anch.live, A.mine.anch.old, J.next, gap, one] with j ⟨c, y', k1, k2, k3⟩ k4 k5 k6 k7 y z hy hz
    cases k3.symm.trans hy
    have old := (AtS.iff hy).1 k4
    rw [k5] at hz
    set l := stp p ω h m n (.beforeJump i) j with hl0
    have hlen : ∀ s, lw p ω h m n s (.beforeJump i) (.beforeJump i) j = (y'.frame.sideList s).length := fun s => by rw [lw_len, sideLen_eq hy]
    have hlen' : ∀ s, lw p ω h m n s (.afterJump i) (.afterJump i) j = (z.frame.sideList s).length := fun s => by rw [lw_len, sideLen_eq (k5 ▸ hz)]
    simp only [hlen, hlen'] at k6 k7
    have lo : ∀ s, low (p.finite j ω) n l (l+1) s = min (y'.frame.sideList s).length (z.frame.sideList s).length := fun s => by
      rw [low_succ le_rfl, low_self, sideLen_eq hy, sideLen_eq hz]
    -- an old active slot
    have olda : z.frame.active ∈ Lb (S j) → (y'.frame.sideList s)[(z.frame.sideList s).length]? = some z.frame.active := fun hm => by
      have hb := old_later k1 (Nat.le_succ l) hy hz old ((mem_boundary (valid_state k1 k2 hz)).2 (.inl rfl)) hm
      obtain ⟨s', hs'⟩ := top_old k1 k2 (Nat.lt_succ_self l) hy hz hb
      by_cases e : s' = s
      · subst e; exact hs'
      · have h1 := (List.getElem?_eq_some_iff.1 hs').1
        have := k7 s' e
        omega
    refine ⟨olda, fun k d => ?_⟩
    rw [ExtA, ext_later k1 k2 (Nat.le_succ l) hy hz old, lo]
    have rng : Ext y'.frame s (S j) k d → k < (y'.frame.sideList s).length + 1 := by
      rintro (⟨rfl, -⟩ | h)
      · omega
      · have := rel_nonneg h; omega
    rcases k6 with k6 | k6
    · have top : (y'.frame.sideList s)[(z.frame.sideList s).length]? = some z.frame.active :=
        low_top k1 k2 le_rfl hy hy hz (by rw [low_self, sideLen_eq hy]; omega) (by omega)
      have e1 : Has (S j) z.frame.active d ↔ Ext y'.frame s (S j) ((z.frame.sideList s).length + 1) d := by
        unfold P2254.Ext
        rw [or_iff_right (by rintro ⟨h, -⟩; omega), add_sub_cancel_right, rel_nat]
        constructor
        · exact fun h => ⟨_, top, h⟩
        · rintro ⟨v, h1, h2⟩; cases top.symm.trans h1; exact h2
      constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h1⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨e1.1 h1, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : k = (z.frame.sideList s).length + 1
        · subst h3; exact .inr ⟨rfl, e1.2 h1⟩
        · exact .inl ⟨h1, by omega⟩
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨-, e, -, h1⟩)
        · exact ⟨h1, by omega⟩
        · have := (List.getElem?_eq_some_iff.1 (olda (List.mem_map.2 ⟨_, h1, rfl⟩))).1
          omega
      · rintro ⟨h1, h2⟩
        have := rng h1
        exact .inl ⟨h1, by omega⟩
  refine ⟨?_, by filter_upwards [key] with j k1 y z hy hz using (k1 y z hy hz).1⟩
  obtain ⟨τ, hτ, a⟩ := A.arcs s
  refine ⟨τ, hτ, (a.lt (w := fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + 2) fun lo hi q => ?_).congr ?_⟩
  · have L := q.land i J (.of_forall fun _ => le_rfl)
    have x1 : Clear p.scale fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + 2 - lo j :=
      (clear_succ P (q.base.above _ _ C) (L.mono fun j hj => by omega)).congr (.of_forall fun j => by ring)
    have x2 : Clear p.scale fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + 2 - hi j :=
      (clear_succ P (q.dn _ _ C) (L.mono fun j hj => by omega)).congr (.of_forall fun j => by ring)
    refine ⟨(q.base.len.min P x1).congr (.of_forall fun j => by omega), q.base.top.min P (lw_top E.gen hn s C 2), fun v V hv => ?_, ?_, .of_forall fun j => min_le_right _ _⟩
    · refine ((q.base.below _ _ V).min P (clear_succ P (lows_clear (s := s) E.gen hn C V) ((first_ne E hn J.after V.lst trivial hv s).mono fun j hj => by omega))).congr (.of_forall fun j => by omega)
    · exact (clear_max P x2 (clear_const le_rfl)).congr (.of_forall fun j => by omega)
  · filter_upwards [key, A.mine.anch.live, hl] with j k1 ⟨c, y, _, _, k3⟩ ⟨c', z, _, _, k4⟩ k d
    rw [AtS.iff k3, AtS.iff k4, (k1 y z k3 k4).2, lw_len, sideLen_eq k4]

end CriticalFK.P2256
