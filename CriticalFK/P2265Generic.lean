import CriticalFK.P2254Clear

/-! P2265, part 1, for `P2181.Gap5`: relations between readings of a caller which can not hold. `Up n o`: the reading o was fixed before the caller n began (constant, or a reading at its parent).
`far_rim`: the length of a bridge child is not near o + e (length of the rim of n). `far_act`: if one side has a strict new minimum at the cut t, then the sum of both sides at t is not near o + e (length of the rim). `Big`: at least of the order of the scale. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1680 P2254

/-! ### Numbers of the order of the scale -/

/-- At least of the order of the scale. -/
def Big (P : ℕ → ℝ) (w : ℕ → ℤ) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ * P j ≤ w j

section big
variable {P : ℕ → ℝ} {w y y' : ℕ → ℤ}

theorem Big.mono (h : Big P w) (e : ∀ᶠ j in atTop, w j ≤ y j) : Big P y := by
  obtain ⟨δ, h0, h⟩ := h
  exact ⟨δ, h0, by filter_upwards [h, e] with j a b; exact a.trans (by exact_mod_cast b)⟩

theorem Big.min (hP : Tendsto P atTop atTop) (h : Big P y) (h' : Big P y') : Big P fun j => min (y j) (y' j) := by
  obtain ⟨δ, h0, h⟩ := h
  obtain ⟨δ', h0', h'⟩ := h'
  refine ⟨Min.min δ δ', lt_min h0 h0', ?_⟩
  filter_upwards [h, h', hP.eventually_gt_atTop 0] with j a b c
  push_cast
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) c.le).trans a) ((mul_le_mul_of_nonneg_right (min_le_right _ _) c.le).trans b)

theorem Big.pos (hP : Tendsto P atTop atTop) (h : Big P w) : ∀ᶠ j in atTop, 0 < w j := by
  obtain ⟨δ, h0, h⟩ := h
  filter_upwards [h, hP.eventually_gt_atTop 0] with j a b
  exact_mod_cast (mul_pos h0 b).trans_le a

theorem Big.of_lim (hP : Tendsto P atTop atTop) {c : ℝ} (hc : 0 < c) (h : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c)) : Big P y := by
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hc)), hP.eventually_gt_atTop 0] with j h1 h2
  exact ((lt_div_iff₀ h2).1 h1).le

theorem Big.one : ∃ w : ℕ → ℤ, Big P w := by
  refine ⟨fun j => ⌈P j⌉, 1, one_pos, .of_forall fun j => ?_⟩
  rw [one_mul]; exact Int.le_ceil _

/-- A tame reading which is not fixed is large. -/
theorem Big.of_tame (hP : Tendsto P atTop atTop) (h : Tame P y) (h0 : ¬ Fixed y) : Big P fun j => |y j| := by
  rcases h with h | ⟨c, hc, h⟩
  · exact (h0 h).elim
  · refine .of_lim hP (abs_pos.2 hc) (h.abs.congr' ?_)
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [abs_div, abs_of_pos hj]; push_cast; rfl

/-- Finitely many conditions. -/
theorem Big.all (hP : Tendsto P atTop atTop) {ι : Type} (L : List ι) {Y : ι → ℕ → ℤ} (h : ∀ i ∈ L, Big P (Y i)) : ∃ w, Big P w ∧ ∀ᶠ j in atTop, ∀ i ∈ L, w j ≤ Y i j := by
  induction L with
  | nil => obtain ⟨w, hw⟩ := Big.one; exact ⟨w, hw, by simp⟩
  | cons a L ih =>
    obtain ⟨w, hw, h1⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨_, hw.min hP (h a List.mem_cons_self), ?_⟩
    filter_upwards [h1] with j h1 i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h1 i hi)

/-- A condition which is asked for only if q holds. -/
theorem Big.cond {q : ℕ → Prop} (hq : Fixed q) (h : (∀ᶠ j in atTop, q j) → Big P y) : ∃ w, Big P w ∧ ∀ᶠ j in atTop, q j → w j ≤ y j := by
  obtain ⟨t, ht⟩ := hq
  by_cases h0 : t
  · exact ⟨y, h (ht.mono fun j hj => hj ▸ h0), .of_forall fun _ _ => le_rfl⟩
  · obtain ⟨w, hw⟩ := Big.one
    exact ⟨w, hw, ht.mono fun j hj h => (h0 (hj ▸ h)).elim⟩
end big

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' n₁ : S12.Address} {h : ℕ}

/-- The reading o was fixed before the caller n began. -/
def Up (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (o : ℕ → ℤ) : Prop := Fixed o ∨ ∃ n₁, Parent p ω h m n₁ n ∧ K0 p ω h m n₁ o

theorem Up.congr {o o' : ℕ → ℤ} (H : Up p ω h m n o) (e : ∀ᶠ j in atTop, o j = o' j) : Up p ω h m n o' :=
  H.imp (fun ⟨c, hc⟩ => ⟨c, by filter_upwards [hc, e] with j a b; rw [← b, a]⟩) fun ⟨n₁, a, b⟩ => ⟨n₁, a, b.congr e⟩

theorem Up.addc {o : ℕ → ℤ} (H : Up p ω h m n o) (c : ℤ) : Up p ω h m n fun j => o j + c :=
  H.imp (fun ⟨d, hd⟩ => ⟨d + c, by filter_upwards [hd] with j a; rw [a]⟩) fun ⟨n₁, a, b⟩ => ⟨n₁, a, b.addc c⟩

theorem Up.here {o : ℕ → ℤ} (H : Up p ω h m n o) : K0 p ω h m n o := by
  rcases H with ⟨c, hc⟩ | ⟨n₁, ⟨i, r, h1, h2, h3, h4⟩, h5⟩
  · exact (Seen.const n c).congr (hc.mono fun j hj => hj.symm)
  · exact .up h1 h2 h3 h5 h4

variable (E : Gen p ω h m)
include E

/-- The length of the rim is a reading at the caller. -/
theorem rim_here (hn : Here p ω n) : K0 p ω h m n fun j => rimLen (p.finite j ω) n :=
  (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev E.site.ready hn).mono fun j hj => hj.1.symm)

theorem rim_lows (hn : Here p ω n) : ∀ᶠ j in atTop, rimLen (p.finite j ω) n = lw p ω h m n .left .start .start j + lw p ω h m n .right .start .start j + 2 :=
  (rim_ev E.site.ready hn).mono fun j hj => by simp only [lw, start_side]; exact hj.1

theorem low_big (hn : Here p ω n) {s : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u) : Big p.scale (lw p ω h m n s t u) := by
  obtain ⟨c, h1, h2⟩ := E.pos n s t u hn W
  exact .of_lim E.scale h1 h2

/-- **The length of a bridge child.** -/
theorem far_rim (H : Parent p ω h m n n') {o : ℕ → ℤ} (ho : Up p ω h m n o) (e₁ : ℤ) {e : ℤ} (he : e ≠ 0) :
    ¬ Fixed fun j => o j + e₁ * rimLen (p.finite j ω) n + e * rimLen (p.finite j ω) n' := by
  intro h0
  have hn := H.here.1
  obtain ⟨l, hl, hlim⟩ := rim_limit E.site.ready H.here.2
  obtain ⟨i, r, hr, ha, hj, hb⟩ := H
  have hd := born_designated E.site.ready (h := h) (n := n) (n' := n') (i := i) (hb.mono fun j ⟨z, e, s, k, h1, _⟩ => ⟨z, e, h1⟩)
  have cb : IsCut h n (.beforeJump i) := .before hr ha hj
  have ca : IsCut h n (.afterJump i) := .after hr ha hj
  have len : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = lw p ω h m n .left (.beforeJump i) (.beforeJump i) j + lw p ω h m n .right (.beforeJump i) (.beforeJump i) j -
      lw p ω h m n .left (.afterJump i) (.afterJump i) j - lw p ω h m n .right (.afterJump i) (.afterJump i) j - 2 := by
    filter_upwards [hd, hb] with j h1 ⟨z, e, s, k, ⟨⟨hz, he⟩, c, _, hc⟩, hs⟩
    have h2 := bridge_length hz he hs
    have h3 := (step_lengths hz he).1 s k hs
    simp only [lw, lowAt, low_self]
    rw [after_eq h1, rimLen_eq hc, P505.detachedCaller_disk, h3]
    omega
  have Q : Parts p ω h m n (fun j => o j + e₁ * rimLen (p.finite j ω) n + e * rimLen (p.finite j ω) n')
      [(e₁, .left, .start, .start), (e₁, .right, .start, .start), (e, .left, .beforeJump i, .beforeJump i), (e, .right, .beforeJump i, .beforeJump i),
        (-e, .left, .afterJump i, .afterJump i), (-e, .right, .afterJump i, .afterJump i)] 0 fun j => o j + (2 * e₁ - 2 * e) := by
    refine ⟨by simp [IsCut.start, cb, ca], ?_, ho.addc _⟩
    filter_upwards [len, rim_lows E hn] with j h1 h2
    rw [h1, h2]; simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  obtain ⟨-, v, d, hs, hc⟩ := no_rel E hn Q h0
  have W1 := fun s => hs s _ _ (.one cb)
  have W2 := fun s => hs s _ _ (.one ca)
  obtain ⟨s, hne⟩ : ∃ s, limLow h m (path v) s (.beforeJump i) (.beforeJump i) ≠ limLow h m (path v) s (.afterJump i) (.afterJump i) := by
    by_contra h1
    push Not at h1
    have h2 := ((((W1 .left).2.add (W1 .right).2).sub (W2 .left).2).sub (W2 .right).2).sub ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop E.scale)
    rw [h1, h1] at h2
    have h3 := tendsto_nhds_unique hlim (h2.congr' (len.mono fun j hj => by dsimp only; rw [hj]; push_cast; ring))
    linarith
  have k1 := hc s _ (W1 s).1.ne'
  have k2 := hc s _ (W2 s).1.ne'
  rw [Finset.sum_filter] at k1 k2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_six] at k1 k2
  by_cases h1 : limLow h m (path v) s (.beforeJump i) (.beforeJump i) = sideVal (path v) s 0
  · have h2 : limLow h m (path v) s (.afterJump i) (.afterJump i) ≠ sideVal (path v) s 0 := fun h => hne (h1.trans h.symm)
    cases s <;> simp [start_low, h2, h2.symm, hne] at k2 <;> exact he k2
  · have h1' : sideVal (path v) s 0 ≠ limLow h m (path v) s (.beforeJump i) (.beforeJump i) := fun h => h1 h.symm
    cases s <;> simp [start_low, h1, h1', hne.symm] at k1 <;> exact he k1

/-- **The rim at a strict new minimum of the side s.** -/
theorem far_act (hn : Here p ω n) {o : ℕ → ℤ} (ho : Up p ω h m n o) (e₁ : ℤ) {e : ℤ} (he : e ≠ 0) {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side)
    (hs : ∀ᶠ j in atTop, lw p ω h m n s t t j < lw p ω h m n s .start .start j) :
    ¬ Fixed fun j => o j + e₁ * rimLen (p.finite j ω) n + e * (lw p ω h m n .left t t j + lw p ω h m n .right t t j + 2) := by
  intro h0
  have Q : Parts p ω h m n (fun j => o j + e₁ * rimLen (p.finite j ω) n + e * (lw p ω h m n .left t t j + lw p ω h m n .right t t j + 2))
      [(e₁, .left, .start, .start), (e₁, .right, .start, .start), (e, .left, t, t), (e, .right, t, t)] 0 fun j => o j + (2 * e₁ + 2 * e) := by
    refine ⟨by simp [IsCut.start, ht], ?_, ho.addc _⟩
    filter_upwards [rim_lows E hn] with j h2
    rw [h2]; simp only [lowsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  obtain ⟨-, v, d, hs', hc⟩ := no_rel E hn Q h0
  have W1 := hs' s _ _ (.one ht)
  have W0 := hs' s _ _ (.one .start)
  have k1 := hc s _ W1.1.ne'
  rw [Finset.sum_filter] at k1
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_four] at k1
  by_cases h1 : limLow h m (path v) s t t = sideVal (path v) s 0
  · have h2 := E.eqv n s t t .start .start hn (.one ht) (.one .start) _ W1.2 (by rw [h1, ← start_low (h := h) (m := m)]; exact W0.2)
    obtain ⟨j, a, b⟩ := (h2.and hs).exists
    omega
  · have h1' : sideVal (path v) s 0 ≠ limLow h m (path v) s t t := fun h => h1 h.symm
    cases s <;> simp [start_low, h1, h1'] at k1 <;> exact he k1

/-- A side with a strict new minimum lost a long part. -/
theorem drop_big (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) (hs : ∀ᶠ j in atTop, lw p ω h m n s t t j < lw p ω h m n s .start .start j) :
    Big p.scale fun j => lw p ω h m n s .start .start j - lw p ω h m n s t t j := by
  rcases (lows_clear E hn (s := s) (.one .start) (.one ht)).len E.scale with h1 | h1
  · obtain ⟨j, a, b⟩ := (h1.and hs).exists
    omega
  · exact h1

end CriticalFK.P2265
