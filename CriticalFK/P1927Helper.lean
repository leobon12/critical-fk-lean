import CriticalFK.P1927Inner

/-! P1927, kind `.negative`: the two helpers as a `Duo`, from the end of the omitted first part on; the omitted part by hand. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem slot_per {T : EmbeddedDisk M} (z : ℤ) : slotAt T (z + T.filling.1) = slotAt T z := by unfold slotAt; rw [Int.add_emod_right]

/-- In the ordinary sample the starting polygon and the disk in use have the same perimeter. -/
theorem whole_per {W : Stage M} (hw : W.Whole) (h1 : DiskGeometry W.poly) (h2 : DiskGeometry W.used) (p1 : 0 < W.poly.filling.1) (p2 : 0 < W.used.filling.1) :
    W.poly.filling.1 = W.used.filling.1 := by
  have key : ∀ {T : EmbeddedDisk M}, DiskGeometry T → 0 < T.filling.1 → ∀ {z : ℤ} {q : ℕ}, slotAt T (z + q) = slotAt T z → T.filling.1 ∣ q := by
    intro T hT hp z q h
    have a1 := Int.emod_nonneg z (show (T.filling.1 : ℤ) ≠ 0 by omega)
    have a2 := Int.emod_lt_of_pos z (show 0 < (T.filling.1 : ℤ) by omega)
    have b1 := Int.emod_nonneg (z+q) (show (T.filling.1 : ℤ) ≠ 0 by omega)
    have b2 := Int.emod_lt_of_pos (z+q) (show 0 < (T.filling.1 : ℤ) by omega)
    obtain ⟨s, hs⟩ := sd_exists T (i := (z % T.filling.1).toNat) (by omega)
    have h3 := sd_inj hT (i := ((z+q) % T.filling.1).toNat) (by omega) (by omega) (show sd T _ = some s from h.trans hs) hs
    have h4 : (z + q) % (T.filling.1 : ℤ) = z % T.filling.1 := by omega
    have h5 := Int.emod_emod_of_dvd
    have h6 : (T.filling.1 : ℤ) ∣ (z + q) - z := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h4, sub_self, Int.zero_emod])
    rw [add_sub_cancel_left] at h6
    exact Int.natCast_dvd_natCast.1 h6
  apply Nat.dvd_antisymm
  · refine key h1 p1 (z := W.offset) ?_
    have a := hw.2.2 W.used.filling.1
    have b := hw.2.2 0
    rw [slot_per] at a
    rw [add_zero, add_zero] at b
    exact a.trans b.symm
  · refine key h2 p2 (z := W.slot) ?_
    have a := hw.2.2 W.poly.filling.1
    have b := hw.2.2 0
    rw [slot_per] at a
    rw [add_zero, add_zero] at b
    exact a.symm.trans b

variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord} (hb : Big e r P) {tw : Twins W W' e r P R}
  {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S) (hp : e.kind = .negative)
  (N : InnerNums W.run W'.run W.offset W'.offset (helperInner e r) (helperOuterCut e r) (recordBound e P) (osc e P) (dsp e P))

theorem ht_eq (T : SegmentTrace) (u : ℕ) : T.height u = T.path u 0 := rfl
theorem fl_eq (T : SegmentTrace) (u : ℕ) : T.floor u = -T.path u 1 - ((T.perimeter : ℤ) - 1) := rfl
theorem path_zero (T : SegmentTrace) (a : Fin 2) : T.path (0:ℕ) a = 0 := by simp [SegmentTrace.path]

theorem twice_small {e : PassageCase} {r P : ℝ} (hb : Big e r P) : 2 * (osc e P + dsp e P) ≤ seamNear e P := by
  have h2 : (osc e P : ℝ) ≤ (e.regime.v : ℝ)/5*P := Int.floor_le _
  have h3 : (dsp e P : ℝ) ≤ (e.regime.v : ℝ)/10*P := Int.floor_le _
  have h4 := hb.v0
  have h5 : (e.regime.v:ℝ)*P ≤ (seamNear e P : ℝ) := Nat.le_ceil _
  have : ((2 * (osc e P + dsp e P) : ℤ) : ℝ) ≤ ((seamNear e P : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

include hb H hp N

/-- Slots of the two starting polygons at the same signed distance from the label. -/
theorem poly_V {k : ℤ} (h : |k| ≤ recordBound e P) {j j' : ℕ} (hj : j < W.poly.filling.1) (hj' : j' < W'.poly.filling.1)
    (h1 : (j:ℤ) = W.offset + k ∨ (j:ℤ) = W.offset + k + W.poly.filling.1) (h1' : (j':ℤ) = W'.offset + k ∨ (j':ℤ) = W'.offset + k + W'.poly.filling.1)
    {s s'} (hs : sd W.poly j = some s) (hs' : sd W'.poly j' = some s') :
    V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) s s' := by
  have D := used_data tw.ok hb hp
  have D' := used_data tw.ok' hb hp
  have dl := D.left
  have dr := D.right
  have dl' := D'.left
  have dr' := D'.right
  have h' := abs_le.1 h
  have pe := N.per
  have pe' := N.per'
  rw [tw.ok.polyPerimeter] at pe
  rw [tw.ok'.polyPerimeter] at pe'
  have bd := bound_ge hb tw.regular
  have bn := hb.near
  by_cases hk : |k| ≤ seamFar e P
  · have h2 := abs_le.1 hk
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m:ℤ) = W.slot + k := ⟨(W.slot + k).toNat, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m : ℕ, (m:ℤ) = W'.slot + k := ⟨(W'.slot + k).toNat, by omega⟩
    exact used_V hb H hp hk hm hm' (((arc_int tw.ok hb hp hk hm).2.symm.trans (slot_at hj h1)).trans hs) (((arc_int tw.ok' hb hp hk hm').2.symm.trans (slot_at hj' h1')).trans hs')
  · have h2 := lt_abs.1 (not_le.1 hk)
    refine .inr (.inr ⟨?_, poly_cls hb H hp N hj' hs' fun κ hκ => by have := abs_le.1 hκ; omega⟩)
    have q := whole_per tw.whole tw.ok.polyGeo D.geo (by omega) (by omega)
    obtain ⟨m, h3, h4, h5⟩ : ∃ m : ℕ, m < W.used.filling.1 ∧ slotAt W.used (W.slot + k) = sd W.used m ∧ (seamFar e P : ℤ) + 1 ≤ |(m:ℤ) - W.slot| := by
      rcases lt_or_ge (W.slot + k) 0 with h6 | h6
      · exact ⟨(W.slot + k + W.used.filling.1).toNat, by omega, slot_at (by omega) (by omega), by rw [le_abs']; omega⟩
      · rcases lt_or_ge (W.slot + k) W.used.filling.1 with h7 | h7
        · exact ⟨(W.slot + k).toNat, by omega, slot_at (by omega) (by omega), by rw [le_abs']; omega⟩
        · refine ⟨(W.slot + k - W.used.filling.1).toNat, by omega, ?_, by rw [le_abs']; omega⟩
          rw [← slot_at (z := W.slot + k - W.used.filling.1) (by omega) (by omega)]
          have h8 := slot_per (T := W.used) (W.slot + k - W.used.filling.1)
          rwa [sub_add_cancel] at h8
    have h6 := tw.whole.2.2 k
    rw [slot_at hj h1, h4, hs] at h6
    rw [← sd_trace h6.symm]
    exact used_far hb h3 h5 (by omega) (by omega)

/-- During the omitted first part of the second helper: near, or a label away from the ends. -/
theorem inner_gap_cls {y j : ℕ} {s'} (hy : y ≤ helperInner e r) (hj : j < (W'.inner.state y).filling.1) (hs : sd (W'.inner.state y) j = some s') :
    Cls (W.near e r P) (RelS W W' e r P) (W'.Gap e r P) s' ∨
      osc e P + dsp e P - W'.offset - W'.run.perimeter + 1 ≤ W'.run.height y - j ∧ W'.run.height y - j < -W'.offset - dsp e P - osc e P := by
  have w := innerW tw.ok'
  have lg := tw.ok'.long
  have h2 := hb.helper2
  have o := abs_le.1 N.off
  have o' := abs_le.1 N.off'
  have pe' := N.per'
  have q0 := abs_le.1 (N.osc' y hy 0)
  have q1 := abs_le.1 (N.osc' y hy 1)
  have bd := bound_ge hb tw.regular
  have b1 := hb.small
  have b2 := hb.near
  have b3 := hb.osc0
  have b4 := hb.dsp0
  rcases w.prov (Nat.zero_le y) (by omega) hj hs with ⟨x, -, h3, t, h4, h5⟩ | ⟨i, h3, h4, h5⟩
  · exact .inl (.inl ⟨t, h4, inner_gap tw.ok' hb (by omega) h5⟩)
  · have pp := tw.ok'.polyPerimeter
    rw [inner0 tw.ok'] at h3 h4
    have e0 : W'.run.height 0 = 0 := by rw [ht_eq, path_zero]
    rw [ht_eq, fl_eq, e0] at h5
    by_cases h6 : osc e P + dsp e P - W'.offset - W'.run.perimeter + 1 ≤ -(i:ℤ) ∧ -(i:ℤ) < -W'.offset - dsp e P - osc e P
    · right
      rw [ht_eq]
      rcases h5 with ⟨rfl, rfl⟩ | ⟨-, h7, h8, h9⟩
      · rw [path_zero]; omega
      · rcases Nat.eq_zero_or_pos j with rfl | h10
        · have := h9 rfl; omega
        · have := h8 h10; omega
    · left
      obtain ⟨k, hk, hk2⟩ : ∃ k : ℤ, |k| ≤ 2 * (osc e P + dsp e P) ∧ ((i:ℤ) = W'.offset + k ∨ (i:ℤ) = W'.offset + k + W'.poly.filling.1) := by
        by_cases h7 : -(i:ℤ) < -W'.offset - dsp e P - osc e P
        · exact ⟨i - W'.offset - W'.poly.filling.1, by rw [abs_le]; omega, by omega⟩
        · exact ⟨i - W'.offset, by rw [abs_le]; omega, by omega⟩
      have D := used_data tw.ok hb hp
      have dl := D.left
      have dr := D.right
      have D' := used_data tw.ok' hb hp
      have dl' := D'.left
      have h2 := abs_le.1 hk
      have hkD : |k| ≤ seamFar e P := by rw [abs_le]; omega
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m:ℤ) = W.slot + k := ⟨(W.slot + k).toNat, by omega⟩
      obtain ⟨m', hm'⟩ : ∃ m : ℕ, (m:ℤ) = W'.slot + k := ⟨(W'.slot + k).toNat, by omega⟩
      obtain ⟨s, hs⟩ := sd_exists W.used (i := m) (by omega)
      refine (used_V hb H hp hkD hm hm' hs (((arc_int tw.ok' hb hp hkD hm').2.symm.trans (slot_at h3 hk2)).trans h4)).toNear H.disj ?_
      rw [← sd_trace hs]
      have tw2 := twice_small hb
      exact used_near hb (by omega) (by rwa [show (m:ℤ) - W.slot = k by omega]) (by omega) (by omega)

omit H hp in
/-- Labels away from the ends are kept during the omitted part. -/
theorem inner_old' (ok' : W'.Ok e r P) {y j : ℕ} {s'} (hy : y ≤ helperInner e r) (hs : sd (W'.inner.state y) j = some s')
    (h : osc e P + dsp e P - W'.offset - W'.run.perimeter + 1 ≤ W'.run.height y - j ∧ W'.run.height y - j < -W'.offset - dsp e P - osc e P) :
    ∃ i < W'.poly.filling.1, sd W'.poly i = some s' ∧ (i:ℤ) = j - W'.run.height y := by
  have o' := abs_le.1 N.off'
  have lg := ok'.long
  have h2 := hb.helper2
  have ps := (innerW ok').persist (Nat.zero_le y) (by omega) (L := W'.run.height y - j) fun x _ hx => by
    have q0 := abs_le.1 (N.osc' x (by omega) 0)
    have q1 := abs_le.1 (N.osc' x (by omega) 1)
    rw [ht_eq W'.run x, fl_eq W'.run x]; omega
  have b3 := hb.osc0
  rw [show (W'.run.height y - (W'.run.height y - j)).toNat = j by omega, hs, inner0 ok'] at ps
  have e0 : W'.run.height 0 = 0 := by rw [ht_eq, path_zero]
  rw [e0] at ps
  have pp := ok'.polyPerimeter
  exact ⟨_, by omega, ps.symm, by omega⟩

omit H hp in
theorem inner_old (ok : W.Ok e r P) {j : ℕ} {s} (hs : sd (W.inner.state (helperInner e r)) j = some s)
    (h : osc e P + dsp e P - W.offset - W.run.perimeter + 1 ≤ W.run.height (helperInner e r) - j ∧ W.run.height (helperInner e r) - j < -W.offset - dsp e P - osc e P) :
    ∃ i < W.poly.filling.1, sd W.poly i = some s ∧ (i:ℤ) = j - W.run.height (helperInner e r) := by
  have o' := abs_le.1 N.off
  have lg := ok.long
  have h2 := hb.helper2
  have ps := (innerW ok).persist (Nat.zero_le (helperInner e r)) (by omega) (L := W.run.height (helperInner e r) - j) fun x _ hx => by
    have q0 := abs_le.1 (N.osc x (by omega) 0)
    have q1 := abs_le.1 (N.osc x (by omega) 1)
    rw [ht_eq W.run x, fl_eq W.run x]; omega
  have b3 := hb.osc0
  rw [show (W.run.height (helperInner e r) - (W.run.height (helperInner e r) - j)).toNat = j by omega, hs, inner0 ok] at ps
  have e0 : W.run.height 0 = 0 := by rw [ht_eq, path_zero]
  rw [e0] at ps
  have pp := ok.polyPerimeter
  exact ⟨_, by omega, ps.symm, by omega⟩

/-- An edge which is used in the omitted part. -/
theorem inner_gap_side {y : ℕ} (hy : y < helperInner e r) {q'} (h1 : .inr q' ∈ range (W'.inner.state y).dart) (h2 : .inr q' ∉ range (W'.inner.state (y+1)).dart) :
    Cls (W.near e r P) (RelS W W' e r P) (W'.Gap e r P) (.inr q') := by
  have w := innerW tw.ok'
  have lg := tw.ok'.long
  have h3 := hb.helper2
  have o' := abs_le.1 N.off'
  have b3 := hb.osc0
  rcases behind (w.geo y (by omega)) (w.geo (y+1) (by omega)) h1 h2 with ⟨t, h3, h4⟩ | ⟨i, hi, h3⟩
  · exact .inl ⟨t, h3, inner_gap tw.ok' hb hy h4⟩
  · rcases inner_gap_cls hb H hp N hy.le hi h3 with h4 | h4
    · exact h4
    · have q0 := abs_le.1 (N.osc' y (by omega) 0)
      have q1 := abs_le.1 (N.osc' y (by omega) 1)
      have q0' := abs_le.1 (N.osc' (y+1) (by omega) 0)
      have q1' := abs_le.1 (N.osc' (y+1) (by omega) 1)
      exact (h2 (w.stays (x := y) (by omega) h3 (by rw [ht_eq] at h4 ⊢; rw [fl_eq] ; omega) (by rw [ht_eq] at h4; rw [ht_eq, fl_eq, ht_eq]; omega))).elim

end CriticalFK.P1927
