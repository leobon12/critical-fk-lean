import CriticalFK.P1930Raw
import CriticalFK.P1504Slots

/-! P1930, the buffers of an ordinary sample clause by clause, as `P1488.Stage.Ok` asks for them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01

variable {e : PassageCase} {r P : ℝ} {y : TargetedSample} {q : Charge}

theorem Raw.up (h : Raw e r P y q) (he : e.regime.Valid) (a : ℝ) : a*P < (a + e.regime.inset)*P :=
  mul_lt_mul_of_pos_right (by linarith [(reals he).2.2.2.2]) h.hP
theorem Raw.down (h : Raw e r P y q) (he : e.regime.Valid) (a : ℝ) : (a - e.regime.inset)*P < a*P :=
  mul_lt_mul_of_pos_right (by linarith [(reals he).2.2.2.2]) h.hP

theorem Raw.central (h : Raw e r P y q) (he : e.regime.Valid) (j : ℤ) (a : Fin 2) (hj : |j| ≤ innerCut e r) :
    |((y.trace.path (y.base + j) a - y.trace.path y.base a : ℤ) : ℝ)| < (e.regime.v : ℝ)/5*P := by
  have h2 := of_sup (of_sup h.b1 (i := j) (Finset.mem_Icc.2 (abs_le.1 hj))) (Finset.mem_univ a)
  rw [Nat.cast_natAbs, Int.cast_abs] at h2
  exact h2.trans (h.down he _)

theorem Raw.long (h : Raw e r P y q) (he : e.regime.Valid) : helperOuterCut e r ≤ q.run.trace.steps.length := by
  by_contra h1
  have b5 := h.b5
  rw [ite_eq_left (not_le.1 h1), Nat.cast_zero] at b5
  obtain ⟨v0, v1, -, v3, v4⟩ := reals he
  exact absurd b5 (not_lt.2 (mul_pos (by linarith) h.hP).le)

theorem Raw.helper (h : Raw e r P y q) (he : e.regime.Valid) (j : ℕ) (a : Fin 2) (hj : j ≤ helperInner e r) :
    |(q.run.trace.path j a : ℝ)| < (e.regime.v : ℝ)/5*P := by
  have h2 := of_sup (of_sup h.b2 (i := j) (Finset.mem_range.2 (by omega))) (Finset.mem_univ a)
  rw [Nat.cast_natAbs, Int.cast_abs,
    P1504.run_path q.run q.tail (hj.trans ((cuts_le he h.hr).2.2.trans (h.long he)))] at h2
  exact h2.trans (h.down he _)

theorem Raw.shift (h : Raw e r P y q) (he : e.regime.Valid) : |(q.offset : ℝ)| < (e.regime.v : ℝ)/10*P :=
  h.b3.trans (h.down he _)

theorem Raw.intact (h : Raw e r P y q) (he : e.regime.Valid) : 0 < q.before.margin (y.offspring e r) q.slot true := by
  obtain ⟨v0, v1, -, -, v4⟩ := reals he
  exact_mod_cast (mul_pos (by linarith) h.hP).trans h.b8

theorem Raw.notWall (h : Raw e r P y q) (hh : e.hasHelper = true) : (y.aperture e r).kind ≠ .initialWall := by
  rcases h.kind with h | ⟨-, h⟩ <;> rw [h]
  · exact (kind_ne hh).2.2
  · decide

theorem Raw.clear_aux (h : Raw e r P y q) (hh : e.hasHelper = true) :
    ((e.regime.exterior : ℝ) + e.regime.inset)*P < (leastOn
      (if e.half.forward then y.base + outerCut e r true else (y.aperture e r).step + 1)
      (if e.half.forward then (y.aperture e r).step else y.base - outerCut e r false)
      (fun u => y.trace.height u - y.trace.label y.base e.half.coordinate)
      (⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1) : ℤ) ∧
    ((e.regime.exterior : ℝ) + e.regime.inset)*P < (leastOn
      (if e.half.forward then y.base + outerCut e r true else (y.aperture e r).step + 1)
      (if e.half.forward then (y.aperture e r).step else y.base - outerCut e r false)
      (fun u => y.trace.label y.base e.half.coordinate - y.trace.floor u)
      (⌈((e.regime.exterior : ℝ) + e.regime.inset + 1) * P⌉ + 1) : ℤ) := by
  have c0 := h.b4 0
  have c1 := h.b4 1
  have hw : ¬ (targetedView e r y).aperture.kind = .initialWall := h.notWall hh
  unfold buffersOf at c0 c1
  rw [ite_eq_right (not_not.2 h.fits)] at c0 c1
  dsimp only at c0 c1
  rw [ite_eq_right (by decide), ite_eq_right (kind_ne hh).2.1, ite_eq_left rfl, ite_eq_right hw] at c0
  rw [ite_eq_right (by decide), ite_eq_right (kind_ne hh).2.1, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hw] at c1
  exact ⟨c0, c1⟩

theorem Raw.clear (h : Raw e r P y q) (he : e.regime.Valid) (hh : e.hasHelper = true) (u : ℕ)
    (h1 : (if e.half.forward then y.base + outerCut e r true else (y.aperture e r).step + 1) ≤ u)
    (h2 : u ≤ (if e.half.forward then (y.aperture e r).step else y.base - outerCut e r false)) :
    (e.regime.exterior : ℝ)*P < ((y.trace.height u - y.trace.label y.base e.half.coordinate : ℤ) : ℝ) ∧
    (e.regime.exterior : ℝ)*P < ((y.trace.label y.base e.half.coordinate - y.trace.floor u : ℤ) : ℝ) :=
  ⟨(h.up he _).trans (of_least (h.clear_aux hh).1 h1 h2), (h.up he _).trans (of_least (h.clear_aux hh).2 h1 h2)⟩

theorem Raw.ends_aux (h : Raw e r P y q) (hh : e.hasHelper = true) :
    let ends := fun u => min |y.trace.label y.base e.half.coordinate - y.trace.height u|
      |y.trace.label y.base e.half.coordinate - y.trace.floor u|
    ((e.regime.exterior : ℝ) + e.regime.inset)*P < ((if (y.aperture e r).kind = .survivor then ends (y.aperture e r).step
      else min (ends (y.aperture e r).step) (ends ((y.aperture e r).step+1)) : ℤ) : ℝ) := by
  have c2 := h.b4 2
  have hw : ¬ (targetedView e r y).aperture.kind = .initialWall := h.notWall hh
  unfold buffersOf at c2
  rw [ite_eq_right (not_not.2 h.fits)] at c2
  dsimp only at c2
  rw [ite_eq_right (by decide), ite_eq_right (kind_ne hh).2.1, ite_eq_right (by decide), ite_eq_right (by decide)] at c2
  simp only [hw, false_or] at c2
  exact c2

theorem Raw.ends (h : Raw e r P y q) (he : e.regime.Valid) (hh : e.hasHelper = true) (u : ℕ)
    (hu : u = (y.aperture e r).step ∨ (u = (y.aperture e r).step + 1 ∧ (y.aperture e r).kind ≠ .survivor)) :
    (e.regime.exterior : ℝ)*P < |((y.trace.label y.base e.half.coordinate - y.trace.height u : ℤ) : ℝ)| ∧
    (e.regime.exterior : ℝ)*P < |((y.trace.label y.base e.half.coordinate - y.trace.floor u : ℤ) : ℝ)| := by
  have c2 := h.ends_aux hh
  dsimp only at c2
  have key : ((e.regime.exterior : ℝ) + e.regime.inset)*P < ((min |y.trace.label y.base e.half.coordinate - y.trace.height u|
      |y.trace.label y.base e.half.coordinate - y.trace.floor u| : ℤ) : ℝ) := by
    by_cases hs : (y.aperture e r).kind = .survivor
    · rw [ite_eq_left hs] at c2
      obtain rfl : u = (y.aperture e r).step := hu.elim id fun h => absurd hs h.2
      exact c2
    · rw [ite_eq_right hs] at c2
      rcases hu with rfl | ⟨rfl, -⟩
      · exact c2.trans_le (Int.cast_le.2 (min_le_left _ _))
      · exact c2.trans_le (Int.cast_le.2 (min_le_right _ _))
  rw [Int.cast_min, lt_min_iff, Int.cast_abs, Int.cast_abs] at key
  exact ⟨(h.up he _).trans key.1, (h.up he _).trans key.2⟩

theorem Raw.width (h : Raw e r P y q) (he : e.regime.Valid) (u : ℕ) (h1 : y.base - outerCut e r false ≤ u)
    (h2 : u ≤ y.base + outerCut e r true) :
    (e.regime.exterior : ℝ)*P + 2*(recordBound e P : ℝ) < ((y.trace.height u - y.trace.floor u : ℤ) : ℝ) := by
  have c3 := h.b4 3
  unfold buffersOf at c3
  rw [ite_eq_right (not_not.2 h.fits)] at c3
  dsimp only at c3
  rw [ite_eq_left rfl] at c3
  change _ < ((leastOn (y.base - outerCut e r false) (y.base + outerCut e r true)
    (fun u => y.trace.height u - y.trace.floor u) 0 - 2 * recordBound e P : ℤ) : ℝ) at c3
  rw [Int.cast_sub] at c3
  have h3 := h.up he e.regime.exterior
  refine of_least (d := 0) (f := fun u => y.trace.height u - y.trace.floor u) ?_ h1 h2
  push_cast at c3
  linarith

theorem Raw.helperWidth (h : Raw e r P y q) (he : e.regime.Valid) (u : ℕ) (hu : u ≤ helperOuterCut e r) :
    (e.regime.separation : ℝ)*P + 2*(recordBound e P : ℝ) < ((q.run.trace.height u - q.run.trace.floor u : ℤ) : ℝ) := by
  have b5 := h.b5
  rw [ite_eq_right (not_lt.2 (h.long he))] at b5
  refine of_least (lo := 0) ?_ (Nat.zero_le u) hu (d := 0) (f := fun u => q.run.trace.height u - q.run.trace.floor u)
  generalize leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0 = m at b5 ⊢
  obtain ⟨v0, v1, -, v3, v4⟩ := reals he
  have h0 : (0:ℝ) < ((m - 2 * recordBound e P).toNat : ℕ) := (mul_pos (by linarith) h.hP).trans b5
  have h1 : (((m - 2 * recordBound e P).toNat : ℕ) : ℤ) = m - 2 * recordBound e P := by
    have : 0 < (m - 2 * recordBound e P).toNat := by exact_mod_cast h0
    omega
  rw [← Int.cast_natCast, h1] at b5
  have h3 := h.up he e.regime.separation
  push_cast at b5
  linarith

theorem Raw.cuts (h : Raw e r P y q) (he : e.regime.Valid) :
    outerCut e r false < y.base ∧ y.base + outerCut e r true < y.trace.steps.length := by
  have g : ∀ {a : ℚ}, 0 ≤ a → (⌊(a:ℝ)*r⌋₊ : ℝ) ≤ a*r := fun h1 =>
    Nat.floor_le (mul_nonneg (by exact_mod_cast h1) h.hr.le)
  have g0 : (outerCut e r false : ℝ) ≤ e.regime.outerBefore * r := g (he.1.trans (he.2.1.trans_le (min_le_left _ _))).le
  have g1 : (outerCut e r true : ℝ) ≤ e.regime.outerAfter * r := g (he.1.trans (he.2.1.trans_le (min_le_right _ _))).le
  constructor
  · exact_mod_cast g0.trans_lt h.b6
  · have : (y.base : ℝ) + outerCut e r true < y.trace.steps.length := by linarith [h.b7]
    exact_mod_cast this

end CriticalFK.P1930
