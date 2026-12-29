import CriticalFK.I01DefsActual10Ordinary
import CriticalFK.P580Shape
import CriticalFK.P1504Slots

/-! P1930, reading of an ordinary sample: its charge and its buffers as they stand in `S20.Buffered`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01

theorem of_least {lo hi : ℕ} {f : ℕ → ℤ} {d : ℤ} {c : ℝ} (h : c < leastOn lo hi f d) {u : ℕ} (h1 : lo ≤ u) (h2 : u ≤ hi) :
    c < f u := by
  have hu : u ∈ Finset.Icc lo hi := Finset.mem_Icc.2 ⟨h1, h2⟩
  unfold leastOn at h
  rw [dite_eq_left ⟨u, hu⟩] at h
  exact h.trans_le (by exact_mod_cast Finset.inf'_le f hu)

theorem of_sup {ι : Type*} {S : Finset ι} {f : ι → ℕ} {c : ℝ} (h : ((S.sup f : ℕ) : ℝ) < c) {i : ι} (hi : i ∈ S) :
    (f i : ℝ) < c := lt_of_le_of_lt (by exact_mod_cast Finset.le_sup hi) h

/-- The charge of an ordinary sample. -/
theorem charge_read {e : PassageCase} {r : ℝ} {y : TargetedSample} {q : Charge} (h : (targetedView e r y).charge = some q) :
    ∃ x E, y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate) = some x ∧
      reroot (y.offspring e r).2 y.source = some E ∧ (y.offspring e r).1 ≠ 0 ∧
      q = ⟨y.aperture e r, x, initialPolygons (y.offspring e r), ⟨[], y.offspring e r, y.source,
        targetedTrace ⟨(y.offspring e r).1, E⟩ y.innerTarget y.innerCoins⟩, y.tail, x⟩ := by
  unfold targetedView at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, E, hE, h⟩ := h
  split_ifs at h with h0
  exact ⟨x, E, hx, hE, by omega, (Option.some.inj h).symm⟩

theorem cuts_le {e : PassageCase} (he : e.regime.Valid) {r : ℝ} (hr : 0 < r) :
    innerCut e r ≤ outerCut e r false ∧ innerCut e r ≤ outerCut e r true ∧ helperInner e r ≤ helperOuterCut e r := by
  obtain ⟨-, h1, -, h2, -⟩ := he
  obtain ⟨h1, h3⟩ := lt_min_iff.1 h1
  have key : ∀ {a b : ℚ}, a < b → ⌊(a : ℝ)*r⌋₊ ≤ ⌊(b : ℝ)*r⌋₊ := fun h =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hr.le)
  exact ⟨key h1, key h3, key h2⟩

/-- The inequalities of `S20.Buffered` for a sample with a helper, with the inset. -/
structure Raw (e : PassageCase) (r P : ℝ) (y : TargetedSample) (q : Charge) : Prop where
  hr : 0 < r
  hP : 0 < P
  charge : (targetedView e r y).charge = some q
  kind : (y.aperture e r).kind = e.kind ∨ (e.kind = .negative ∧ (y.aperture e r).kind = .survivor)
  b1 : (((Finset.Icc (-(innerCut e r : ℤ)) (innerCut e r)).sup fun j => (Finset.univ : Finset (Fin 2)).sup fun a =>
    (y.trace.path (y.base + j) a - y.trace.path y.base a).natAbs : ℕ) : ℝ) < ((e.regime.v : ℝ)/5 - e.regime.inset)*P
  b2 : (((Finset.range (helperInner e r + 1)).sup fun j => (Finset.univ : Finset (Fin 2)).sup fun a =>
    (q.run.path q.tail j a).natAbs : ℕ) : ℝ) < ((e.regime.v : ℝ)/5 - e.regime.inset)*P
  b3 : |(q.offset : ℝ)| < ((e.regime.v : ℝ)/10 - e.regime.inset)*P
  b4 : ∀ i, ((e.regime.exterior : ℝ) + e.regime.inset)*P <
    ((buffersOf e r P 0 (targetedView e r y)).outerClearance i : ℝ)
  fits : (targetedView e r y).Fits e
  b8 : ((e.regime.D : ℝ) + e.regime.inset)*P < (q.before.margin (y.offspring e r) q.slot true : ℝ)
  b5 : ((e.regime.separation : ℝ) + e.regime.inset)*P < ((if q.run.trace.steps.length < helperOuterCut e r then 0 else
    (leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0 - 2 * recordBound e P).toNat : ℕ) : ℝ)
  b6 : (e.regime.outerBefore : ℝ)*r < y.base
  b7 : (y.base : ℝ) + (e.regime.outerAfter : ℝ)*r < y.trace.steps.length

theorem kind_ne {e : PassageCase} (hh : e.hasHelper = true) :
    (e.kind = .positive ∨ e.kind = .negative) ∧ e.kind ≠ .none ∧ e.kind ≠ .initialWall := by
  have h : e.kind = .positive ∨ e.kind = .negative := by simpa [PassageCase.hasHelper] using hh
  refine ⟨h, ?_, ?_⟩ <;> rcases h with h | h <;> rw [h] <;> decide

/-- The rational cutoffs as real numbers. -/
theorem reals {e : PassageCase} (he : e.regime.Valid) : (0:ℝ) < e.regime.v ∧ 20*(e.regime.v:ℝ) < e.regime.D ∧
    10*(e.regime.D:ℝ) < e.regime.exterior ∧ 2*(e.regime.D:ℝ) < e.regime.separation ∧ (0:ℝ) < e.regime.inset := by
  obtain ⟨-, -, -, -, v0, vD, Dx, Ds, i0, -⟩ := he
  exact ⟨by exact_mod_cast v0, by exact_mod_cast vD, by exact_mod_cast Dx, by exact_mod_cast Ds, by exact_mod_cast i0⟩

theorem raw_of {e : PassageCase} (he : e.regime.Valid) (hh : e.hasHelper = true) {r P : ℝ} {y : TargetedSample}
    (hy : y ∈ targetedBuffered e r P) : ∃ q, Raw e r P y q := by
  obtain ⟨-, hk0, hk1⟩ := kind_ne hh
  change S20.Buffered _ _ _ _ _ _ _ at hy
  rw [hh, show decide (e.kind ≠ .none) = true by simpa using hk0] at hy
  by_cases hf : (targetedView e r y).Fits e
  swap
  · unfold buffersOf at hy
    rw [ite_eq_left hf] at hy
    obtain ⟨-, -, -, -, v0, vD, Dx, -, i0, -⟩ := he
    exact absurd hy (failedBuffers_fail _ (by linarith) i0.le r P hy.2.1 _ _ _)
  obtain ⟨hf1, hf2⟩ := id hf
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hf2 hh)
  obtain ⟨hr, hP, b1, b2, b4, b5, -, b6, b7⟩ := hy
  obtain ⟨b2, b3⟩ := b2 rfl
  obtain ⟨-, b8, b5⟩ := b5 rfl
  refine ⟨q, hr, hP, hq, ?_, ?_, ?_, ?_, b4, hf, ?_, ?_, ?_, ?_⟩
  · change (if (y.aperture e r).kind = .survivor then _ else (y.aperture e r).kind) = _ at hf1
    split_ifs at hf1 with h
    · exact .inr ⟨hf1.symm, h⟩
    · exact .inl hf1
  · unfold buffersOf at b1; rw [ite_eq_right (not_not.2 hf)] at b1; exact b1
  · unfold buffersOf at b2; rw [ite_eq_right (not_not.2 hf)] at b2
    simp only [hh, ite_true, hq, Option.map_some, Option.getD_some] at b2; exact b2
  · unfold buffersOf at b3; rw [ite_eq_right (not_not.2 hf)] at b3
    simp only [hh, ite_true, hq, Option.map_some, Option.getD_some] at b3; exact b3
  · unfold buffersOf at b8; rw [ite_eq_right (not_not.2 hf)] at b8
    simp only [hh, hk1, ite_true, ite_false, hq, Option.map_some, Option.getD_some] at b8; exact b8
  · unfold buffersOf at b5; rw [ite_eq_right (not_not.2 hf)] at b5
    simp only [hh, ite_true, hq] at b5; exact b5
  · unfold buffersOf at b6; rw [ite_eq_right (not_not.2 hf)] at b6
    simp only [Nat.cast_zero, zero_add, Int.cast_natCast] at b6; exact b6
  · unfold buffersOf at b7; rw [ite_eq_right (not_not.2 hf)] at b7
    simp only [Nat.cast_zero, add_zero, Int.cast_natCast] at b7; exact b7

end CriticalFK.P1930
