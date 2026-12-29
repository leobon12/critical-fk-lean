import CriticalFK.P1801Assembly
import CriticalFK.P1801Roles

/-! P1886: `Honest` for a source and a consumer whose common slots all stand at the consumer position 0. They are ends, so their class is their position in the source. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 P866
open P1801 (Comm Ports adr mem_comm comm_eq Plain SameType Near Shadow OnceAll prts port_shape other_nil ports_mem port_lt zero_end endAt find_mem)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The conclusion of `Honest` for one source, one consumer and one direction. -/
def Fair (c : FiniteChartCode) (s t : BoundaryPort) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (rev : Bool) : Prop :=
  (∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, Near c s x P m y.1.2 x P m w.1.2 → pairValue rev y = pairValue rev w) ∧
  ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, pairValue rev y = pairValue rev w →
    (∀ x' P' m', c.Realized x' P' m' → ∀ y' ∈ Comm c s t x' P' m', ∀ w' ∈ Comm c s t x' P' m',
      Near c s x P m y.1.2 x' P' m' y'.1.2 → Near c s x P m w.1.2 x' P' m' w'.1.2 → pairValue rev y' = pairValue rev w') ∧
    (∀ u ∈ Comm c s t x P m, y.1.2 ≤ u.1.2 → u.1.2 ≤ w.1.2 → pairValue rev u = pairValue rev y) ∧
    (y.2.2 ≠ 0 → w.2.2 ≠ 0 → y.1.2 ≠ 0 → w.1.2 ≠ 0 → SameType c t x y.1.1 x w.1.1)

theorem once_all (hP : Plain c) (hx : c.Realized x P m) : OnceAll c x P m := by
  have pr : ∀ q ∈ prts c, ∀ o, q.2.1 = o → (∃ u, o = true ∧ Ports q u) ∨ ∃ u, o = false ∧ Ports u q := by
    intro q hq o ho
    have h := (port_shape hq).2
    cases o
    · exact .inr ⟨(0, true, 0), rfl, ⟨rfl, ho, .inl rfl, h⟩⟩
    · exact .inl ⟨(0, false, 0), rfl, ⟨ho, rfl, h, .inl rfl⟩⟩
  refine ⟨fun q hq => ?_, fun q hq ho => ?_, fun q hq => other_nil hq⟩
  · rcases pr q hq _ rfl with ⟨u, -, h⟩ | ⟨u, -, h⟩
    · exact (hP _ _ h x P m hx).2.1
    · exact (hP _ _ h x P m hx).2.2.1
  · rcases pr q hq _ ho with ⟨u, -, h⟩ | ⟨u, h, -⟩
    · exact (hP _ _ h x P m hx).1
    · cases h

/-- The position of a slot at the consumer position 0 is known from its class. -/
theorem end_pos (hP : Plain c) (hp : Ports s t) (hx : c.Realized x P m) {y w : (ℕ × ℕ) × (ℕ × ℕ)} (hy : y ∈ Comm c s t x P m) (h0 : y.2.2 = 0)
    (h : ∀ r last, (endAt c s x P m r last).map (compare · y.1.2) = (endAt c s x P m r last).map (compare · w.1.2)) : y.1.2 = w.1.2 := by
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  have ht := (ports_mem hp (port_lt h1) (port_lt h2)).2
  obtain ⟨i, o, k⟩ := t
  obtain rfl : o = false := hp.consumer
  have h2' : (y.1.1, 0) ∈ chartInterface x P c.key.requests m (i, false, k) := by rw [← h3, ← h0]; exact h2
  obtain ⟨e, he⟩ := zero_end hx (once_all hP hx) ht h2'
  have key : endAt c s x P m (i, false, k) e = some y.1.2 := by
    unfold endAt
    rw [show P965.endOf ((chartInterface x P c.key.requests m (i, false, k)).map Prod.fst) e = some y.1.1 from he, Option.bind_some,
      find_mem (hP s _ hp x P m hx).2.1 (show (y.1.1, y.1.2) ∈ _ from h1)]
    rfl
  have := h (i, false, k) e
  rw [key] at this
  simp only [Option.map_some, Option.some.injEq, compare_eq_iff_eq.2 rfl] at this
  exact compare_eq_iff_eq.1 this.symm

theorem fair_zero (hSh : Shadow c) (hP : Plain c) (hp : Ports s t) (hx : c.Realized x P m) (rev : Bool) (h0 : ∀ y ∈ Comm c s t x P m, y.2.2 = 0) : Fair c s t x P m rev := by
  have eqv : ∀ {x P m}, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, y.1.2 = w.1.2 → y = w := fun hx y hy w hw h =>
    let ⟨p1, _, p3, _⟩ := hP s t hp _ _ _ hx; comm_eq p1 p3 hy hw h
  refine ⟨fun y hy w hw hN => ?_, fun y hy w hw hv => ?_⟩
  · rw [eqv hx y hy w hw (end_pos hP hp hx hy (h0 y hy) hN)]
  have e : y = w := by
    refine eqv hx y hy w hw ?_
    unfold pairValue at hv
    rw [h0 y hy, h0 w hw] at hv
    cases rev <;> simp at hv <;> omega
  subst e
  refine ⟨fun x' P' m' hx' y' hy' w' hw' h1 h2 => ?_, fun u hu h1 h2 => ?_, fun h => (h (h0 y hy)).elim⟩
  · have h3 : y'.2.2 = 0 := (hSh s t hp _ _ _ _ _ _ hx hx' y hy y' hy' h1).2.1.1 (h0 y hy)
    rw [eqv hx' y' hy' w' hw' (end_pos hP hp hx' hy' h3 fun r l => (h1 r l).symm.trans (h2 r l))]
  · rw [eqv hx u hu y hy (le_antisymm h2 h1)]

end CriticalFK.P1886
