import CriticalFK.P2019Step
import CriticalFK.P2019Shape
import CriticalFK.P1988Lists

/-! P2019. The rim of a loose caller near a smooth place of the rim of its birth. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01 S08
open P1893 (Draft Loose wholeInputs ifaceWith)
open P1751 (requests rimLen)
open P1302 (callers readsTarget)
open P1925

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

theorem may_slot {b : S12.Address} {v : ℕ} (h : May x b a v) {e} (he : mosaicCaller x a = some e) :
    slotAt x b v ∈ e.disk.boundary ∧ slotAt x b v ≠ e.active ∧ slotAt x b v ∈ e.eligible := by
  obtain ⟨d, e', t, h1, h2, h3, h4, h5⟩ := h
  cases he.symm.trans h2
  have : slotAt x b v = t := by unfold slotAt; rw [h1]; simp [h3]
  rw [this]
  exact ⟨(P1649.caller_valid _ he).2.1 t h4, h5, h4⟩

section draft
variable (D : Draft c P m x)
include D

/-- The slot number 0 of the birth is taken by nobody. -/
theorem may_pos (ha : a ∈ callers c) {v : ℕ} (h : May x (poolBirth x a) a v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨d, e, t, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨d', k1, k2, -⟩ := P1988.birth_of D ha h2
  cases h1.symm.trans k1
  exact P1988.source_not D ha h2 (k2 ▸ h3) ⟨e, h2, h4, h5⟩

theorem loose_source (ha : Loose c x a) {e} (he : mosaicCaller x a = some e) : e.sourceIndex = 0 := by
  have := (P1986.source_zero D ha.1 ha.2.1).1
  simpa [P965.sourceAt, he] using this

/-- **The interfaces of a loose caller** with its target at the place T. -/
theorem whole_eq (ha : Loose c x a) {e} (he : mosaicCaller x a = some e) {t : ℕ} (ht : t ∈ e.disk.boundary) (h0 : t ≠ e.active) :
    wholeInputs x a t = [(near e.disk.boundary (e.disk.boundary.idxOf t)).zipIdx, (far e.disk.boundary (e.disk.boundary.idxOf t)).zipIdx] ∧
      1 ≤ e.disk.boundary.idxOf t := by
  have hs := loose_source D ha he
  have hT := List.idxOf_lt_length_iff.2 ht
  have h1 : e.disk.boundary.idxOf t ≠ 0 := by
    intro h
    apply h0
    have := idx_at ht
    rw [h] at this
    rw [FanCaller.active, hs]; exact this.symm
  obtain ⟨f1, f2⟩ := P1989.frame_ports hT rfl
  refine ⟨?_, by omega⟩
  unfold wholeInputs
  rw [he]
  dsimp only
  rw [hs]
  unfold sideLabels SlotFrame.sideList
  dsimp only
  rw [f1, f2, ite_eq_right h1, ite_eq_right h1]
  rfl

/-- What a smooth place means on the rim of the caller itself. -/
theorem rim_near (ha : Loose c x a) {e} (he : mosaicCaller x a = some e) {N v : ℕ} (hv : May x (poolBirth x a) a v)
    (hs : ∀ w, Rough c P m x (poolBirth x a) w → w + N < v ∨ v + 1 + N < w) :
    ∃ T, e.disk.boundary.idxOf (slotAt x (poolBirth x a) v) = T ∧ e.disk.boundary.idxOf (slotAt x (poolBirth x a) (v + 1)) = T + 1 ∧
      May x (poolBirth x a) a (v + 1) ∧ N ≤ T ∧ T + N + 2 < e.disk.boundary.length ∧
      ∀ q, FirmPort c x q → ∀ p, T ≤ p + N → p ≤ T + 1 + N →
        ∃ up, Step up (chartInterface x P c.key.requests m q) (at' e.disk.boundary p) (at' e.disk.boundary (p + 1)) := by
  set b := poolBirth x a
  have no : ∀ w, v ≤ w + N → w ≤ v + 1 + N → ¬ Rough c P m x b w := fun w h1 h2 h => by rcases hs w h with h | h <;> omega
  have iff : ∀ w, v ≤ w + N → w ≤ v + 1 + N → (May x b a w ↔ May x b a (w + 1)) := fun w h1 h2 => by
    by_contra h
    exact no w h1 h2 (.inr (.inl ⟨a, ha.1, rfl, h⟩))
  have dn : ∀ k ≤ N, k ≤ v → May x b a (v - k) := by
    intro k
    induction k with
    | zero => intro _ _; exact hv
    | succ k ih =>
      intro h1 h2
      refine (iff (v - (k + 1)) (by omega) (by omega)).2 ?_
      rw [show v - (k + 1) + 1 = v - k by omega]; exact ih (by omega) (by omega)
  have hNv : N < v := by
    by_contra h
    have := dn v (by omega) le_rfl
    exact may_pos D ha.1 this (by omega)
  have up' : ∀ k ≤ N + 2, May x b a (v + k) := by
    intro k
    induction k with
    | zero => intro _; exact hv
    | succ k ih => intro h1; exact (iff (v + k) (by omega) (by omega)).1 (ih (by omega))
  have may : ∀ w, v ≤ w + N → w ≤ v + 2 + N → May x b a w := by
    intro w h1 h2
    rcases le_total w v with h | h
    · have := dn (v - w) (by omega) (by omega); rwa [show v - (v - w) = w by omega] at this
    · have := up' (w - v) (by omega); rwa [show v + (w - v) = w by omega] at this
  set B := e.disk.boundary
  have next : ∀ w, v ≤ w + N → w ≤ v + 1 + N → B.idxOf (slotAt x b (w + 1)) = B.idxOf (slotAt x b w) + 1 := fun w h1 h2 => by
    by_contra h
    exact no w h1 h2 (.inr (.inr ⟨a, e, ha, rfl, he, may w h1 (by omega), .inl h⟩))
  have run : ∀ k ≤ 2 * N + 2, B.idxOf (slotAt x b (v - N + k)) = B.idxOf (slotAt x b (v - N)) + k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro h; rw [← add_assoc, next _ (by omega) (by omega), ih (by omega)]; rfl
  set S := B.idxOf (slotAt x b (v - N))
  have place : ∀ k ≤ 2 * N + 2, at' B (S + k) = slotAt x b (v - N + k) := fun k hk => by
    rw [← run k hk]; exact idx_at (may_slot (may _ (by omega) (by omega)) he).1
  have e0 := run N (by omega)
  have e1 := run (N + 1) (by omega)
  have e2 := run (2 * N + 2) le_rfl
  rw [show v - N + N = v by omega] at e0
  rw [show v - N + (N + 1) = v + 1 by omega] at e1
  refine ⟨S + N, e0, e1, may _ (by omega) (by omega), by omega, ?_, fun q hq p h1 h2 => ?_⟩
  · have := List.idxOf_lt_length_iff.2 (may_slot (may (v - N + (2 * N + 2)) (by omega) (by omega)) he).1
    change B.idxOf _ < B.length at this
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = S + k := ⟨p - S, by omega⟩
    rw [add_assoc, place k (by omega), place (k + 1) (by omega)]
    by_contra h
    push Not at h
    exact no (v - N + k) (by omega) (by omega)
      (.inr (.inr ⟨a, e, ha, rfl, he, may _ (by omega) (by omega), .inr ⟨q, hq, h⟩⟩))

omit D in
/-- A firm interface runs along the rim. -/
theorem firm_runs {C T : ℕ} (hC : FewArcs c P m x C) (ha : Loose c x a) {e} (he : mosaicCaller x a = some e) (hB : e.disk.boundary.Nodup)
    (h1 : C + 10 ≤ T) (h2 : T + (C + 10) + 2 < e.disk.boundary.length) {q : BoundaryPort} (hq : FirmPort c x q)
    (hI : Neat (chartInterface x P c.key.requests m q))
    (h : ∀ p, T ≤ p + (C + 10) → p ≤ T + 1 + (C + 10) →
      ∃ up, Step up (chartInterface x P c.key.requests m q) (at' e.disk.boundary p) (at' e.disk.boundary (p + 1))) :
    ∃ up, Runs (chartInterface x P c.key.requests m q) e.disk.boundary T C up := by
  obtain ⟨up, hb⟩ := hC a e ha he q hq
  have hb : (bad (chartInterface x P c.key.requests m q) up e.disk.boundary).ncard ≤ C := hb
  refine ⟨up, fun p g1 g2 => ?_, hb⟩
  exact direct hI hB (up := up) (n := 2 * (C + 10)) (s := T - (C + 10)) (by omega) (fun p g1 g2 => h p (by omega) (by omega)) (by omega) p (by omega) (by omega)

end draft
end CriticalFK.P2019
