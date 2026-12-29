import CriticalFK.S05Statements4

/-! P114: the deterministic part of the horizontal clause of L4.8. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05

/-- **The horizontal clause is contained in the aperture clause at one state**: the state
right after the positive jump. Only the aperture property is used. -/
theorem horizontal_at_state {e : E} {S : ℕ → ℝ≥0} (h : ApertureInheritance e S)
    {k l n : ℕ} {a b : PinchDisk S05.D} (ha : e.offspring k = some a) (hb : e.offspring l = some b)
    (hside : a.side = b.side) (hpos : a.positive = true) (hneg : b.positive = false)
    (hlt : a.time < b.time) (hsurv : Survives e b.time) (hn : S n = a.time)
    {c : Component S05.D} (hc : e.remaining a.time = some c)
    (hpre : 0 ≤ sideValue (pre e.lengths a.time) a.side) {q : ℝ}
    (hq : q ∈ aperture e.lengths a.side a.time ∩ aperture e.lengths b.side b.time)
    (hstrict : StrictBetween e.lengths a.side a.time b.time q) :
    a.image (q - sideValue (pre e.lengths a.time) a.side) =
      b.image (q - sideValue (e.lengths.val b.time) b.side) ∧
    primeAccess c.chart (c.prime a.side q) =
      primeAccess b.chart (b.prime (q - sideValue (e.lengths.val b.time) b.side)) := by
  have hsa : Survives e a.time := lt_trans (ENNReal.coe_lt_coe.2 hlt) hsurv
  obtain ⟨-, -, -, -, -, -, -, -, hsgn, hin, -⟩ := h k a ha hsa
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hout⟩ := h l b hb hsurv
  have hjump : sideValue (jump e.lengths a.time) a.side =
      sideValue (e.lengths.val a.time) a.side - sideValue (pre e.lengths a.time) a.side := by
    cases a.side <;> simp [jump, sideValue]
  have hup : sideValue (pre e.lengths a.time) a.side < sideValue (e.lengths.val a.time) a.side := by
    have := hsgn.1 hpos
    rw [hjump] at this
    linarith
  obtain ⟨hq1, hq2⟩ := hq
  have hlow : sideValue (pre e.lengths a.time) a.side < q := by
    have := hq1.1
    rwa [apertureLow, min_eq_left hup.le] at this
  have hhigh : q < sideValue (e.lengths.val a.time) a.side := by
    have := hq1.2
    rwa [apertureHigh, max_eq_right hup.le] at this
  have h1 := hin hpos c hc q ⟨hlow.le, hhigh.le⟩
  have h2 := hout hneg n c q (hn ▸ hlt) (hn ▸ hc) (hpre.trans_lt hlow)
    (by rw [hn, ← hside]; exact hhigh) hq2 (by rw [hn, ← hside]; exact hstrict)
  rw [← hside] at h2 ⊢
  exact ⟨h1.symm.trans h2.1, h2.2⟩

/-- So the horizontal clause holds for a record as soon as every surviving positive jump
time is one of the states, and the surviving states exist with positive lengths. -/
theorem horizontal_of_states {e : E} {S : ℕ → ℝ≥0} (h : ApertureInheritance e S)
    (hS : ∀ k a, e.offspring k = some a → a.positive = true → Survives e a.time →
      ∃ n, S n = a.time)
    (hpre : ∀ t i, Survives e t → 0 ≤ sideValue (pre e.lengths t) i)
    (hrem : ∀ t, Survives e t → ∃ c, e.remaining t = some c) : HorizontalMatches e := by
  intro k l a b ha hb hside hpos hneg hlt hsurv q hq hstrict
  have hsa : Survives e a.time := lt_trans (ENNReal.coe_lt_coe.2 hlt) hsurv
  obtain ⟨n, hn⟩ := hS k a ha hpos hsa
  obtain ⟨c, hc⟩ := hrem _ hsa
  refine ⟨(horizontal_at_state h ha hb hside hpos hneg hlt hsurv hn hc (hpre _ _ hsa) hq
    hstrict).1, fun c' hc' => ?_⟩
  exact (horizontal_at_state h ha hb hside hpos hneg hlt hsurv hn hc' (hpre _ _ hsa) hq hstrict).2

end CriticalFK.P114
