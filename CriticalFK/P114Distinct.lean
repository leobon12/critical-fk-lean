import CriticalFK.S05Statements5

/-! P114: two cut disks never have the same clock time. This excludes, in the proof of L4.8a,
a loop which touches the old boundary and a clock which rests after a contact: both would
give a second cut at the same clock time. Deterministic. -/
noncomputable section
open Set
open scoped NNReal ENNReal
namespace CriticalFK.P114
open CriticalFK.S05

theorem cut_unique {e : E}
    (hon : ∀ t i, Survives e t → sideValue (jump e.lengths t) i ≠ 0 →
      ∃! c, (∃ n, e.offspring n = some c) ∧ c.time = t ∧ c.side = i)
    (hoff : ∀ n c, e.offspring n = some c →
      c.perimeter = |sideValue (jump e.lengths c.time) c.side|)
    (hread : ∀ n c, e.offspring n = some c → 0 < c.time ∧ 0 < c.perimeter)
    (hone : ∀ t, 0 < t → Survives e t → ∃ i, sideValue (jump e.lengths t) i = 0)
    {n m : ℕ} {c d : PinchDisk S05.D} (hc : e.offspring n = some c) (hd : e.offspring m = some d)
    (hs : Survives e c.time) (ht : d.time = c.time) : d = c := by
  have h1 : sideValue (jump e.lengths c.time) c.side ≠ 0 := fun h0 => by
    have := (hread n c hc).2
    rw [hoff n c hc, h0, abs_zero] at this; exact lt_irrefl _ this
  have h2 : sideValue (jump e.lengths c.time) d.side ≠ 0 := fun h0 => by
    have := (hread m d hd).2
    rw [hoff m d hd, ht, h0, abs_zero] at this; exact lt_irrefl _ this
  have hside : d.side = c.side := by
    obtain ⟨i, hi⟩ := hone c.time (hread n c hc).1 hs
    cases h3 : c.side <;> cases h4 : d.side <;> cases i <;> simp_all
  exact (hon c.time c.side hs h1).unique ⟨⟨m, hd⟩, ht, hside⟩ ⟨⟨n, hc⟩, rfl, rfl⟩

end CriticalFK.P114
