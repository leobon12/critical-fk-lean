import CriticalFK.P2012Read
import CriticalFK.P1930Stage
import CriticalFK.P2013Tends

/-! P2097: the numbers of one tested sample at the protected half, in the coordinate of this half: the step of the disk in use, the clearance, the
size of the disk in use. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2097
open I01 S08 P579 P1491 P1930

variable {e : PassageCase} {d : ℕ} {r P : ℝ} {y : TargetedSample} {q : Charge}

/-- The exploration can be read to its end. -/
def Readable (y : TargetedSample) : Prop := ∀ u ≤ y.trace.steps.length, 0 ≤ P2013.lft y.trace y.target u ∧ 0 ≤ P2013.rgt y.trace y.target u

theorem readable (h1 : 1 ≤ y.target) (h2 : y.target < y.trace.perimeter) : Readable y := fun u hu => by
  obtain ⟨c, -, h3, h4⟩ := P2013.lens h1 h2 (steps_lengths _ y.main y.target y.coins h1 h2) hu
  exact ⟨h3 ▸ Int.natCast_nonneg _, h4 ▸ Int.natCast_nonneg _⟩

/-- The height over the label, in the coordinate of the protected half. -/
def rise (e : PassageCase) (y : TargetedSample) (u : ℕ) : ℤ := y.trace.path u e.half.coordinate - y.trace.path y.base e.half.coordinate

theorem over_zero (h : e.half.coordinate = 0) (u : ℕ) : y.trace.height u - y.trace.label y.base e.half.coordinate = rise e y u := by
  unfold rise SegmentTrace.label; rw [h]; rfl

theorem over_one (h : e.half.coordinate = 1) (u : ℕ) : y.trace.label y.base e.half.coordinate - y.trace.floor u = rise e y u := by
  unfold rise SegmentTrace.label SegmentTrace.floor; rw [h]; simp only [one_ne_zero, ite_false]; ring

theorem over_clear {c : ℝ} {u : ℕ} (h1 : c < ((y.trace.height u - y.trace.label y.base e.half.coordinate : ℤ) : ℝ))
    (h2 : c < ((y.trace.label y.base e.half.coordinate - y.trace.floor u : ℤ) : ℝ)) : c < rise e y u := by
  rcases Fin.exists_fin_two.1 ⟨e.half.coordinate, rfl⟩ with h | h
  · rwa [over_zero h] at h1
  · rwa [over_one h] at h2

theorem over_out {c : ℝ} (hR : Readable y) (hb : y.base ≤ y.trace.steps.length) {u : ℕ} (hu : u ≤ y.trace.steps.length)
    (h0 : ¬ y.trace.Inside (y.trace.label y.base e.half.coordinate) u)
    (h1 : c < |((y.trace.label y.base e.half.coordinate - y.trace.height u : ℤ) : ℝ)|)
    (h2 : c < |((y.trace.label y.base e.half.coordinate - y.trace.floor u : ℤ) : ℝ)|) : (rise e y u : ℝ) < -c := by
  obtain ⟨a1, a2⟩ := hR _ hb
  obtain ⟨b1, b2⟩ := hR _ hu
  unfold P2013.lft P2013.rgt at *
  rcases Fin.exists_fin_two.1 ⟨e.half.coordinate, rfl⟩ with h | h
  · have h3 := over_zero (y := y) h u
    have h4 : rise e y u ≤ 0 := by
      by_contra hc
      refine h0 ⟨?_, by omega⟩
      rw [h]
      change -y.trace.path u 1 - ((y.trace.perimeter : ℤ) - 1) < y.trace.path y.base 0
      omega
    rw [show y.trace.label y.base e.half.coordinate - y.trace.height u = -rise e y u by omega, Int.cast_neg, abs_neg,
      abs_of_nonpos (by exact_mod_cast h4)] at h1
    linarith
  · have h3 := over_one (y := y) h u
    have h4 : rise e y u ≤ 0 := by
      by_contra hc
      refine h0 ⟨by omega, ?_⟩
      rw [h]
      change -y.trace.path y.base 1 - ((y.trace.perimeter : ℤ) - 1) < y.trace.path u 0
      omega
    rw [h3, abs_of_nonpos (by exact_mod_cast h4)] at h2
    linarith

/-- Gain: the disk in use before the outer cut. -/
theorem gain (hR : Readable y) (h : Raw e r P y q) (he : e.Valid d) (hh : e.hasHelper = true) (hk : e.half.forward = false) :
    (y.aperture e r).step ≤ y.base - outerCut e r false ∧ (rise e y (y.aperture e r).step : ℝ) < -((e.regime.exterior : ℝ) * P) ∧
      ∀ u, (y.aperture e r).step < u → u ≤ y.base - outerCut e r false → (e.regime.exterior : ℝ) * P < rise e y u := by
  have hp : e.kind = .positive := by
    rcases (kind_ne hh).1 with h1 | h1
    · exact h1
    · rw [he.2.2.2.2.2 h1] at hk; cases hk
  obtain ⟨g1, g2, -⟩ := past_stage h he hp
  have hc := h.cuts he.1
  obtain ⟨g3, g4⟩ := h.ends he.1 hh _ (.inl rfl)
  refine ⟨by omega, over_out hR (by omega) (by omega) g2 g3 g4, fun u h1 h2 => ?_⟩
  obtain ⟨g5, g6⟩ := h.clear he.1 hh u (by simpa [hk] using h1) (by simpa [hk] using h2)
  exact over_clear g5 g6

/-- Loss: the disk in use behind the outer cut. -/
theorem loss (hR : Readable y) (h : Raw e r P y q) (he : e.Valid d) (hh : e.hasHelper = true) (hk : e.half.forward = true) :
    y.base + outerCut e r true ≤ (y.aperture e r).step ∧
      ((y.aperture e r).step < y.trace.steps.length → (rise e y ((y.aperture e r).step + 1) : ℝ) < -((e.regime.exterior : ℝ) * P)) ∧
      ∀ u, y.base + outerCut e r true ≤ u → u ≤ (y.aperture e r).step → (e.regime.exterior : ℝ) * P < rise e y u := by
  have hp : e.kind = .negative := by
    rcases (kind_ne hh).1 with h1 | h1
    · rw [he.2.2.2.2.1 (.inl h1)] at hk; cases hk
    · exact h1
  obtain ⟨g1, g2, -, g3, g4⟩ := future_stage h he hp
  have hc := h.cuts he.1
  refine ⟨g1, fun h5 => ?_, fun u h1 h2 => ?_⟩
  · obtain ⟨g5, g6⟩ := h.ends he.1 hh _ (.inr ⟨rfl, fun hs => by have := g3 hs; omega⟩)
    exact over_out hR (by omega) (by omega) (g4 h5) g5 g6
  · obtain ⟨g5, g6⟩ := h.clear he.1 hh u (by simpa [hk] using h1) (by simpa [hk] using h2)
    exact over_clear g5 g6

/-- The disk in use is large. -/
theorem large (h : Raw e r P y q) (he : e.Valid d) : (e.regime.D : ℝ) * P < (y.offspring e r).1 := by
  refine ((h.up he.1 _).trans h.b8).trans_le ?_
  have : q.before.margin (y.offspring e r) q.slot true ≤ (y.offspring e r).1 := by
    unfold PolygonState.margin
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact (Nat.findGreatest_le _).trans (min_le_left _ _)
  exact_mod_cast this

end CriticalFK.P2097
