import CriticalFK.P2051Plan

/-! P2132, notions of the plan of `P2051.Gap6` (two lines to one piece rarely give places which are near on one loop). `RimOrder`: along one rim the places of one loop
are contiguous and stand in the order of the loop. `RimsApart`: two rims which feed one side of one piece meet on a loop only at their ends. Both are finite.
`SepLines`, `ShortSlots`: two rows of one pair of ports are equal or differ by at least ρ P; at most K P slots. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2132
open I01 P1856 P2051

section one
variable (S : Scene)

/-- The base of the triangle of the flag t stands on the rim q = (piece, side) at position p. -/
def At (q : ℕ × ℕ) (p : ℕ) (t : Fl S) : Prop := (∃ a : Spot, a.1 = q.1 ∧ S.flag a = some t) ∧ (label S t,p) ∈ rim S q.1 q.2

/-- Same loop. -/
def Same (t u : Fl S) : Prop := (ST1.interfaceGraph S.map.1.val S.map.2).Reachable t u

/-- A way of at most L steps along the loop. -/
def Within (L : ℕ) (t u : Fl S) : Prop := ∃ w : (ST1.interfaceGraph S.map.1.val S.map.2).Walk t u, w.length ≤ L

/-- **One rim.** The places which one loop has on the rim q are contiguous, and they stand in the order of the loop: if two of them, p ≤ p', are joined by L steps of the loop,
then they are near on the rim, or these steps go around the other way and pass all places of the loop below p and above p'. -/
structure RimOrder (q : ℕ × ℕ) : Prop where
  between : ∀ p p₁ p' t t₁ t', At S q p t → At S q p₁ t₁ → At S q p' t' → p ≤ p₁ → p₁ ≤ p' → Same S t t' → Same S t t₁
  low : ∀ L p₀ p p' t₀ t t', At S q p₀ t₀ → At S q p t → At S q p' t' → p₀ ≤ p → p ≤ p' → Same S t₀ t → Within S L t t' → p' ≤ p + L ∨ p ≤ p₀ + L
  high : ∀ L p p' p₁ t t' t₁, At S q p t → At S q p' t' → At S q p₁ t₁ → p ≤ p' → p' ≤ p₁ → Same S t' t₁ → Within S L t t' → p' ≤ p + L ∨ p₁ ≤ p' + L

/-- **Two rims** with lines to one side of one piece: places on one loop at distance L are L-near to an end of the first rim (two slices of one ring), or the second one is the
active slot at the end of a sweep, which is in the lists of both sides. -/
def RimsApart : Prop := ∀ (k y : ℕ) (l l' : (ℕ × ℕ) × ℤ × ℤ), Line S k y l.1 l.2.1 l.2.2 → Line S k y l'.1 l'.2.1 l'.2.2 → l.1 ≠ l'.1 →
  ∀ L p p' t t', At S l.1 p t → At S l'.1 p' t' → Within S L t t' → p ≤ L ∨ p' = 0 ∨ ∀ p₀ t₀, At S l.1 p₀ t₀ → p₀ ≤ p + L

/-- Two lines of one direction between one rim and one side of one piece are equal or at distance at least ρ P. -/
def SepLines (ρ : ℝ) : Prop := ∀ k y q σ w w', Line S k y q σ w → Line S k y q σ w' → w ≠ w' → ρ * S.real.scale ≤ |(w : ℝ) - w'|

/-- Slots have numbers at most K P. -/
def ShortSlots (K : ℝ) : Prop := ∀ k y n v, Slot S k y n v → (n : ℝ) ≤ K * S.real.scale
end one

variable {S : Scene}

theorem Within.same {L : ℕ} {t u : Fl S} (h : Within S L t u) : Same S t u := ⟨h.choose⟩
theorem Within.symm {L : ℕ} {t u : Fl S} (h : Within S L t u) : Within S L u t := by
  obtain ⟨w, hw⟩ := h; exact ⟨w.reverse, by simpa using hw⟩
theorem within_of {β : ℝ} {t u : Fl S} (h : LoopNear S β t u) : Within S ⌊β * S.real.scale⌋₊ t u := by
  obtain ⟨w, hw⟩ := h; exact ⟨w, Nat.le_floor hw⟩

end CriticalFK.P2132
