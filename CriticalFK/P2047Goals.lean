import CriticalFK.P2047Defs

/-! P2047, the pieces as propositions: what is needed of one scene, of two scenes with the same data, of the signature, of sweeps and of rings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856

/-- Kind of the piece k, from the number of the type. -/
def kindAt (ν k : ℕ) (κ : ℕ) : Prop := ∃ d, (P2138.kindsOf ν)[k]? = some (some (κ,d))

/-! ### Finite scenes -/

/-- Every triangle of the block is in a terminal disk or in a cell of a sweep or ring. -/
def Placed : Prop := ∀ (S : Scene), S.Fit → ∀ k n t, S.flag (k,n,false) = some t →
  (∃ r, P2138.placeIn (P2138.kindsOf S.data.1) 6 r = some k ∧ InDisk r S k n) ∨ ∃ l κ, At S k n l ∧ l < count S k ∧ kindAt S.data.1 k κ ∧ Long κ

/-- A triangle lies in its cell; at the step which cuts off the disk e it belongs to this disk or to its ring. -/
def Held : Prop := ∀ (S : Scene), S.Fit → ∀ k n l, At S k n l → (k,n) ∈ spots S ∧ ∀ t, S.flag (k,n,false) = some t →
  S.tile t ⊆ drawn S k l (l + 1) ∧ ∀ e, CutBy S k e l → InDisk e S k n ∨ OnRing e S k n

/-- Two good scenes with the same data have the same cells. -/
def Twins : Prop := ∀ (S S' : Scene), Good S → Good S' → S.data = S'.data → ∀ k, count S k = count S' k ∧ ∀ n l, At S k n l → At S' k n l

/-- Cells of a sweep are not empty. -/
def Filled : Prop := ∀ (S : Scene), S.Fit → ∀ k, kindAt S.data.1 k 1 → ∀ lo hi, lo < hi → lo < count S k → (drawn S k lo hi).Nonempty

/-! ### The signature -/

abbrev seen (C : Case) (s : C.Ω × MosaicMarks) : View := view (C.sight s).1

/-- What a hint says is a Borel condition on the marked reading and does not depend on the unit. -/
def Readable : Prop := (∀ n h, MeasurableSet {v | Fits n h v}) ∧ (∀ r : ℝ, 0 < r → ∀ n h σ, Fits n h (view (convertSignature r σ)) ↔ Fits n h (view σ)) ∧
  (Base → ∀ C : Case, ∃ R : MarkedReading → View, Measurable R ∧ ∀ᵐ s ∂allChartMeasure C.x.primary C.c, seen C s = R (markedReading C.x C.T s))

section sample
variable (C : Case) (s : C.Ω × MosaicMarks)

/-- The cells of the piece k between two fractions, at size number j. -/
def between (k : ℕ) (u u' : ℚ) (j : ℕ) : Set ST1.Sphere :=
  drawn (C.scene j s) k ⌊(u : ℝ) * count (C.scene j s) k⌋₊ ⌊((min u' 1 : ℚ) : ℝ) * count (C.scene j s) k⌋₊

/-- Places of a part, and the finite parts. -/
def Matches (k : ℕ) (u u' : ℚ) : Prop := ∀ B : RationalBall,
  (P2046.Within ((seen C s).2.2 (k,u,u')) B → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, between C s k u u' j ⊆ Metric.closedBall (rationalCenter B) (B.2.2 + δ)) ∧
  ((∀ᶠ j in atTop, between C s k u u' j ⊆ Metric.closedBall (rationalCenter B) B.2.2) → P2046.Within ((seen C s).2.2 (k,u,u')) B)

/-- Around the fraction a the piece is small, up to ε near one point. -/
def Both (k : ℕ) (a : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ u u' : ℚ, (u : ℝ) < a ∧ a < u' ∧ ∃ q, ∀ᶠ j in atTop, ∀ y ∈ between C s k u u' j, dist y q < ε

/-- The cells before the cell m, not far from the fraction a, are near one point. -/
def Left (k : ℕ) (a : ℝ) (m : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ u : ℚ, (u : ℝ) < a ∧ ∃ q, ∀ᶠ j in atTop,
  ∀ y ∈ drawn (C.scene j s) k ⌊(u : ℝ) * count (C.scene j s) k⌋₊ (m j), dist y q < ε

def Right (k : ℕ) (a : ℝ) (m : ℕ → ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ u : ℚ, a < u ∧ ∃ q, ∀ᶠ j in atTop,
  ∀ y ∈ drawn (C.scene j s) k (m j) ⌊((min u 1 : ℚ) : ℝ) * count (C.scene j s) k⌋₊, dist y q < ε

/-- The disk e is cut off by the sweep k at the fraction a, at the step m; the cells before and after it are near points. -/
structure Jump (k e : ℕ) (a : ℝ) (m : ℕ → ℕ) : Prop where
  inside : 0 < a ∧ a < 1
  cut : ∀ᶠ j in atTop, CutBy (C.scene j s) k e (m j)
  near : Tendsto (fun j => (m j : ℝ) / count (C.scene j s) k) atTop (𝓝 a)
  time : ∀ r, P2138.placeIn (P2138.kindsOf (seen C s).1) 1 r = some k → ∀ u : ℚ, Before (seen C s) r e u ↔ a < u
  left : Left C s k a m
  right : Right C s k a fun j => m j + 1

end sample

/-- Places of parts are the limits of the parts. -/
def Matched : Prop := ∀ (C : Case) (s : C.Ω × MosaicMarks) (k κ : ℕ), kindAt (seen C s).1 k κ → Long κ → ∀ u u', Matches C s k u u'

/-- Sweeps. -/
def Sweeps : Prop := Base → ∀ C : Case, ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ k, kindAt (seen C s).1 k 1 →
  Tendsto (fun j => count (C.scene j s) k) atTop atTop ∧
  (∀ a ∈ Icc (0:ℝ) 1, Both C s k a ∨ ∃ e m, Late (seen C s).1 e ∧ Jump C s k e a m) ∧
  ∀ e r, Late (seen C s).1 e → P2138.placeIn (P2138.kindsOf (seen C s).1) 1 r = some k → ∀ u, Before (seen C s) r e u → ∃ a m, Jump C s k e a m

/-- Rings. -/
def Rings : Prop := Base → ∀ C : Case, ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ k κ, kindAt (seen C s).1 k κ → Long κ → κ ≠ 1 →
  ∀ a ∈ Icc (0:ℝ) 1, Both C s k a

end CriticalFK.P2047
