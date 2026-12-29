import CriticalFK.P616Defs

/-! P616, the statements between which E3 is cut. The gaps of `P616Plan` are these propositions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- **No area near the circle**: when the height is bounded and the perimeter tends to 0, almost all the area of the disk is at a bounded distance from the
circle of the maximum. -/
def Tail : Prop := ∀ m δ ε : ℝ, 0 < m → 0 < δ → 0 < ε → ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀, ∃ l₀ > (0 : ℝ), ∀ l ∈ Ioo 0 l₀,
  polarLaw {p | |(centredDisk K l p).1| ≤ m ∧
    (lastTime p.1 p.2.2 ≤ K ∨ mass 2 (centredDisk K l p).2 + ENNReal.ofReal δ < mass 2 (polarDisk l p))} ≤ ENNReal.ofReal ε

/-- **A cut from both sides** (deterministic). -/
def Assemble : Prop := ∀ (y : Ball) (L : Loop), Ready y L → ∀ p ∈ flat L.trace, ∃ O I, LoopHole deletedPlane pole y.1 y.2 L p O I

/-- **The outsides converge** (deterministic). -/
def RimLimit : Prop := ∀ (y : Ball) (L : Loop) (p : ℂ) (O : Rim) (I : Core), LoopHole deletedPlane pole y.1 y.2 L p O I →
  y.2.IsSimpleDisjoint → Unbounded y.2 →
  ∀ (K : ℕ → ℝ) (c : ℕ → ℂ) (x : ℕ → Core) (M : ℕ → Loop) (O' : ℕ → Rim) (I' : ℕ → Core), Tendsto K atTop atTop →
  (∀ j, Seen (K j) (c j) (x j) y ∧ (x j).2.IsSimpleDisjoint ∧ (M j).trace = turn (c j) '' L.trace ∧
    LoopHole pWin (pt 1) (x j).1 (x j).2 (M j) (c j * p) (O' j) (I' j)) →
  (∀ᶠ j in atTop, I' j = I) ∧ Tendsto (fun j => (O' j).1) atTop (𝓝 0) ∧ Tendsto (fun j => (O' j).2.2) atTop (𝓝 O.2.2) ∧
    ∀ (n : ℕ) (φ : Test (ringWin (radius n))), 0 < radius n → Tendsto (fun j => (O' j).2.1 n φ) atTop (𝓝 (O.2.1 n φ))

/-- **Area and larger loops are read from the outside.** -/
def RimCount : Prop := Measurable rimArea ∧ ∀ a : ℝ, 0 < a → ∃ N : Rim → ℝ≥0∞, Measurable N ∧
  ∀ (W : Window) (ρ : Sph), (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole) →
  ∀ (h : Fld W) (Γ : LoopCollection) (L : Loop) (p : ℂ) (O : Rim) (I : Core), LoopHole W ρ h Γ L p O I → Γ.IsSimpleDisjoint →
    rimArea O = S41.area 2 h (outside W L) ∧ N O = (bigger a W h Γ L : ℝ≥0∞)

end CriticalFK.P616
