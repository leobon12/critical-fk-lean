import CriticalFK.P1925Defs

/-! P2021. `P1925.TargetsKnown` with one hypothesis more. The text of `P1925Defs` is false: a disk which is kept whole and
whose only old slot is its root has no slot which it may take as its target, and then no list is admissible. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2021
open I01 P1925
open P1893 (Draft codeAt)

/-- Which entry a reader takes is syntax; the own lists fit if each loose caller has a slot which it may take. -/
def TargetsKnown : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ f : S12.Address → ℕ, ∀ P : ℝ, 1 < P → ∀ m x, Draft c P m x →
  codeAt c P m x = c → (∃ τ, Fits c x τ) → Targets c f P m x

end CriticalFK.P2021
