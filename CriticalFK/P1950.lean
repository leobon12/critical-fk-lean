import CriticalFK.P1950Read
import CriticalFK.P1768Plan

/-! P1950: `P1768.Gap3` from `ColourRead_of`, with the clause `K13.HasExploration` as hypothesis. `P1768.colourAt` is `P598.blueAt` (`colour_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1950
open I01

theorem walk_same (v : SurfaceInput) : ∀ (l a : S12.Address) (b : Bool), P1768.walkBlue v a b l = P598.walkBlue v a b l
  | [], _, _ => rfl
  | i :: l, a, b => walk_same v l (a ++ [i]) _

/-- The two texts of the colour are the same. -/
theorem colour_same (v : SurfaceInput) (a : S12.Address) : P1768.colourAt v a = P598.blueAt v a := by
  match a with
  | [] => rfl
  | 0 :: l => exact walk_same v l [0] false
  | (i+1) :: l => exact walk_same v ((i+1) :: l) [] true

/-- `P1768.Gap3`, when every free surface has the clause. -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (hJ : CriticalFK.S44.R_jumpNodes)
    (hX : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → CriticalFK.K13.HasExploration (inputLaw x)) :
    CriticalFK.P1768.Gap3 := by
  intro Ω m x hx K U hK
  obtain ⟨col, h1, h2⟩ := ColourRead_of hC h9 h6 hs hJ Ω x hx (hX Ω x hx) K U hK
  exact ⟨col, h1, fun a => (h2 a).mono fun s hs hd => (colour_same s.1 a).trans (hs hd)⟩

end CriticalFK.P1950
#print axioms CriticalFK.P1950.ColourRead_of
#print axioms CriticalFK.P1950.Gap3_of
