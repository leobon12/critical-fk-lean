import CriticalFK.P1041Image

/-! P1041: the assembler. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal

namespace CriticalFK.P1041
open ST3 (Loop LoopCollection Occurrence occurrenceLoop Sphere)
open P990 (K Chart DiskCode DiskFamily)
open P609 (Lc L)
open S49 (withEdge)

local instance : PolishSpace Loop := ST3.loop_polish
local instance : PolishSpace LoopCollection := ST3.collection_polish

/-- The counting measure of the image of a collection. -/
def tr (F : Chart) (Γ : LoopCollection) : Measure Loop :=
  Measure.sum fun i : Occurrence Γ => Measure.dirac (im (ext F) (occurrenceLoop i))

/-- The measure of the loops at one address. -/
def term (s : Side) (e : Bool) (τ : List ℕ) (d : DiskFamily) : Measure Loop :=
  (d τ).elim 0 fun p : DiskCode => tr p.1 (Lc s e p.2.2)

/-- The measure of all transported loops. -/
def total (s : Side) (n : ℕ) (d : DiskFamily) : Measure Loop :=
  Measure.sum fun τ : List ℕ => term s (decide (Even (τ.length + n))) τ d

/-- **The assembler.** -/
def asm (s : Side) (n : ℕ) (d : DiskFamily) : LoopCollection := P13.recoverCollection (total s n d)

end CriticalFK.P1041
