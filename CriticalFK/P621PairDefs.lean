import CriticalFK.P621Disk

/-! P621: intermediate laws before normalizing the total area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P621
open S49
open ST3 (LoopCollection)

def areaWeightedDisk (l : ℝ) : Measure S04.DiskState :=
  (S04.diskLaw 2 l).withDensity (fun d => ENNReal.ofReal (S08.diskArea d))

abbrev SideSample := S04.DiskState × ℝ × LoopCollection

/-- One independently rerooted side, with the root fraction retained. -/
def SideKernelSpec (K : Kernel Core SideSample) : Prop :=
  IsMarkovKernel K ∧ ∀ l : ℝ, 0 < l →
    ((coreLaw l) ⊗ₘ K).map Prod.snd =
      (areaWeightedDisk l).prod (S08.phaseLaw.prod nest) ∧
    ∀ᵐ x ∂(coreLaw l) ⊗ₘ K, ∃ z : ℂ,
      SideOf 1 x.1 x.2.1 x.2.2.2 z x.2.2.1

abbrev RawPair := ℝ × (S04.DiskState × S04.DiskState) × ℝ × (Bool → LoopCollection)

def rawArea (x : RawPair) : ℝ := S08.diskArea x.2.1.1 + S08.diskArea x.2.1.2

def rawPairLaw (C : ℝ) : Measure RawPair :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun l => ENNReal.ofReal (C * l ^ (-(5 : ℝ))))).bind fun l =>
      (((areaWeightedDisk l).prod (areaWeightedDisk l)).prod
        (S08.phaseLaw.prod (Measure.pi (fun _ : Bool => nest)))).map (Prod.mk l)

/-- The two unscaled disks, their common perimeter, and the matching phase. -/
def RawOf (r : Rec deletedPlane) (x : RawPair) : Prop :=
  0 < rawArea x ∧ rawArea x = areaOf r ∧
  x.1 = (perim 2 r.core.1).toReal ∧
  S08.diskArea x.2.1.1 = (mass 2 r.core.1).toReal ∧
  S08.diskArea x.2.1.2 = (mass 2 r.rim.core.1).toReal ∧
  ∃ (z₁ z₂ : ℂ) (u₁ u₂ : ℝ),
    SideOf 1 r.core x.2.1.1 (x.2.2.2 false) z₁ u₁ ∧
    SideOf 1 r.rim.core x.2.1.2 (x.2.2.2 true) z₂ u₂ ∧
    x.2.2.1 = Int.fract (-(u₁ + u₂))

def normalizePair (x : RawPair) : S08.QuantumPair × (Bool → LoopCollection) :=
  (((x.1 / Real.sqrt (rawArea x), S08.diskArea x.2.1.1 / rawArea x),
      (S08.scaleDiskAt 2 (rawArea x)⁻¹ x.2.1.1,
       S08.scaleDiskAt 2 (rawArea x)⁻¹ x.2.1.2), x.2.2.1), x.2.2.2)

def rawWindow : Set RawPair := {x | rawArea x ∈ Icc 1 (Real.exp 1)}

def RawLift (J : Measure (Rec deletedPlane))
    (L : Measure (Rec deletedPlane × RawPair)) : Prop :=
  L.map Prod.fst = J ∧ L.map Prod.snd = rawPairLaw (1 / Real.pi ^ 2) ∧
    ∀ᵐ x ∂L, RawOf x.1 x.2

end CriticalFK.P621
