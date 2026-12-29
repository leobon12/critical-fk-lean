import CriticalFK.P704Core

/-! P704, repair of `I01.surfaceLaw`; it is part of the definition, so the primed
statements ARE those of I01 (`P704Same`). In the paper the auxiliary field carries the colours:
"Keep O with the convention that a blue-side field mean is 0 modulo 4 in height-gap units" (p.142), and "signed colored
O data determine h and J" (Lemma 8.6). The old `I01.surfaceLaw` (`plainSurfaceLaw`) draws J from state and UNORIENTED loops alone, so J does not know
which sides are blue, while the full input does. Now J is shifted by half its period when its colours are wrong. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-- Area of the root caller: this is the disk on the BLUE side of the central loop (`I01.finiteCaller`). -/
def rootArea (v : SurfaceInput) : ℝ := ((Sum.elim (fun _ => 0) (fun n => n.2.2.2.2.2.1) (v.1 []) : ℝ≥0∞)).toReal

/-- The correction stands in `I01.surfaceLaw` now (`wallBlue`, `markBlue`, `flipSample`, `colouredSample` too); this name is kept. -/
abbrev surfaceLaw' {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) : Measure (Ω × S10.WallSample) :=
  surfaceLaw g x

/-- `I01.U8_7e_actual` with the corrected law; the text is the same. -/
def U8_7e_actual' : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
    ∀ [IsFiniteMeasure (surfaceLaw' g x)] (K : Set ℂ), IsCompact K →
      let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
      let C := fun s : Ω × S10.WallSample => (inputFields g (fieldInput x s),gaugeLoop g (x.sphere s.1))
      ∀ᵐ s ∂surfaceLaw' g x,
        condDistrib Z (fieldInput x) (surfaceLaw' g x) (fieldInput x s) = condDistrib Z C (surfaceLaw' g x) (C s)

/-- `I01.U8_7c_actual` with the corrected law. -/
def U8_7c_actual' : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
    ∀ [IsFiniteMeasure (surfaceLaw' g x)] (K : Set ℂ), IsCompact K →
      let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
      let F := fun s : Ω × S10.WallSample => inputFields g (fieldInput x s)
      let C := fun s : Ω × S10.WallSample => (F s,gaugeLoop g (x.sphere s.1))
      ∀ᵐ s ∂surfaceLaw' g x, condDistrib Z C (surfaceLaw' g x) (C s) = condDistrib Z F (surfaceLaw' g x) (F s)

/-- `I01.P8_7_actual` with the corrected law. -/
def P8_7_actual' : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
    ∀ [IsFiniteMeasure (surfaceLaw' g x)],
      let F := fun s : Ω × S10.WallSample => inputFields g (fieldInput x s)
      (∀ K : Set ℂ, IsCompact K →
        let Z := fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles g x T s.1)
        ∀ᵐ s ∂surfaceLaw' g x, condDistrib Z (fieldInput x) (surfaceLaw' g x) (fieldInput x s) =
          condDistrib Z F (surfaceLaw' g x) (F s)) ∧
      S16.ProductsGiven (surfaceLaw' g x) F
        (fun s i => restrictProfiles (protectedBall i) (surfaceProfiles g x T s.1)) disjointProtectedBalls

end CriticalFK.P704
