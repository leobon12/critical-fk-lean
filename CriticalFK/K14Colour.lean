import CriticalFK.P1586Content
import CriticalFK.P589Profiles

/-! K14: **the colour of an isolated disk is read from the fields around it.** Since K45 the local type of a chart knows the colour
of a disk (`I01.blockKinds`), so two inputs share a disk only if it has the same colour in both (`P1432.SharedChild`). The colour of the disk a is a
function of the tree OUTSIDE of a (parity of the positive callers above it, `P598.blueAt`), so it does not stand in `P1586.content` and `P1761.inside`,
which show what lies below a. `ColourOf` says that the fields show it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1586
open I01 P1432

/-- Under the law μ the colour of a positive disk around K in U is a Borel function of the fields in U and of the place of the disk. -/
def ColourOf (μ : Measure FieldInput) : Prop :=
  ∀ (K : Set ℂ) (U : Window), IsCompact K → ∃ col : S15.LocalPair U × (ℕ → Bool) → Bool, Measurable col ∧
    ∀ a : S12.Address, ∀ᵐ s ∂μ, DiskAround K U s.1 a →
      P598.blueAt s.1 a = col (S16.localFields U (inputFields .marks s),coreCode s.1 a)

/-- The place of the disk itself stands in its content. -/
theorem place_of_content {v w : SurfaceInput} {a b : S12.Address} (ha : a ≠ []) (hb : b ≠ []) (h : content v a = content w b) :
    coreCode v a = coreCode w b := by
  have h1 := congrFun (congrArg Prod.snd h) []
  have e {c : S12.Address} (hc : c ≠ []) : P598.below' c [] = c := by simp [P598.below',hc]
  change coreCode v (P598.below' a []) = coreCode w (P598.below' b []) at h1
  rwa [e ha, e hb] at h1

end CriticalFK.P1586
