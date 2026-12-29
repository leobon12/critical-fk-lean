import CriticalFK.P1432Assembly
import CriticalFK.P598Tree
import CriticalFK.K14Blue

/-! P1432: an isolated positive caller and the signatures of its available charts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1432
open I01 P701

/-- A noncentral, positive caller whose whole cell lies in U and contains a
uniform neighbourhood of K. The source is fresh, so there is no inherited list. -/
def DiskAround (K : Set ℂ) (U : Window) (v : SurfaceInput) (a : S12.Address) : Prop :=
  a ≠ [] ∧ a ≠ [0] ∧ ∃ p, P598.nodeAt v a = some p ∧ p.2.1 = true ∧
    0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0 ∧
    P598.core .marks v a ⊆ pt '' (U : Set ℂ) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, pt '' Metric.closedBall z δ ⊆ P598.core .marks v a

/-- The callers can have different ancestral addresses. `SameChild` renumbers
all birth numbers below the two roots and compares their entire embedded trees. The two disks have the same colour; it is the parity of the positive callers above the disk (`P598.blueAt`). -/
def SharedChild (K : Set ℂ) (U : Window) (v w : SurfaceInput) : Prop :=
  ∃ a b, DiskAround K U v a ∧ DiskAround K U w b ∧ P598.SameChild .marks v a w b ∧
    P598.blueAt v a = P598.blueAt w b

theorem sharedChild_refl {K : Set ℂ} {U : Window} {v : SurfaceInput} {a : S12.Address}
    (h : DiskAround K U v a) : SharedChild K U v v := by
  obtain ⟨p,hp,-⟩ := h.2.2
  exact ⟨a,a,h,h,P598.sameChild_refl .marks v a hp,rfl⟩

/-- Restore the complete local type: `P598.blockData` keeps only its piece kinds. -/
def signatureOf (s : P598.BlockData × (LocalChartType × MosaicMarks)) : LocalSignature :=
  (localNumber s.2.1,s.1.2)

theorem signatureOf_measurable : Measurable signatureOf :=
  ((measurable_of_countable (localNumber : LocalChartType → ℕ)).comp
    measurable_snd.fst).prodMk measurable_fst.snd

/-- A finite measure of all available local signatures, over chart codes and marks. -/
def signatureKernel (G : Set P598.Marked) (f : P598.Marked → P598.BlockData) :
    Kernel SurfaceInput LocalSignature := (P598.chartKernel G f).map signatureOf

instance (G : Set P598.Marked) (f : P598.Marked → P598.BlockData) :
    IsFiniteKernel (signatureKernel G f) := by unfold signatureKernel; infer_instance

/-- Nonzero overlap suffices when one function is almost surely constant for
each of two measures. No measurable choice of a point in the overlap is needed. -/
theorem equal_of_overlap {A B : Type} [MeasurableSpace A] {μ ν : Measure A}
    {f : A → B} {b c : B} (hb : ∀ᵐ a ∂μ, f a = b) (hc : ∀ᵐ a ∂ν, f a = c)
    (h : ∃ η : Measure A, η ≠ 0 ∧ η ≪ μ ∧ η ≪ ν) : b = c := by
  obtain ⟨η, hη, hμ, hν⟩ := h
  have : NeZero η := ⟨hη⟩
  have hboth : ∀ᵐ a ∂η, f a = b ∧ f a = c := by
    filter_upwards [hμ.ae_le hb, hν.ae_le hc] with a h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨a, ha, ha'⟩ := hboth.exists
  exact ha.symm.trans ha'

end CriticalFK.P1432
