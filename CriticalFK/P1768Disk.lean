import CriticalFK.P1768Turn
import CriticalFK.P1587Plan
import CriticalFK.P596Rule

/-! P1768: `TurnFree` cut into two statements on charts whose block is ONE disk (`P1587.disksShown`: every disk around K has such a chart). The
raw costs of a block come from a reading Ψ of one finite disk with its tape. (1) `DiskReadout`: a Ψ which does not see the root of the disk,
from whose costs the profiles are read by the turned content alone. (2) `DiskLaw`: for such a Ψ the law of the costs given the input depends on
the turned content only. No other case of Lemma 7.20 is used. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1768
open I01 P701 P1432 P1586

/-- Costs read from one finite disk with its tape, in given units. -/
abbrev DiskReading := (ℕ → ℝ) × (ℕ → ℝ) → S13.TaggedDisk × Seeds → ℕ → ℝ≥0∞

/-- The reading of blocks which reads the first disk of a block. -/
def readerOf (Ψ : DiskReading) : UnitReading := fun u _ _ z => Ψ u ((blockDiskAt z.1 0).1,z.2 0)

/-- The costs in a payload. -/
def costsOf (u : BlockPayload) : ℕ → ℝ≥0∞ := fun i => (u.1 i).2.2.2

theorem costsOf_measurable : Measurable costsOf := measurable_pi_iff.2 fun i =>
  ((measurable_pi_apply i).comp measurable_fst).snd.snd.snd

/-- Number of the boundary slot of D where the fresh caller of D has its source. -/
def sourceSlot {p : ℕ} (D : S03.Disk p) (s : Seeds) : ℕ :=
  ((joinedDisk D).bind fun J => (cyclicSlot p (sourceSeed s J.interior.key)).map Fin.val).getD 0

/-- The first node with its labels counted from the point t; `turnNode` for the finite disk, where the source is a slot. -/
def turnFrom (t : ℝ) (p : S12.PrimaryNode) : S12.PrimaryNode :=
  (p.1,p.2.1,p.2.2.1,0,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,
    fun i => (p.2.2.2.2.2.2.2.1 i).map id fun y => Int.fract (y - t),fun _ => .inl ())

/-- What is seen of a finite disk from its source: the tree with turned labels, and the costs. -/
def diskView (Ψ : DiskReading) (u : (ℕ → ℝ) × (ℕ → ℝ)) (P unit : ℝ) {p : ℕ} (D : S03.Disk p) (s : Seeds) :
    S12.PrimaryInput × (ℕ → ℝ≥0∞) :=
  let T := diskFreshTree D s P unit
  (Function.update T [] ((T []).map id (turnFrom (sourceSlot D s / p))),Ψ u (⟨p,D⟩,s))

/-- The exploration of the fresh caller of D takes a step: the first node has a duration which is not 0. -/
def Moves (P unit : ℝ) {p : ℕ} (D : S03.Disk p) (s : Seeds) : Prop := ∃ v, diskFreshTree D s P unit [] = .inr v ∧ v.2.2.2.2.1 ≠ 0

/-- Ψ does not see the root: a disk D and the same disk E with its root at slot i of D, with the source at the same place, show the same in law, where the first
exploration takes a step. -/
def Rootless (Ψ : DiskReading) : Prop :=
  ∀ (u : (ℕ → ℝ) × (ℕ → ℝ)) (P unit : ℝ) (p : ℕ) (D E : S03.Disk p) (i k : ℕ), k < p → IsReroot D E i →
    joinedDisk D ≠ none → joinedDisk E ≠ none →
    (seedsLaw.restrict {s | sourceSlot D s = (i + k) % p ∧ Moves P unit D s}).map (diskView Ψ u P unit D) =
      (seedsLaw.restrict {s | sourceSlot E s = k ∧ Moves P unit E s}).map (diskView Ψ u P unit E)

/-- The block b of the chart c is one terminal. -/
def OneDisk (c : FiniteChartCode) (b : Fin c.blocks) : Prop := ∃ i, c.rows[b] = [.terminal i]

/-- **Reading.** One rootless reading of finite disks such that the profiles in K are a Borel function of colour, turned content and costs. -/
def DiskReadout : Prop :=
  ∃ Ψ : DiskReading, (∀ u, Measurable (Ψ u)) ∧ Rootless Ψ ∧ ∀ K : Set ℂ, IsCompact K →
    ∃ R : (Bool × Content) × (ℕ → ℝ≥0∞) → SurfaceProfiles, Measurable R ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (L : BlockLimits Ω),
        IsSurfaceBlocks .free x T (stageReaders (readerOf Ψ) T) L → ∀ c : FiniteChartCode, c.Separable → ∀ b, OneDisk c b →
          ∀ a : S12.Address, a ≠ [] → a ≠ [0] → ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects .marks x c b K z →
            entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a →
            blockPlaces .marks x c b z = P1587.diskPlaces (surfaceInput x z.1) a →
            R ((colourAt (surfaceInput x z.1) a,turned (content (surfaceInput x z.1) a)),costsOf (L.actual c b z).2) =
              restrictProfiles K (surfaceProfiles .marks x T z.1)

theorem seen_measurable (a : S12.Address) : Measurable fun m : SurfaceInput × MosaicMarks => turned (content m.1 a) :=
  turned_measurable.comp ((content_measurable a).comp measurable_fst)

/-- **Law.** For a rootless reading, the costs of the disk given input and marks have a law M(turned content): the touching point is not seen. -/
def DiskLaw : Prop :=
  ∀ Ψ : DiskReading, (∀ u, Measurable (Ψ u)) → Rootless Ψ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (L : BlockLimits Ω),
      IsSurfaceBlocks .free x T (stageReaders (readerOf Ψ) T) L →
      ∃ M : Kernel Content (ℕ → ℝ≥0∞), IsMarkovKernel M ∧
        ∀ c : FiniteChartCode, c.Separable → ∀ b, OneDisk c b → ∀ (bound : ℕ) (a : S12.Address), a ≠ [] → a ≠ [0] →
          ∀ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S →
            (∀ m ∈ S, ∃ p, P598.nodeAt m.1 a = some p ∧ p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0) →
            (∀ᵐ z ∂limitChartMeasure x.primary c bound, markedInput x z ∈ S →
              entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a) →
            ((limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' S)).map
                (fun z => (markedInput x z,costsOf (L.actual c b z).2)) =
              (((limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' S)).map (markedInput x)) ⊗ₘ
                M.comap (fun m => turned (content m.1 a)) (seen_measurable a)

/-- `blockDiskAt` is Borel; the raw blocks are countable. -/
theorem readerOf_measurable {Ψ : DiskReading} (h : ∀ u, Measurable (Ψ u)) (u) (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable (readerOf Ψ u c b) := by
  have : Countable S13.TaggedDisk := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))
  have hd : Measurable fun z : BlockAtom c b × BlockSeeds => (blockDiskAt z.1 0).1 := by
    have : Measurable fun z : BlockAtom c b => (blockDiskAt z 0).1 := measurable_of_countable _
    exact this.comp measurable_fst
  exact (h u).comp (hd.prodMk ((measurable_pi_apply 0).comp measurable_snd))

end CriticalFK.P1768
