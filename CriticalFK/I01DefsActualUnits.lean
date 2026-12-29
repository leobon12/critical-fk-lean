import CriticalFK.I01DefsActualSurface
import CriticalFK.S13
import CriticalFK.S16DefsSurvey

/-! Change of the perimeter unit P → λP (Lemma 7.21, p.128): lengths and times are
divided by λ, areas by λ², fractions, signs, order and costs do not change. Also: the
readings which Lemma 7.20 asks for, and the random choice of charts of 7.23. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- t ↦ γ(λt)/λ. -/
def convertPath (r : ℝ) (γ : S12.SidePath) : S12.SidePath :=
  if h : ∃ η : S12.SidePath, ∀ t : ℝ≥0, η t = r⁻¹ • γ (Real.toNNReal r * t) then h.choose else γ

def convertNode (r : ℝ) (v : S12.PrimaryNode) : S12.PrimaryNode :=
  (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1 / ENNReal.ofReal r,
    v.2.2.2.2.2.1 / ENNReal.ofReal (r ^ 2),convertPath r v.2.2.2.2.2.2.1,v.2.2.2.2.2.2.2)

def convertTree (r : ℝ) (T : S12.PrimaryInput) : S12.PrimaryInput := fun a =>
  (T a).map id (convertNode r)

/-- Rows, durations and chunk sizes are all of order P. -/
def convertParameter (r : ℝ) (s : BlockParameter) : BlockParameter :=
  (fun i => s.1 i / r,fun k => convertPath r (s.2 k))

/-- Scalar label 2 is a time, label 3 a perimeter; the reading of costs is kept. -/
def convertReadout (r : ℝ) (v : BlockReadout) : BlockReadout :=
  (convertPath r v.1,v.2.1 / ENNReal.ofReal (r ^ 2),
    (fun i => if i = 2 ∨ i = 3 then v.2.2.1 i / r else v.2.2.1 i),v.2.2.2)

def convertPayload (r : ℝ) (u : BlockPayload) : BlockPayload :=
  (fun i => convertReadout r (u.1 i),fun q => convertTree r (u.2 q))

def convertEntry (r : ℝ) (e : EntryData) : EntryData :=
  (convertParameter r e.1,e.2.1,fun i => convertTree r (e.2.2 i))

def convertSignature (r : ℝ) (v : LocalSignature) : LocalSignature :=
  (v.1,convertEntry r v.2.1,v.2.2)

/-- One Borel reading of raw blocks for all cost units at once (passage, length). It
does not see the perimeter unit, so 7.21 applies to the same readings. -/
abbrev UnitReading := (ℕ → ℝ) × (ℕ → ℝ) → (c : FiniteChartCode) → (b : Fin c.blocks) → LocalReading c b

/-- The family F of a block extraction: the reading at the units of stage j. -/
def stageReaders (Φ : UnitReading) (T : CostUnits) : LocalReaders := fun j =>
  Φ (fun a => T.passage a j,fun a => T.length a j)

/-- The deterministic Borel maps of Lemma 7.20 in the chart g, for tests in K. -/
abbrev ProfileReaders := (c : FiniteChartCode) → Fin c.blocks →
  LocalSignature × BlockPayload → SurfaceProfiles

/-- What Lemma 7.20 says about one reading Φ: on every surface and every chart whose
block b covers K, the profiles in K are read from the local signature and the payload
of b alone. The maps do not change with the perimeter unit. -/
def ReadsProfiles (Φ : UnitReading) (g : ReadChart) (K : Set ℂ) (R : ProfileReaders) : Prop :=
  (∀ c b, Measurable (R c b)) ∧
  (∀ r : ℝ, 0 < r → ∀ c b σ u, R c b (convertSignature r σ,convertPayload r u) = R c b (σ,u)) ∧
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (L : BlockLimits Ω), IsSurfaceBlocks κ x T (stageReaders Φ T) L →
      ∀ c : FiniteChartCode, c.Separable → ∀ b, ∀ᵐ z ∂allChartMeasure x.primary c,
        BlockProtects g x c b K z →
          R c b (localSignature g x L c b z,(L.actual c b z).2) =
            restrictProfiles K (surfaceProfiles g x T z.1)

/-- Pairs (chart, block) of one local type read the raw block in the same way
(the types of the raw atoms are the same: equal numbers of sweeps, chunks, rows, terminals). -/
def LocalUnitReading (Φ : UnitReading) : Prop :=
  ∀ u c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → HEq (Φ u c b) (Φ u c' b')

/-- A reading which serves both charts of the limit sphere and all compact sets. The map R
reads the local type through the first coordinate of the signature only. -/
def IsProfileReading (Φ : UnitReading) : Prop :=
  (∀ u c b, Measurable (Φ u c b)) ∧ LocalUnitReading Φ ∧
  ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∃ R : LocalSignature × BlockPayload → SurfaceProfiles, ReadsProfiles Φ g K fun _ _ => R

instance readChart_countable : Countable ReadChart :=
  ⟨⟨fun g => match g with | .sphere => 0 | .marks => 1 | .finite => 2, by
    intro a b; cases a <;> cases b <;> simp⟩⟩

instance surfaceProfiles_standard : StandardBorelSpace SurfaceProfiles := inferInstance
instance chartProfiles_standard : StandardBorelSpace (ReadChart → SurfaceProfiles) :=
  StandardBorelSpace.pi_countable

def SurfaceKind.restrict : SurfaceKind → (ℕ → ℕ) → SurfaceKind
  | .free, _ => .free
  | .unit n, r => .unit (n ∘ r)

/-! Choice of charts by a common library (pp. 129--134). -/

/-- The library is drawn from the local fields and the pool; the chart, its block and
its marks from the full input, the pool and the library. Nothing reads a profile. -/
structure ChartChoice (U : Window) where
  Lib : Type
  [space : MeasurableSpace Lib]
  library : Kernel (S15.LocalPair U × Seeds) Lib
  choose : Kernel ((FieldInput × Seeds) × Lib) (LocalChartType × MosaicMarks)

attribute [instance] ChartChoice.space

/-- Sample, auxiliary field, pool, library, and the chosen chart with its marks. -/
abbrev ChoiceSample (Ω Lib : Type) :=
  ((Ω × S10.WallSample) × Seeds × Lib) × (LocalChartType × MosaicMarks)

section Choice
variable {Ω : Type} [MeasurableSpace Ω] {U : Window}

def poolData (g : ReadChart) (x : RawSurfaceData Ω) (U : Window) (s : Ω × S10.WallSample)
    (p : Seeds) : S15.LocalPair U × Seeds :=
  (S16.localFields U (inputFields g (fieldInput x s)),p)

def choiceLaw (g : ReadChart) (x : RawSurfaceData Ω) (κ : Kernel FieldInput Seeds)
    (D : ChartChoice U) : Measure (ChoiceSample Ω D.Lib) :=
  (surfaceLaw g x).bind fun s => (κ (fieldInput x s)).bind fun p =>
    (D.library (poolData g x U s p)).bind fun l =>
      (D.choose ((fieldInput x s,p),l)).map fun e => ((s,p,l),e)

/-- The chosen chart is separable, stable, and its block covers K. -/
def ChoiceSucceeds (g : ReadChart) (x : RawSurfaceData Ω) (K : Set ℂ) {Lib : Type}
    (w : ChoiceSample Ω Lib) : Prop :=
  w.2.1.1.Separable ∧ w.2.1.1.HasReservoir ∧ (∃ bound, (w.1.1.1,w.2.2) ∈ stableChartEvent x.primary w.2.1.1 bound) ∧
    BlockProtects g x w.2.1.1 w.2.1.2 K (w.1.1.1,w.2.2)

/-- The chosen marks have a density with respect to the neutral marks, so almost sure
statements on all charts hold on the chosen one. -/
def ChoiceNeutral (g : ReadChart) (x : RawSurfaceData Ω) (κ : Kernel FieldInput Seeds)
    (D : ChartChoice U) : Prop :=
  (choiceLaw g x κ D).map (fun w => (w.1.1.1,w.2)) ≪
    x.primary.law.prod (Measure.count.prod mosaicMarkLaw)

/-- One finite list of signatures, a Borel function of local fields, pool and library. -/
def ChoiceFinite (g : ReadChart) (x : RawSurfaceData Ω) (L : BlockLimits Ω)
    (κ : Kernel FieldInput Seeds) (D : ChartChoice U) : Prop :=
  ∃ (N : (S15.LocalPair U × Seeds) × D.Lib → ℕ)
    (v : (S15.LocalPair U × Seeds) × D.Lib → ℕ → LocalSignature),
    Measurable N ∧ (∀ i, Measurable fun l => v l i) ∧
    ∀ᵐ w ∂choiceLaw g x κ D,
      let l := (poolData g x U w.1.1 w.1.2.1,w.1.2.2)
      ∃ i < N l, localSignature g x L w.2.1.1 w.2.1.2 (w.1.1.1,w.2.2) = v l i

end Choice

/-- Some ball of the plane does not meet U: the ends and the changed part of a field
can be there (p.137). -/
def LeavesRoom (U : Window) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ Disjoint V (U : Set ℂ)

/-- f is smooth, constant near infinity, and equal to a on U. -/
def IsWeylChange (U : Window) (a : ℝ) (f : ℂ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∃ C, HasCompactSupport fun z => f z - C) ∧ ∀ z ∈ (U : Set ℂ), f z = a

theorem convertParameter_one (s : BlockParameter) : (convertParameter 1 s).1 = s.1 := by
  simp [convertParameter]

theorem weylChange_const (U : Window) (a : ℝ) : IsWeylChange U a fun _ => a := by
  refine ⟨contDiff_const,⟨a,?_⟩,fun _ _ => rfl⟩
  rw [show (fun _ : ℂ => a - a) = 0 from funext fun _ => sub_self a]
  exact HasCompactSupport.zero

end CriticalFK.I01
