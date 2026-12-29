import CriticalFK.K13Users
import CriticalFK.P887Twins
import CriticalFK.P1629Normal

/-! P1622: the repaired text of `K13.PairWeyl`. Two changes.
1. The sample spaces are standard Borel, else a coupling of the samples need not exist.
2. The charts of x and y are TWINS and not one code. A mosaic address selects the child of a caller by `(face, cutoff, rank)`, "the child number `rank` among those larger than
`cutoff` central perimeters", and these three numbers belong to the code. A change of the field outside of U changes the sizes of the children, so the same code selects
another child, and the code which selects the same child is another one. The kernels of L7.20, L7.21 read a chart through its local type only, so equal local types are enough. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1622
open I01 P701 P1621

section Pairs
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Two charts of one local type: block b of c covers z + a K in x, block b' of c' covers K in y, and the refined and the whole pieces of the block of y lie in U and are those
of the block of x seen through w ↦ z + a w. -/
def TwinPieces (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (K : Set ℂ) (U : Window)
    (e e' : LocalChartType) (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  (e.1.Separable ∧ e.1.HasReservoir ∧ P1629.Normal e.1) ∧ (e'.1.Separable ∧ e'.1.HasReservoir ∧ P1629.Normal e'.1) ∧ SameLocal e e' ∧
  GoodChart x e.1 e.2 ((fun w => z + a * w) '' K) q.1 ∧ GoodChart y e'.1 e'.2 K q.2 ∧
  (∃ C : Set ℂ, IsCompact C ∧ C ⊆ (U : Set ℂ) ∧ ∀ r, pieceSet y e'.1 e'.2 q.2 r ⊆ pt '' C) ∧
  (∀ r, pieceSet y e'.1 e'.2 q.2 r = affineSphere z a ⁻¹' pieceSet x e.1 e.2 q.1 r) ∧
  ∀ k, wholePiece y e'.1 e'.2 q.2 k = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k

/-- `P701.SameNames` for two charts. -/
def TwinNames (L : BlockLimits Ω) (N : BlockLimits Ω') (e e' : LocalChartType)
    (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  let v := entryData e.1 e.2 (L.cut e.1 q.1)
  let v' := entryData e'.1 e'.2 (N.cut e'.1 q.2)
  v'.2.1 = v.2.1 ∧ ∀ i a, (v'.2.2 i a).map id nodeNames = (v.2.2 i a).map id nodeNames

/-- `P701.SameEntries` for two charts. -/
def TwinValues (t : ℝ) (L : BlockLimits Ω) (N : BlockLimits Ω') (e e' : LocalChartType)
    (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  entryData e'.1 e'.2 (N.cut e'.1 q.2) = convertEntry t (entryData e.1 e.2 (L.cut e.1 q.1))

/-- One normal code for both surfaces is a special case. -/
theorem TwinPieces.of_same {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z a : ℂ} {K : Set ℂ} {U : Window}
    {c : FiniteChartCode} {b : Fin c.blocks} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} (hN : P1629.Normal c) (h : SamePieces x y z a K U c b q) :
    TwinPieces x y z a K U ⟨c,b⟩ ⟨c,b⟩ q := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨⟨h1,h2,hN⟩,⟨h1,h2,hN⟩,P887.same_refl _,h3,h4,h5,h6,h7 b⟩

end Pairs

/-- **`K13.PairWeyl`, repaired.** -/
def TwinWeyl : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    K13.HasExploration (inputLaw x) → K13.HasExploration (inputLaw y) →
    (∃ V : ViewReaders, V.IsBorel ∧ V.Reads x L ∧ V.Reads y N) →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y →
      (∀ᵐ p ∂P, p.1.2 = p.2.2 ∧ ∃ f, IsWeylChange U (-Real.log t) f ∧ p.2.1 = p.1.1 + regular ⊤ f) →
      ∃ Λ : Measure (Pt Ω × Pt Ω'), IsLift x y P Λ ∧
        (fieldsLaw x ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Λ.map fun q => ptInput x q.1) ∧
        (fieldsLaw y ≪ P.map Prod.snd → fieldInputLaw .marks y ≪ Λ.map fun q => ptInput y q.2) ∧
        ∀ᵐ q ∂Λ, ∃ e e', TwinPieces x y 0 1 K U e e' (ptChart q.1,ptChart q.2) ∧
          TwinNames L N e e' (ptChart q.1,ptChart q.2)

/-- `P701.EntriesFromPlaces` (`P701.Gap5`) for twins. -/
def TwinEntries : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F F' : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (t : ℝ), IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F' N →
    0 < t → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ (z a : ℂ) (K : Set ℂ) (U : Window), a ≠ 0 → IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) (q : A → (Ω × MosaicMarks) × (Ω' × MosaicMarks)),
      IsProbabilityMeasure μ → Measurable q →
      μ.map (fun i => (q i).1) ≪ x.primary.law.prod mosaicMarkLaw →
      μ.map (fun i => (q i).2) ≪ y.primary.law.prod mosaicMarkLaw →
      (∀ᵐ i ∂μ, restrictField U (realMarks y (q i).2.1) = restrictField U
        (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) (realMarks x (q i).1.1)) (2 * Real.log ‖a‖ + -Real.log t))) →
      ∀ᵐ i ∂μ, ∀ e e', TwinPieces x y z a K U e e' (q i) → TwinNames L N e e' (q i) → TwinValues t L N e e' (q i)

/-- `P701.CommonBlocks` (`P701.Gap1`) with standard Borel sample spaces for the two extractions. -/
def StandardBlocks : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T : CostUnits) (Φ : UnitReading),
    IsSurface κ x → IsSurface κ' y → T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T →
    IsProfileReading Φ →
    ∃ (r : ℕ → ℕ) (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂) (_ : StandardBorelSpace Ω₁) (_ : StandardBorelSpace Ω₂)
      (x' : RawSurfaceData Ω₁) (y' : RawSurfaceData Ω₂) (L : BlockLimits Ω₁) (N : BlockLimits Ω₂),
      StrictMono r ∧ x'.primary.scale = x.primary.scale ∘ r ∧ y'.primary.scale = y.primary.scale ∘ r ∧
      x'.primary.law.map (fun ω => (surfaceInput x' ω,fun g => surfaceProfiles g x' (T.restrict r) ω)) =
        x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) ∧
      y'.primary.law.map (fun ω => (surfaceInput y' ω,fun g => surfaceProfiles g y' (T.restrict r) ω)) =
        y.primary.law.map (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y T ω)) ∧
      IsSurfaceBlocks (κ.restrict r) x' (T.restrict r) (stageReaders Φ (T.restrict r)) L ∧
      IsSurfaceBlocks (κ'.restrict r) y' (T.restrict r) (stageReaders Φ (T.restrict r)) N

/-- The clause of K13 stands in `IsSurface` (as `P1868.Installed`): a projection after the exchange of the trees. -/
def Installed : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x)

end CriticalFK.P1622
