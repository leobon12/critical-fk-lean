import CriticalFK.P660Plan

/-! P1179: separating the primitive observations without changing their
empty-set convention or the order of the almost-everywhere quantifiers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1179
open S48 I01

/-- The five geometric cases; fresh requests have empty cells. -/
def observationKind : MosaicRequest → ℕ
  | .fresh _ => 0
  | .sweep _ _ _ => 1
  | .terminal _ _ => 2
  | .bridge _ _ => 3
  | .face _ _ | .chunk _ _ _ _ => 4
  | .central _ _ => 5

/-- The actual cell read at a fixed position, including a missing position. -/
def observationCell (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks)
    (i j : ℕ) : Set ST1.Sphere :=
  (((finiteMosaicPieces (p.finite j ()) (p.scale j) h m)[i]?).map
    (fun q => p.placement () j '' q.cell)).getD ∅

/-- The two directions of the required estimate, for one position. -/
def CellCauchy (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks) (i : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
    (∀ z ∈ observationCell p h m i j,
      ∃ w ∈ observationCell p h m i k, dist z w < ε) ∧
    (∀ w ∈ observationCell p h m i k,
      ∃ z ∈ observationCell p h m i j, dist z w < ε)

/-- The premise in `PrimaryObservationCauchy`, with its original quantifiers. -/
def EventuallyValid (p : PrimaryData Unit) (h : ℕ) (m : MosaicMarks) : Prop :=
  ∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ()) (p.scale j) h m,
    q.Valid (p.scale j) (mosaicRequests h) m

/-- One geometric case at one sequence. The marks can depend on this sequence,
as in the statement being proved. -/
def CaseCauchy (p : PrimaryData Unit) (kind : ℕ) : Prop :=
  ∀ h, ∀ᵐ m ∂mosaicMarkLaw, EventuallyValid p h m →
    ∀ i r, (mosaicRequests h)[i]? = some r → observationKind r = kind →
      CellCauchy p h m i

/-- One case, with exactly the hypotheses of P660's deterministic assertion. -/
def ObservationCase (kind : ℕ) : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L,
      P660.Seen Φ P x q e H L →
      ExplorationMesh (P660.oneData P x H L) →
      PrimaryRequests (P660.oneData P x H L) →
        CaseCauchy (P660.oneData P x H L) kind

theorem pieces_get {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks}
    {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) :
    (finiteMosaicPieces x P h m)[i]? =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  simp [finiteMosaicPieces, List.getElem?_zipIdx, hi]

theorem fresh_empty (p : PrimaryData Unit) {h i : ℕ} {m : MosaicMarks}
    {a : S12.Address} (hi : (mosaicRequests h)[i]? = some (.fresh a)) (j : ℕ) :
    observationCell p h m i j = ∅ := by
  simp [observationCell, pieces_get hi, readMosaicPiece, MosaicPiece.cell]

/-- Fresh requests need neither validity nor an exceptional set of marks. -/
theorem fresh_cauchy (p : PrimaryData Unit) {h i : ℕ} {m : MosaicMarks}
    {a : S12.Address} (hi : (mosaicRequests h)[i]? = some (.fresh a)) :
    CellCauchy p h m i := by
  intro ε hε
  refine ⟨0, fun j _ k _ => ?_⟩
  simp [fresh_empty p hi]

/-- Finite intersection of the five mark events, followed by the one-point
sample-space quantifier. No measurable choice of limits is required. -/
theorem observationCauchy_of_cases (p : PrimaryData Unit)
    (h1 : CaseCauchy p 1) (h2 : CaseCauchy p 2) (h3 : CaseCauchy p 3)
    (h4 : CaseCauchy p 4) (h5 : CaseCauchy p 5) :
    PrimaryObservationCauchy p := by
  intro h
  apply Eventually.of_forall
  intro u
  cases u
  filter_upwards [h1 h, h2 h, h3 h, h4 h, h5 h] with m a1 a2 a3 a4 a5
  intro hv i hi
  obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests h)[i]? = some r :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  cases r with
  | fresh a => exact fresh_cauchy p hr
  | sweep a t u => exact a1 hv i _ hr rfl
  | terminal a t => exact a2 hv i _ hr rfl
  | bridge a ε => exact a3 hv i _ hr rfl
  | face a ε => exact a4 hv i _ hr rfl
  | chunk a ε t u => exact a4 hv i _ hr rfl
  | central t u => exact a5 hv i _ hr rfl

end CriticalFK.P1179
