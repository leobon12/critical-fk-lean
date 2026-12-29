import CriticalFK.P1893Plan

/-! P1925. The words of the plan for `H22.Gap7`, the sum over the hidden data (sides of the jumps, places, target lists).
Near a typical scale the sides are finitely many, the places are fixed by key and sides, and the rest is a counting problem: each list entry which no
coordinate records is a letter, the cell of the rim in which it lies, and whether a list occurs depends on the letters only.
Words: a reader is a caller on which a request works, a loose caller is kept whole and inherits a list (`P1893.Loose`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1925
open I01 P1402
open P1302 (callers readsTarget)
open P1751 (requests rimLen)
open P1893 (Generic Draft Loose ListsOk SameKind codeAt keyOf codeFrom ifaceWith)
open H22 (pool layout TakenBy hiddenSum markCell)

/-- Sides of the designated jumps. -/
def sides (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : List (List F14.Side) := (layout c P m x).map Prod.fst

/-- A typical chart with the code c, the key k at the bounded marks m, and the sides σ. -/
structure Good (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) (m : MosaicMarks) (σ : List (List F14.Side)) (x : PalmSample) : Prop where
  marks : boundedChartMarks c bound m
  draft : Draft c P m x
  code : codeAt c P m x = c
  key : keyOf c P m x = k
  side : sides c P m x = σ

/-- A statement on all usual keys near s, from some index on. -/
def NearAt (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (s : ChartScales) (S : ℕ → RawChartKey c → Prop) : Prop :=
  ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ k, KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V → S j k

/-! ## Slots of the rim of a birth -/

/-- The slot number v of the rim of b, counted from its source. -/
def slotAt (x : PalmSample) (b : S12.Address) (v : ℕ) : ℕ := ((mosaicCaller x b).bind fun d => d.originalRim[v]?).getD 0

/-- The caller a may take the slot number v of the rim of the birth b as its target (the text in `H22.TakenBy`). -/
def May (x : PalmSample) (b a : S12.Address) (v : ℕ) : Prop := ∃ d e t, mosaicCaller x b = some d ∧ mosaicCaller x a = some e ∧
  d.originalRim[v]? = some t ∧ t ∈ e.eligible ∧ t ≠ e.active

theorem takenBy_iff {x : PalmSample} {b a : S12.Address} {l : List ℕ} {i : ℕ} : TakenBy x b a l i ↔
    (∃ v, l[i]? = some v ∧ May x b a v) ∧ ∀ i' < i, ∀ v, l[i']? = some v → ¬ May x b a v := Iff.rfl

/-- Numbers of slots which may be the targets of the loose callers. -/
def Fits (c : FiniteChartCode) (x : PalmSample) (τ : S12.Address → ℕ) : Prop := ∀ a, Loose c x a → May x (poolBirth x a) a (τ a)

/-- The code read off the interfaces of x, if the loose callers had the targets number τ. -/
def codeWith (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (τ : S12.Address → ℕ) : FiniteChartCode :=
  codeFrom c.key c.groups (ifaceWith c P m x fun a => slotAt x (poolBirth x a) (τ a))

/-- The ports whose interfaces do not depend on the targets of the loose callers. -/
def FirmPort (c : FiniteChartCode) (x : PalmSample) (q : BoundaryPort) : Prop :=
  q ∈ chartPorts c.key.requests true ++ chartPorts c.key.requests false ∧ ∀ a, (requests c)[q.1]? = some (.terminal a .start) → ¬ Loose c x a

/-- The labels t, t' both miss the interface I, or their indices are neighbours (upwards or downwards). -/
def Step (up : Bool) (I : List (ℕ × ℕ)) (t t' : ℕ) : Prop := (∀ i, (t, i) ∉ I ∧ (t', i) ∉ I) ∨
  ∃ i, if up then (t, i) ∈ I ∧ (t', i + 1) ∈ I else (t, i + 1) ∈ I ∧ (t', i) ∈ I

/-- Something ends between the slots number w and w + 1 of the rim of b: the rim itself, what a caller may take, the disk of a loose
caller, or an interface on the disk of a loose caller. -/
def Rough (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (b : S12.Address) (w : ℕ) : Prop :=
  rimLen x b ≤ w + 1 ∨ (∃ a ∈ callers c, poolBirth x a = b ∧ ¬ (May x b a w ↔ May x b a (w + 1))) ∨
  ∃ a e, Loose c x a ∧ poolBirth x a = b ∧ mosaicCaller x a = some e ∧ May x b a w ∧
    (e.disk.boundary.idxOf (slotAt x b (w + 1)) ≠ e.disk.boundary.idxOf (slotAt x b w) + 1 ∨
      ∃ q, FirmPort c x q ∧ ∀ up, ¬ Step up (chartInterface x P c.key.requests m q) (slotAt x b w) (slotAt x b (w + 1)))

/-- Each firm interface meets the disk of a loose caller in few arcs, all in one direction. -/
def FewArcs (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (C : ℕ) : Prop :=
  ∀ a e, Loose c x a → mosaicCaller x a = some e → ∀ q, FirmPort c x q → ∃ up : Bool,
    {p | p + 1 < e.disk.boundary.length ∧ ¬ Step up (chartInterface x P c.key.requests m q) (e.disk.boundary[p]?.getD 0)
      (e.disk.boundary[p + 1]?.getD 0)}.ncard ≤ C

/-! ## The statements between the pieces -/

/-- Near a typical scale the sides fix the kind of a chart. -/
def OneKind : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
  ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ k k', KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
    KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V → ∀ σ m x m' x', Good c bound (P j) k m σ x → Good c bound (P j') k' m' σ x' →
      SameKind c (P j) m x (P j') m' x'

/-- At one key near a typical scale: a chart at some marks is a chart at all marks which occur, and the sides fix the places and the rims. -/
def OneKey : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
  NearAt c P ok s fun j k => ∀ σ m x σ' m' y, Good c bound (P j) k m σ x → Good c bound (P j) k m' σ' y →
    Good c bound (P j) k m' σ x ∧ layout c (P j) m' x = layout c (P j) m x ∧
      (σ' = σ → layout c (P j) m' y = layout c (P j) m x ∧ ∀ b ∈ callers c, rimLen y b = rimLen x b)

/-- Near a typical scale the same sides occur at all usual keys. -/
def SidesOccur : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
  ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ k k', KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
    KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V → ∀ σ m x, Good c bound (P j) k m σ x → ∃ m' y, Good c bound (P j') k' m' σ y

/-- The rough places of the rims, in units of P, are finitely many continuous functions of the scales on a neighbourhood V of a typical scale.
They have the same order on V: `e b 0 = 0`, and `e b (n b)` is the length of the rim. -/
def RoughNear : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s → ∀ σ,
  ∃ (V : Set ChartScales) (n : S12.Address → ℕ) (e : S12.Address → ℕ → ChartScales → ℝ) (η : ℝ), IsOpen V ∧ s ∈ V ∧ 0 < η ∧
    (∀ b i, ContinuousOn (e b i) V) ∧ (∀ b, 0 < n b ∧ ∀ s' ∈ V, e b 0 s' = 0 ∧ ∀ i < n b, e b i s' < e b (i + 1) s') ∧
    ∀ s' ∈ V, ∀ δ > 0, NearAt c P ok s' fun j k => ∀ m x, Good c bound (P j) k m σ x →
      (∀ b ∈ callers c, poolBirth x b = b → |(rimLen x b : ℝ) / P j - e b (n b) s'| ≤ δ ∧
        ∀ w < rimLen x b, Rough c (P j) m x b w → ∃ i ≤ n b, |(w : ℝ) / P j - e b i s'| ≤ δ) ∧
      ∀ a, Loose c x a → η * P j ≤ ({v | May x (poolBirth x a) a v}.ncard : ℝ)

/-- Few arcs, one bound for each code. -/
def ArcsBounded : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ C : ℕ, ∀ P : ℝ, 1 < P → ∀ m x, Draft c P m x → codeAt c P m x = c →
  FewArcs c P m x C

/-- The code does not change while the loose targets move over smooth places. -/
def Smooth : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ C : ℕ, ∃ C' : ℕ, ∀ P : ℝ, 1 < P → ∀ m x, Draft c P m x → codeAt c P m x = c →
  FewArcs c P m x C → ∀ τ τ', Fits c x τ → Fits c x τ' →
    (∀ a, Loose c x a → ∀ w, Rough c P m x (poolBirth x a) w → w + C' < min (τ a) (τ' a) ∨ max (τ a) (τ' a) + C' < w) →
      codeWith c P m x τ = codeWith c P m x τ'

/-- At a fixed place θ of a rim (in units of P), off a countable set, it does not depend on the chart who may take this slot, nor whether the code is c
when the loose targets stand at such places. -/
def PlacesFixed : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s → ∀ σ,
  ∃ N : Set ℝ, N.Countable ∧
    (∀ θ : ℝ, 0 < θ → θ ∉ N → ∀ a ∈ callers c, ∃ r : Prop, NearAt c P ok s fun j k => ∀ m x, Good c bound (P j) k m σ x →
      ⌊θ * P j⌋₊ < rimLen x (poolBirth x a) → (May x (poolBirth x a) a ⌊θ * P j⌋₊ ↔ r)) ∧
    ∀ θ : S12.Address → ℝ, (∀ a, 0 < θ a ∧ θ a ∉ N) → ∃ r : Prop, NearAt c P ok s fun j k => ∀ m x, Good c bound (P j) k m σ x →
      Fits c x (fun a => ⌊θ a * P j⌋₊) → (codeWith c (P j) m x (fun a => ⌊θ a * P j⌋₊) = c ↔ r)

/-- The rims are cut into cells which move continuously with the scale; away from the ends of the cells the cell tells who may take a slot, and whether
the code is c when the loose targets stand there. -/
def CellsFixed : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s → ∀ σ,
  ∃ (V : Set ChartScales) (n : S12.Address → ℕ) (e : S12.Address → ℕ → ChartScales → ℝ) (E : S12.Address → Set ℕ) (R : (S12.Address → ℕ) → Prop),
    IsOpen V ∧ s ∈ V ∧ (∀ b i, ContinuousOn (e b i) V) ∧ (∀ b, 0 < n b ∧ ∀ s' ∈ V, e b 0 s' = 0 ∧ ∀ i < n b, e b i s' < e b (i + 1) s') ∧
    ∀ s' ∈ V, ∀ δ > 0, NearAt c P ok s' fun j k => ∀ m x, Good c bound (P j) k m σ x →
      (∀ b ∈ callers c, poolBirth x b = b → |(rimLen x b : ℝ) / P j - e b (n b) s'| ≤ δ) ∧
      (∀ a ∈ callers c, ∀ v < rimLen x (poolBirth x a), ∀ i < n (poolBirth x a), e (poolBirth x a) i s' + δ < (v : ℝ) / P j →
        (v : ℝ) / P j < e (poolBirth x a) (i + 1) s' - δ → (May x (poolBirth x a) a v ↔ i ∈ E a)) ∧
      (∀ a, Loose c x a → ∃ i < n (poolBirth x a), i ∈ E a) ∧
      ∀ τ ζ : S12.Address → ℕ, (∀ a, Loose c x a → τ a < rimLen x (poolBirth x a) ∧ ζ a < n (poolBirth x a) ∧ ζ a ∈ E a ∧
          e (poolBirth x a) (ζ a) s' + δ < (τ a : ℝ) / P j ∧ (τ a : ℝ) / P j < e (poolBirth x a) (ζ a + 1) s' - δ) →
        (codeWith c (P j) m x τ = c ↔ R ζ)

/-- The targets of one chart. `f d` is the number of the list entry which the reader d takes: syntax of the code. -/
structure Targets (c : FiniteChartCode) (f : S12.Address → ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  index : ∀ d, readsTarget c d → targetPoolIndex x d = some (f d)
  /-- the coordinates record exactly these entries -/
  count : ∀ b ∈ callers c, P1751.recorded c b = {i | ∃ d, readsTarget c d ∧ poolBirth x d = b ∧ f d = i}.ncard
  /-- the own lists are admissible, and their targets give the code c -/
  own : ListsOk c x (pool c x)
  code : ∃ τ, Fits c x τ ∧ codeWith c P m x τ = c ∧ ∀ a, Loose c x a → ∀ q, pool c x (poolBirth x a) = some q →
    ∃ i, TakenBy x (poolBirth x a) a q.2 i ∧ q.2[i]? = some (τ a)
  /-- a loose caller may not take the target of a reader -/
  apart : ∀ d a, readsTarget c d → Loose c x a → poolBirth x d = poolBirth x a → ∀ q, pool c x (poolBirth x a) = some q →
    ∀ v, q.2[f d]? = some v → ¬ May x (poolBirth x a) a v
  /-- the key fixes the recorded entries -/
  same : ∀ m' y, Draft c P m' y → codeAt c P m' y = c → keyOf c P m' y = keyOf c P m x → ∀ d, readsTarget c d →
    ∀ q q', pool c x (poolBirth x d) = some q → pool c y (poolBirth y d) = some q' → q'.2[f d]? = q.2[f d]?

def TargetsKnown : Prop := ∀ c : FiniteChartCode, c.Separable → ∃ f : S12.Address → ℕ, ∀ P : ℝ, 1 < P → ∀ m x, Draft c P m x →
  codeAt c P m x = c → (∃ τ, Fits c x τ) → Targets c f P m x

/-! ## Words -/

/-- Weight of a tuple of words whose letters are independent. -/
def wordMass {ι A : Type} [Fintype ι] (p : ι → A → ℝ) (w : ι → List A) : ℝ := ∏ b, ((w b).map (p b)).prod

/-- From the letter number M on, one letter of Z b is missing in the word w b, but for its last letter. The letter `none` is a slot
near an end of a cell. -/
def Late {ι : Type} {q : ℕ} (M : ℕ) (Z : ι → Finset (Fin q)) (w : ι → List (Option (Fin q))) : Prop :=
  ∀ b, (w b).length ≤ M ∨ ∃ z ∈ Z b, ∀ i, M ≤ i → i + 1 < (w b).length → (w b)[i]? ≠ some (some z)

/-- Laws of the letters. -/
def IsLaw {ι : Type} {q : ℕ} (p : ι → Option (Fin q) → ℝ) : Prop := ∀ b, (∀ a, 0 ≤ p b a) ∧ ∑ a, p b a = 1

/-- The mass of a set of late words is a continuous function of the law of the letters. -/
def WordSums : Prop := ∀ (ι : Type) [Fintype ι] (q M : ℕ) (Z : ι → Finset (Fin q)) (p₀ : ι → Option (Fin q) → ℝ), IsLaw p₀ →
  (∀ b, ∀ z ∈ Z b, 0 < p₀ b (some z)) → ∀ ε > 0, ∃ δ > 0, ∀ p, IsLaw p → (∀ b a, |p b a - p₀ b a| ≤ δ) →
    ∀ L : Set (ι → List (Option (Fin q))), (∀ w ∈ L, Late M Z w) →
      Summable (fun w : L => wordMass p w) ∧ |∑' w : L, wordMass p w - ∑' w : L, wordMass p₀ w| ≤ ε

/-- Lists of slots, sorted by the words of their cells. -/
def Regroup : Prop := ∀ (ι A : Type) [Fintype ι] [Fintype A] (N : ι → ℕ), (∀ b, 0 < N b) → ∀ (κ : ι → ℕ → A) (L : Set (ι → List A)),
  ∑' l : {l : ι → List ℕ | (∀ b, ∀ v ∈ l b, v < N b) ∧ (fun b => (l b).map (κ b)) ∈ L}, ∏ b, ((N b : ℝ≥0∞)⁻¹) ^ (l.1 b).length =
    ∑' w : L, ENNReal.ofReal (wordMass (fun b a => (((Finset.range (N b)).filter fun v => κ b v = a).card : ℝ) / N b) w.1)

/-! ## The sum near one typical scale -/

/-- The claim of `H22.Gap7` on a neighbourhood of each typical scale. -/
def LocalSum : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
  ∃ (V : Set ChartScales) (F : ChartScales → ℝ), IsOpen V ∧ s ∈ V ∧ ContinuousOn F V ∧ (∀ s' ∈ V, 0 ≤ F s') ∧
    ∀ s' ∈ V, ∀ δ > 0, NearAt c P ok s' fun j k => ∀ m ∈ markCell c bound (P j) k, hiddenSum c (P j) m k ≠ ∞ ∧
      |(hiddenSum c (P j) m k).toReal - F (keyScales c (P j) k)| ≤ δ

end CriticalFK.P1925
