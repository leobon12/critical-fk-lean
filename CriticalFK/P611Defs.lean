import CriticalFK.S49Statements2

/-!

`DMatch.root` asks for the limit of `φ` at the root also when the root is real; `GoodPath` says that the last line cuts off one piece on the old side. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P611
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)
open S49 (Decor SameDecor SplitLoops LoopsBy RealMates Clear flat Reader Reads SameOff offPath StartHole inNode nodeLists pathBead)

/-- `S49.DMatch` with the repaired clause `root`. -/
structure DMatch (x y : Decor) (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ) : Prop where
  surf : S41.OutsideMatch x.1 y.1 K K' φ
  loops : ∃ e : {i : Occurrence x.2 // flat (occurrenceLoop i).trace ⊆ S41.closedH \ K} ≃
      {i : Occurrence y.2 // flat (occurrenceLoop i).trace ⊆ S41.closedH \ K'},
    ∀ i, flat (occurrenceLoop (e i).1).trace = φ '' flat (occurrenceLoop i.1).trace
  clear : Clear x.2 K ∧ Clear y.2 K'
  root : Tendsto φ (𝓝[S41.closedH \ K] ξ) (𝓝 ξ') ∧ ((ξ ∈ H ∧ ξ' ∈ H) ∨ RealMates x.1 y.1 ξ ξ')

/-- `S49.GoodPath` with the clause on the last line. -/
def GoodPath (R : Reader) (𝒞 : Set (Set ℂ)) (s : Side) (σ : List ℕ) (x : S44.Duo) : Prop := ∀ n ≤ σ.length,
  ∃ v, pathBead s σ x n = some v ∧ let c := S44.nodeLine s n v.duo.2; let d := nodeLists s n v
    S41.IsCut 2 (S41.Cut.raw (v.duo.1, c)) d ∧ S41.Weldable2 (S41.Cut.weld (v.duo.1, c) d) ∧ c.finiteTrace ∈ 𝒞 ∧
    (R.node s n v.duo).IsSimpleDisjoint ∧ SplitLoops (R.node s n v.duo) d (R.piece s n v) ∧
    (n = σ.length → ∀ k, ((d s).out k).isSome → k = 0)

/-- `S49.E2_paste` with the repaired `DMatch`. -/
def E2_paste : Prop := ∀ (x y : Decor) (c c' : Curve) (d e : Side → CutData) (Δ Δ' : Side → ℕ → LoopCollection),
  S41.IsCut 2 (S41.Cut.raw (x.1, c)) d → S41.IsCut 2 (S41.Cut.raw (y.1, c')) e →
  S41.Weldable2 (S41.Cut.weld (x.1, c) d) → S41.Weldable2 (S41.Cut.weld (y.1, c') e) → S41.PairRem H c.finiteTrace c'.finiteTrace →
  SplitLoops x.2 d Δ → SplitLoops y.2 e Δ' → ∀ (s : Side) (m : ℕ), ((d s).out m).isSome →
  (∀ t j, (((d t).out j).isSome ↔ ((e t).out j).isSome) ∧ lab (d t).out j = lab (e t).out j ∧
    ((t, j) ≠ (s, m) → ((d t).out j).isSome → SameDecor (fieldAt (d t).out j, Δ t j) (fieldAt (e t).out j, Δ' t j))) →
  ∀ (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ), ξ ∈ S41.closedH → ξ' ∈ S41.closedH →
    DMatch (fieldAt (d s).out m, Δ s m) (fieldAt (e s).out m, Δ' s m) K K' ξ ξ' φ →
    Clear x.2 (S41.inSurface ((d s).piece m) K) → Clear y.2 (S41.inSurface ((e s).piece m) K') →
    ∃ ψ, DMatch x y (S41.inSurface ((d s).piece m) K) (S41.inSurface ((e s).piece m) K')
      (localCoord ((d s).piece m).F ξ) (localCoord ((e s).piece m).F ξ') ψ

/-- `S49.E2_tree` with the repaired `DMatch` and `GoodPath`. -/
def E2_tree : Prop := ∀ (R : Reader), Reads R → ∀ 𝒞 : Set (Set ℂ), S41.RemClass 𝒞 → ∀ (x y : S44.Duo) (s : Side) (σ : List ℕ), σ ≠ [] →
  GoodPath R 𝒞 s σ x → GoodPath R 𝒞 s σ y → (∀ i, SameOff (offPath s σ x i) (offPath s σ y i)) →
  ∀ v v', S44.cell s x σ = some v → S44.cell s y σ = some v' → ∀ (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ), StartHole σ.length K K' ξ ξ' →
    DMatch (v.duo.1, R.cell s σ.length v.duo) (v'.duo.1, R.cell s σ.length v'.duo) K K' ξ ξ' φ →
    ∃ ψ, DMatch (x.1, R.disk x) (y.1, R.disk y) (inNode v K) (inNode v' K') (localCoord v.chart ξ) (localCoord v'.chart ξ') ψ

end CriticalFK.P611
