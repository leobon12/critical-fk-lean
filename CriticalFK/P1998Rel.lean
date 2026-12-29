import CriticalFK.P1622Balls
import CriticalFK.P1622Assembly

/-! P1998: the notions of P1622 for two surfaces whose fields differ by a similarity w ↦ z + a w (y is x seen through it, in the unit t) and by a smooth change which is - log t on U, except in
the closed balls of radius ρ about the points of S. `TwinWeyl` is the case z = 0, a = 1, S = ∅ (`P1998Special`), `TwinBalls` the case of a constant change (`P1998Moves`). So one text serves both.
* `reframe z a v`: the input v with its three marks moved, so that its chart `marks` is the old one seen through the similarity. The relations of P1622 are used for (reframe z a v, v').
* `Partner`: the caller k' of D' is the caller k of D seen through the similarity. Numbers of callers are not kept by similarities, so they are matched by their regions (`K13.Names`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1621 P1622 P598

/-- The field relation of both texts. -/
def MovedFields (t : ℝ) (z a : ℂ) (U : Window) (S : Finset ℂ) (ρ : ℝ) (p : Fields × Fields) : Prop :=
  p.2.2 = (zoomFields z a 0 p.1).2 ∧ ∃ f, IsWeylChange U (-Real.log t) f ∧
    ∀ W : Window, (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (W : Set ℂ)) →
      restrictField W p.2.1 = restrictField W ((zoomFields z a 0 p.1).1 + regular ⊤ f)

/-- The window of x which corresponds to the window V of y: the points w with (w - z)/a in V. -/
def seen (z a : ℂ) (V : Window) : Window := ⟨(fun w : ℂ => a⁻¹ * (w - z)) ⁻¹' (V : Set ℂ),V.isOpen.preimage (by fun_prop)⟩

/-- The marks m i move to the points whose chart coordinate is z + a times the old one (0, 1, ∞ go to z, z + a, ∞). -/
def reframe (z a : ℂ) (v : SurfaceInput) : SurfaceInput :=
  (v.1,(((v.2.1.1.1.1,fun i => (gaugeMap .marks v.2.1.1.1).symm (affineSphere z a (gaugeMap .marks v.2.1.1.1 (v.2.1.1.1.2 i)))),v.2.1.1.2),v.2.1.2),v.2.2)

/-- For the identity the numbers are the same (up to null sets this follows from the second clause). -/
def Partner (z a : ℂ) (D D' : K13.Data) (k k' : ℕ) : Prop :=
  if z = 0 ∧ a = 1 then k' = k else
    ∃ b, K13.Names D.1 (S11.callerRegion (alone D.1) 0 k) b k ∧ K13.Names D'.1 (affineSphere z a ⁻¹' S11.callerRegion (alone D.1) 0 k) b k'

/-- `P1622.SharedEnds` through the similarity. V and O are windows of y. -/
structure MovedEnds (z a : ℂ) (V O : Window) (n : ℕ) (D D' : K13.Data) : Prop where
  field : D'.1.1.1 = (zoomFields z a 0 (D.1.1.2.1,D.1.1.1)).2
  root : if z = 0 ∧ a = 1 then D'.1.1.2.2.1 = D.1.1.2.2.1 else
    S11.wallTrace (S11.comparisonWalls D'.1.1.1) D'.1.1.2.2.1 = affineSphere z a ⁻¹' S11.wallTrace (S11.comparisonWalls D.1.1.1) D.1.1.2.2.1
  spot : affineSphere z a D'.2 = D.2
  first : ∀ k < n, ∀ k', K13.Met D.1 k → Partner z a D D' k k' → affineSphere z a (S11.sourcePoint (alone D'.1) 0 k') = S11.sourcePoint (alone D.1) 0 k ∧
    ∀ i < n, affineSphere z a (S11.targetPoint (alone D'.1) 0 k' i) = S11.targetPoint (alone D.1) 0 k i
  inner : ∀ k k', K13.Met D.1 k → Partner z a D D' k k' → S11.InternalCaller (caller D.1 k) (points (seen z a O)) →
    affineSphere z a (S11.sourcePoint (alone D'.1) 0 k') = S11.sourcePoint (alone D.1) 0 k ∧
      ∀ i, affineSphere z a (S11.targetPoint (alone D'.1) 0 k' i) = S11.targetPoint (alone D.1) 0 k i
  crossing : ∀ k k', K13.Met D.1 k → Partner z a D D' k k' → S11.CrossingCaller (caller D.1 k) (points (seen z a V)) (points (seen z a O)) →
    (S11.sourcePoint (alone D.1) 0 k ∈ onSphere (seen z a V) ∨ S11.sourcePoint (alone D'.1) 0 k' ∈ onSphere V →
      affineSphere z a (S11.sourcePoint (alone D'.1) 0 k') = S11.sourcePoint (alone D.1) 0 k) ∧
    ∀ i, (localTarget D'.1 k' V i).map (affineSphere z a) = localTarget D.1 k (seen z a V) i

/-- `P1622.Linked` through the similarity. -/
structure MovedLink (t : ℝ) (z a : ℂ) (U W : Window) (S : Finset ℂ) (ρ : ℝ) (m : ℕ) (v v' : FieldInput) : Prop where
  fields : MovedFields t z a U S ρ (inputFields .marks v,inputFields .marks v')
  skeleton : Skeleton m (reframe z a v.1) v'.1
  routes : RoutesAgree t (points W) (reframe z a v.1) v'.1
  ends : EndsAgree t (points W) (reframe z a v.1) v'.1

/-- `P1622.FromShared` through the similarity: the good sets do not depend on the balls. -/
def FromMoved (R : ℝ → Window → SurfaceInput → SurfaceInput → Prop) : Prop :=
  ForPairs fun x y _ _ t => ∀ q q', K13.IsExploration q (inputLaw x) → K13.IsExploration q' (inputLaw y) →
    ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U O V W : Window, Inside O U → Inside V O → Inside W V →
    ∃ (B : ℕ → Set Explored) (G : Set Explored), (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ r ∂K13.jointInput x q, ∃ n, r ∈ B n) ∧
      (∀ᵐ r ∂K13.jointInput y q', r ∈ G) ∧
      ∀ ρ, 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) → ∀ n, ∀ r ∈ B n, ∀ r' ∈ G,
        MovedFields t z a U S ρ (fieldsAt r,fieldsAt r') → MovedEnds z a V O n r.2 r'.2 → R t W (reframe z a r.1.1) r'.1.1

/-- The measure Γ reaches, over P, almost every sample of x in B together with almost every partner of its fields (`P1622.Covers`, on B only). -/
def Reaches {F X Y : Type} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (F × F)) [IsFiniteMeasure P] (μ : Measure X) (φ : X → F) (ψ : Y → F) (B : Set X) (Γ : Measure (X × Y)) : Prop :=
  ∀ N : Set (X × F), MeasurableSet N → (∀ᵐ r ∂Γ, (r.1,ψ r.2) ∉ N) → ∀ᵐ x ∂μ, x ∈ B → P.fst.rnDeriv (μ.map φ) (φ x) ≠ 0 → P.condKernel (φ x) {f | (x,f) ∈ N} = 0

/-- A sequence of couplings of fields along balls which shrink to the points of S. -/
structure Shrinking {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (t : ℝ) (z a : ℂ) (U : Window) (S : Finset ℂ) (ρ : ℕ → ℝ)
    (P : ℕ → Measure (Fields × Fields)) : Prop where
  positive : ∀ j, 0 < ρ j
  shrinks : Tendsto ρ atTop (𝓝 0)
  away : ∀ j, ∀ s ∈ S, Disjoint (Metric.closedBall s (ρ j)) (U : Set ℂ)
  left : ∀ j, (P j).map Prod.fst ≪ fieldsLaw x
  right : ∀ j, (P j).map Prod.snd ≪ fieldsLaw y
  moved : ∀ j, ∀ᵐ p ∂P j, MovedFields t z a U S (ρ j) p

def SharedMoves : Prop := ForPairs fun x y _ _ t => ∀ q q', K13.IsExploration q (inputLaw x) → K13.IsExploration q' (inputLaw y) →
  ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U O V : Window, Inside O U → Inside V O →
  ∀ (ρ : ℕ → ℝ) (P : ℕ → Measure (Fields × Fields)) [∀ j, IsProbabilityMeasure (P j)], Shrinking x y t z a U S ρ P →
    ∀ n : ℕ, ∃ (B : ℕ → Set Explored) (Γ : ℕ → Measure (Explored × Explored)), (∀ j, MeasurableSet (B j)) ∧ (∀ᵐ r ∂K13.jointInput x q, ∃ j, r ∈ B j) ∧
      ∀ j, Couples (K13.jointInput x q) (K13.jointInput y q') (Γ j) ∧ (Γ j).map (Prod.map fieldsAt fieldsAt) ≪ P j ∧
        (∀ᵐ r ∂Γ j, MovedEnds z a V O n r.1.2 r.2.2) ∧ Reaches (P j) (K13.jointInput x q) fieldsAt fieldsAt (B j) (Γ j)

section Charts
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `P1622.TwinCharts` through the similarity. -/
def MovedCharts (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (K : Set ℂ) (W : Window) (e e' : LocalChartType)
    (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e q.1 ∧ Good .marks y K (points W) e' q.2 ∧ SameLocal e e' ∧
    ∀ k, wholePiece y e'.1 e'.2 q.2 k = affineSphere z a ⁻¹' wholePiece x e.1 e.2 q.1 k

/-- `P1622.TwinsHave` through the similarity. -/
def MovedHave (S : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω → RawSurfaceData Ω' → BlockLimits Ω → BlockLimits Ω' → ℂ → ℂ → Window →
    LocalChartType → LocalChartType → (Ω × MosaicMarks) × (Ω' × MosaicMarks) → Prop) : Prop :=
  ForPairs fun x y L N t => ∀ (z a : ℂ) (Z : Finset ℂ) (ρ : ℝ), a ≠ 0 → 0 < ρ → ∀ U W : Window, (∀ s ∈ Z, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) → Inside W U →
    ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
    ∀ (m : ℕ) Λ, Couples (ptLaw x) (ptLaw y) Λ → (∀ᵐ q ∂Λ, MovedLink t z a U W Z ρ m (ptInput x q.1) (ptInput y q.2)) →
      ∀ᵐ q ∂Λ, ∀ e e', MovedCharts x y z a K W e e' (ptChart q.1,ptChart q.2) → S x y L N z a W e e' (ptChart q.1,ptChart q.2)

end Charts

/-- `P1622.Gap6` through the similarity. The sets E m do not depend on the balls. -/
def MovedTwins : Prop := ForPairs fun x y _ _ t => ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U W : Window, Inside W U → ∀ K : Set ℂ, IsCompact K → K ⊆ points W →
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), MeasurableSet G → (∀ p ∈ G, Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧
      (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ ρ, 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
      ∀ m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, MovedLink t z a U W S ρ m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map samples ∧
          ∀ᵐ q ∂Λ, ∃ e', MovedCharts x y z a K W e e' (ptChart q.1,ptChart q.2)

def MovedPlaces : Prop := MovedHave fun x y _ _ z a W e e' q =>
  ∀ r, pieceSet y e'.1 e'.2 q.2 r = affineSphere z a ⁻¹' pieceSet x e.1 e.2 q.1 r ∧ pieceSet y e'.1 e'.2 q.2 r ⊆ pt '' closure (points W)

def MovedNames : Prop := MovedHave fun _ _ L N _ _ _ e e' q => TwinNames L N e e' q

end CriticalFK.P1998
