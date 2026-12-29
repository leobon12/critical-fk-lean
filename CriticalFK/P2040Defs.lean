import CriticalFK.P2006Defs
import CriticalFK.P2058Defs
import CriticalFK.P2040Topo

/-! P2040, plan for `P1552.Gap5` (jumps): the words of the plan. The loops of a caller are the pieces of positive jumps (`loops`); what a route has found up to a time are its trunk and the closed loops
which it has touched (`hull`); a piece of a negative jump is a component of what is left (`free`). Two mates are compared from a REFERENCE time on (`Ref`): the last marker before the meeting point, or
the start. From there the route stays in a small window O₁, so only finitely many large loops matter; what lies outside is one of finitely many states (`Info`, `P2040.ways_finite`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data)
open P1552
open P598 (Inside)

/-! ### One exploration -/

/-- The open region of the caller n on the sphere. -/
def region (D : Data) (n : ℕ) : Set Sph := S11.callerRegion (K13.alone D.1) 0 n

/-- The loops of the caller n which some route finds: the pieces of all positive jumps. -/
def loops (D : Data) (n : ℕ) : Set (Set Sph) :=
  {A | ∃ j σ, ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) < life D n j ∧ 0 < jump D n j σ u ∧ A = piece D n j σ u}

/-- The loops which the route (n,j) has touched up to the time u. -/
def found (D : Data) (n j : ℕ) (u : ℝ≥0) : Set (Set Sph) := {A | A ∈ loops D n ∧ ∃ v ≤ u, track D n j v ∈ closure A}

/-- What the route (n,j) has found up to the time u, and what is left of the region. -/
def hull (D : Data) (n j : ℕ) (u : ℝ≥0) : Set Sph := track D n j '' Iic u ∪ ⋃ A ∈ found D n j u, closure A
def free (D : Data) (n j : ℕ) (u : ℝ≥0) : Set Sph := region D n \ hull D n j u

/-- **Loops** (Gap 1): the loops of a caller are disjoint, and a route finds a loop exactly when it touches it first. -/
structure LoopFacts (w : Full) (V : Visits) : Prop where
  reg : ∀ n, Visited V n → ∀ O : Window, IsCompact (closure (points O)) → S11.InternalCaller (K13.caller w.2.1 n) (points O) →
    region w.2 n = onSphere (K13.caller w.2.1 n).node.domain
  sub : ∀ n, Visited V n → ∀ A ∈ loops w.2 n, IsOpen A ∧ IsConnected A ∧ A ⊆ region w.2 n
  apart : ∀ n, Visited V n → ∀ A ∈ loops w.2 n, ∀ B ∈ loops w.2 n, A ≠ B → Disjoint (closure A) (closure B)
  off : ∀ n, Visited V n → ∀ A ∈ loops w.2 n, ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → track w.2 n j u ∉ A
  touch : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → jump w.2 n j σ u ≠ 0 → track w.2 n j u ∈ closure (piece w.2 n j σ u)
  none : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → jump w.2 n j σ u = 0 → piece w.2 n j σ u = ∅
  new : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → 0 < jump w.2 n j σ u → ∀ v < u, track w.2 n j v ∉ closure (piece w.2 n j σ u)
  first : ∀ n, Visited V n → ∀ A ∈ loops w.2 n, ∀ j (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → track w.2 n j u ∈ closure A →
    (∀ v < u, track w.2 n j v ∉ closure A) → ∃ σ, 0 < jump w.2 n j σ u ∧ piece w.2 n j σ u = A
  few : ∀ n, Visited V n → ∀ O O' : Window, Inside O O' → {A | A ∈ loops w.2 n ∧ (closure A ∩ onSphere O).Nonempty ∧ ¬closure A ⊆ onSphere O'}.Finite

/-- **Cuts** (Gap 2): a negative jump cuts off a component of what is left, which has the tip on its rim and which the route leaves for ever; and conversely. The side is the one of small loops near the
tip which have an arc in common with the rim of the piece. -/
structure CutFacts (w : Full) (V : Visits) : Prop where
  isOpen : ∀ n, Visited V n → ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → IsOpen (free w.2 n j u)
  cut : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → jump w.2 n j σ u < 0 →
    IsComp (piece w.2 n j σ u) (free w.2 n j u) ∧ ∀ v : ℝ≥0, u < v → (v : ℝ≥0∞) < life w.2 n j → track w.2 n j v ∉ closure (piece w.2 n j σ u)
  conv : ∀ n, Visited V n → ∀ j A (u v : ℝ≥0), 0 < u → u < v → (v : ℝ≥0∞) < life w.2 n j → IsComp A (free w.2 n j u) → track w.2 n j u ∈ closure A →
    track w.2 n j v ∉ closure A → ∃ σ, jump w.2 n j σ u < 0 ∧ piece w.2 n j σ u = A
  mark : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → jump w.2 n j σ u < 0 → ∀ N : Set Sph, IsOpen N → track w.2 n j u ∈ N →
    ∃ v : ℝ≥0, 0 < v ∧ v < u ∧ 0 < jump w.2 n j σ v ∧ closure (piece w.2 n j σ v) ⊆ N ∧ (closure (piece w.2 n j σ v) ∩ closure (piece w.2 n j σ u)).Infinite
  side : ∀ n, Visited V n → ∀ j σ τ (v u : ℝ≥0), 0 < v → v < u → (u : ℝ≥0∞) < life w.2 n j → jump w.2 n j σ u < 0 → 0 < jump w.2 n j τ v →
    (closure (piece w.2 n j τ v) ∩ closure (piece w.2 n j σ u)).Infinite → τ = σ

/-- **Tame** (Gap 3): what is left, also without finitely many loops, has only finitely many components in N which lead from K out of N. -/
def TameFacts (w : Full) (V : Visits) : Prop :=
  ∀ n, Visited V n → ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → ∀ S : Set (Set Sph), S.Finite → S ⊆ loops w.2 n → Tame (free w.2 n j u \ ⋃ A ∈ S, closure A)

/-- **Sources** (Gap 4): different callers have different sources. -/
def SourceFacts (w : Full) (V : Visits) : Prop := ∀ n m, Visited V n → Visited V m → ∀ j k, track w.2 n j 0 = track w.2 m k 0 → n = m

/-! ### Copies -/

/-- **Markers** (Gap 5): a route which comes from outside of O₁ to a point of P passes a point of M. -/
def Marked (M : Set Sph) (P O₁ : Window) (w : Full) (V : Visits) : Prop :=
  ∀ n, Visited V n → ∀ j (a u : ℝ≥0), a ≤ u → (u : ℝ≥0∞) < life w.2 n j → track w.2 n j a ∉ onSphere O₁ → track w.2 n j u ∈ onSphere P →
    ∃ c, a ≤ c ∧ c ≤ u ∧ track w.2 n j c ∈ M

/-- **Loops of two copies** (Gap 6): where routes of two callers which look the same in O meet at a point of O₁, they touch loops with the same trace in X, and these are found on the same side. -/
def SameLoops (O₁ O X : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n m, Visited V n → Visited V' m → Look O w.2 n w'.2 m → ∀ j k (v v' : ℝ≥0), (v : ℝ≥0∞) < life w.2 n j → (v' : ℝ≥0∞) < life w'.2 m k →
    track w.2 n j v = track w'.2 m k v' → track w.2 n j v ∈ onSphere O₁ → ∀ A ∈ loops w.2 n, track w.2 n j v ∈ closure A →
      ∃ A' ∈ loops w'.2 m, A' ∩ onSphere X = A ∩ onSphere X ∧ ∀ i i' σ σ' (u u' : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n i → 0 < jump w.2 n i σ u →
        piece w.2 n i σ u = A → 0 < u' → (u' : ℝ≥0∞) < life w'.2 m i' → 0 < jump w'.2 m i' σ' u' → piece w'.2 m i' σ' u' = A' → σ = σ'

/-- The caller n itself, if it lies inside O. -/
def inner (O : Window) (D : Data) (n : ℕ) : Option (Window × ℝ × Fin 3 × Bool) :=
  if S11.InternalCaller (K13.caller D.1 n) (points O) then
    some ((K13.caller D.1 n).node.domain, (K13.caller D.1 n).node.mean, (K13.caller D.1 n).kind, (K13.caller D.1 n).interiorSide) else none

/-- What one sees in O of the route (n,j) up to the time a: the picture of the caller and the past. -/
def key (O : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) : S11.CellPattern × Option (Window × ℝ × Fin 3 × Bool) × Set (Sph × Sph) :=
  (S11.restrictCaller (K13.caller D.1 n) O [], inner O D n,
    {p | p.1 ∈ onSphere O ∧ p.2 ∈ onSphere O ∧ Before D n j p.1 p.2 ∧ Before D n j p.2 (track D n j a)})

/-- The loops of n which meet O₁ and leave O₂. -/
def bigs (O₁ O₂ : Window) (D : Data) (n : ℕ) : Set (Set Sph) := {A | A ∈ loops D n ∧ (closure A ∩ onSphere O₁).Nonempty ∧ ¬closure A ⊆ onSphere O₂}

/-- What one sees in X of the region, of what is found up to the time a, and of the large loops. -/
def info (O₁ O₂ X : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) : Set Sph × Set Sph × Set (Set Sph) :=
  (region D n ∩ onSphere X, hull D n j a ∩ onSphere X, (· ∩ onSphere X) '' bigs O₁ O₂ D n)

/-- **Reference times**: a marker which the route passes on the way from the outside of O₁ to P; or the start, if the source lies in O₁ and the caller leaves O. -/
def Ref (M : Set Sph) (P O₁ O : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) : Prop :=
  (a : ℝ≥0∞) < life D n j ∧ track D n j a ∈ onSphere O ∧
    ((track D n j a ∈ M ∧ ∃ a₀ ≤ a, ∃ u : ℝ≥0, a ≤ u ∧ (u : ℝ≥0∞) < life D n j ∧ track D n j a₀ ∉ onSphere O₁ ∧ track D n j u ∈ onSphere P) ∨
      (a = 0 ∧ track D n j 0 ∈ onSphere O₁ ∧ ¬S11.InternalCaller (K13.caller D.1 n) (points O)))

/-- **Finite list** (Gap 7): all copies together show at reference times only finitely many pasts in O with finitely many pictures in X. -/
def Listed (P O₁ O₂ O X : Window) (ω : ℕ → Full) : Prop :=
  ∀ M : Set Sph, M.Finite → M ⊆ onSphere O → {p | ∃ s V n j a, Tour (ω s) V ∧ Visited V n ∧ Ref M P O₁ O (ω s).2 n j a ∧ p = (key O (ω s).2 n j a, info O₁ O₂ X (ω s).2 n j a)}.Finite

end CriticalFK.P2040
