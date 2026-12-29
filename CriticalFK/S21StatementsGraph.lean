import CriticalFK.S21DefsEvents

noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.S21

/-- D11.2-TimeNodes, p.200: full-leaf gap blocks and regular centers have the
claimed geometry and node count. from: D11.2-Code, U11.2-Representatives. -/
def D11_2_TimeNodes : Prop := ∀ (n : ℕ) (F : Leaves n) (s : Scales),
  0 < s.T → 2 ≤ s.R → ∀ U : ℝ, ∀ j : ℕ,
    (F.nodes (s.r j) j).card ≤ F.m s U j ∧
    (∀ e f, F.node (s.r j) e ≠ F.node (s.r j) f →
      8 * s.r j < |(F.time e : ℝ) - F.time f|) ∧
    (∀ e, F.RegularCenter (s.r j) s.R j e → ∀ f,
      (F.node (s.r j) f = F.node (s.r j) e →
        |(F.time f : ℝ) - F.time e| < s.r j / (s.R : ℝ) ^ 4) ∧
      (F.node (s.r j) f ≠ F.node (s.r j) e →
        40 * s.r j < |(F.time f : ℝ) - F.time e|)) ∧
    (∀ v, F.Regular (s.r j) s.R j v →
      ∃ e, F.center (s.r j) s.R j v = some e ∧ F.RegularCenter (s.r j) s.R j e)

/-- Deterministic first part of L11.4, independent of the word and grid phase. -/
def IrregularBound : Prop := ∀ R : ℕ, 2 ≤ R → ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (F : Leaves n) (s : Scales) (U : ℝ), s.R = R → 0 < s.T →
    (∑ j ∈ Finset.range (s.J + 1), ((F.irregularBoxes s U j).card : ℝ)) ≤ C * n

/-- Grid translation is independent of the true leaves and word. The actual
last-jump representatives are allowed to depend on U. Constants multiplying
V/R are absolute; C_R is paid per entry. -/
def RepresentativeGridBound : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ ζ : ℝ, 0 < ζ → ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
  ∃ C_R t₀ : ℝ, 0 < C_R ∧ 1 < t₀ ∧
  ∀ (n : ℕ) (F : Leaves n) (replace : Fin n → Bool)
    (X : ℤ → Fin 2 → ℤ) (s : Scales), s.R = R → t₀ ≤ s.r s.J →
    (∀ e, 0 ≤ F.time e ∧ (F.time e : ℝ) ≤ s.T ∧ F.depth e ≤ s.J) →
    gridTranslation s.T {U | let G := representativeLeaves F replace X s U
      C_R * n + C / R * G.V s U < gridExcess G s U} ≤ ENNReal.ofReal ζ

/-- L11.4, pp.200–201: irregular boxes cost linearly many leaves and witnessed
representatives have small grid excess. from: E11.1, D11.2-Code,
D11.2-TimeNodes, U11.2-Representatives. -/
def L11_4 : Prop := IrregularBound ∧ RepresentativeGridBound

/-- E11.7, p.201: the probabilistic second assertion of L11.4.
from: L11.4. It is not simultaneous over arbitrary forced representatives. -/
def E11_7 : Prop := RepresentativeGridBound

/-- D11.2-Graph, p.201: every component has a base, and singleton/nonsingleton
counts obey the exact inequalities, including loops and empty graphs.
from: D11.2-Code, D11.2-TimeNodes, E11.5. -/
def D11_2_Graph : Prop := ∀ (n m J : ℕ) (D : EqualityData n m), D.Valid J →
  ∀ (r : ℝ) (j : ℕ), 0 < r → j ≤ J →
  (∀ v ∈ D.components r j, ∃ e ∈ D.bases,
    D.component r j (D.leaves.node r e) = v) ∧
  D.u r j + D.c r j ≤ D.bases.card ∧ 2 * D.c r j ≤ D.v r j ∧
  D.u r j + D.v r j = (D.leaves.nodes r j).card

/-- E11.8, p.201: explicit finite duration bound for imprecise rows. In the
retained event substitute sum D ≤ ε(N+V); n₀(sqrt L+1)=o(N).
from: E11.1, E11.5, E11.6, D11.2-Graph. Equality in width is precise. -/
def E11_8 : Prop := ∀ (n m : ℕ) (D : EqualityData n m) (s : Scales) (C L : ℝ),
  2 ≤ s.R → 1 < s.r (s.J + 1) → 1 ≤ C → 0 ≤ L →
  (∀ e, (D.row e).depth ≤ s.J ∧ (D.row e).width =
    rowTolerance C (s.P (D.row e).depth) L (D.row e).erasureBin) →
  s.g * (∑ j ∈ Finset.range (s.J + 1), ((D.imprecise s j).card : ℝ)) ≤
    (∑ e, ((D.row e).erasureBin : ℝ)) +
      m * (Real.sqrt L + Real.log (2 * C) + 2 * s.g)

/-- Necessary wall at either endpoint; retaining a leaf anchor avoids a false
deterministic height-Lipschitz assertion when shifting to the regular center. -/
def SelectedWalls : Prop := ∀ (n m : ℕ) (D : EqualityData n m)
    (X : ℤ → Fin 2 → ℤ) (s : Scales), 16 ≤ s.R → 0 < s.T →
    RowsHold X D → ∀ (j : ℕ) (v : Fin n) (e : Fin m),
    D.leaves.Regular (s.r j) s.R j v → D.selectedRow s j v = some e →
    let a := D.row e
    let source := D.leaves.node (s.r j) a.source = v
    let t := if source then D.leaves.time a.source else D.leaves.time a.target
    let q := if source then D.leaves.time a.target else D.leaves.time a.source
    let c := if source then a.sourceCoord else a.targetCoord
    PositiveBit X t ⟨c, decide (t < q)⟩ (4 * s.r (j + 1)) (s.r j / 2) (s.P (j + 1)) ∧
    ∃ center, D.leaves.center (s.r j) s.R j v = some center ∧
      |(t : ℝ) - D.leaves.time center| < s.r j / (s.R : ℝ) ^ 4

/-- E11.9, p.201: the coarse contribution is independent of d and R. The
displayed finite error becomes o_d(N) for the slow stride and o(N/L) failures.
from: E11.2, L11.1, D11.2-Graph, E10.1. Irregularity is a separate loss. -/
def E11_9 : Prop := ∃ Cabs : ℝ, 0 < Cabs ∧
  ∀ (d R h : ℕ) (C₀ aPlus bMinus b : ℝ), 0 < d → 2 ≤ R →
    0 < C₀ → 1 < aPlus → aPlus < bMinus → bMinus < b →
  ∃ C : ℝ, 0 < C ∧ ∀ (n m K φ : ℕ) (D : EqualityData n m) (s : Scales)
    (failed : Finset ℕ), D.Valid s.J → D.bases.card ≤ d → s.R = R → s.b = b →
    1 ≤ s.N → 0 < s.T → 0 < K → φ < K →
    (∀ e ∈ D.bases, ∀ f ∈ D.bases,
      |(D.leaves.time e : ℝ) - D.leaves.time f| ≤ C₀ * s.T * Real.exp (-s.N)) →
    let cov := fun j => coveredSingletons D s j
      (fun _ => coveredAt s aPlus bMinus K h φ failed j)
    let error := C * (s.g * K + s.N / K + failed.card * (s.g * K) + 1)
    s.g * (∑ j ∈ Finset.range (s.J + 1),
      ((D.u (s.r j) j : ℝ) - (cov j).card)) ≤
        Cabs * s.N + d * ((aPlus - 1) + (b - bMinus)) * s.N + error ∧
    s.g * (∑ j ∈ Finset.range (s.J + 1), ((cov j).card : ℝ)) ≤
      d * (b - 1) * s.N + error

/-- U11.2-Selection, p.202: ordered selections are total exactly when their
candidate set is nonempty and never inspect test success. from: L11.5,
D11.2-Graph, E11.5. This is deterministic, so there is no extra choice factor. -/
def U11_2_Selection : Prop := ∀ (n m : ℕ) (D : EqualityData n m) (s : Scales)
    (j : ℕ) (v : Fin n) (qualifies : Fin n → Bool),
    (selectedBase D s j v qualifies = none ↔
      ¬ ∃ e ∈ D.bases, qualifies e = true ∧
        D.component (s.r j) j (D.leaves.node (s.r j) e) = v) ∧
    (∀ e, selectedBase D s j v qualifies = some e →
      e ∈ D.bases ∧ qualifies e = true ∧
        D.component (s.r j) j (D.leaves.node (s.r j) e) = v ∧
      ∀ f ∈ D.bases, qualifies f = true →
        D.component (s.r j) j (D.leaves.node (s.r j) f) = v → e ≤ f)

end CriticalFK.S21
