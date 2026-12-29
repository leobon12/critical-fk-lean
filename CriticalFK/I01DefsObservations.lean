import CriticalFK.I01DefsPrototype

/-! One explicit countable observation alphabet on the actual embedded maps.
Every test retains visit order, whole-edge cost and marked subpath constraints. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.I01

abbrev RationalBall := ℚ × ℚ × ℚ
abbrev RegionCode := List RationalBall
abbrev TestCode := List RegionCode × RegionCode × List (ℕ × ℕ × RegionCode)

def rationalCenter (v : RationalBall) : ST1.Sphere :=
  IGBlueprint.pt ((v.1 : ℂ) + Complex.I * (v.2.1 : ℂ))

def region (c : RegionCode) (slack : ℝ) : Set ST1.Sphere :=
  ⋃ v ∈ c, Metric.ball (rationalCenter v) ((v.2.2 : ℝ) + slack)

/-- The winding passages of a code. The entries (n,0,A) and (n,1,B) of the last list, where n is not the number of a
port, ask for a closed path which separates A from B. Entries of any other kind with such an n ask for nothing. -/
def loopRegions (c : TestCode) (slack : ℝ) : List (Set ST1.Sphere × Set ST1.Sphere) :=
  (c.2.2 ×ˢ c.2.2).filterMap fun t =>
    if c.1.length ≤ t.1.1 ∧ t.1.1 = t.2.1 ∧ t.1.2.1 = 0 ∧ t.2.2.1 = 1 then
      some (region t.1.2.2 slack, region t.2.2.2 slack) else none

theorem mem_loopRegions {c : TestCode} {s : ℝ} {q : Set ST1.Sphere × Set ST1.Sphere} :
    q ∈ loopRegions c s ↔ ∃ n, c.1.length ≤ n ∧ ∃ A B, (n,0,A) ∈ c.2.2 ∧ (n,1,B) ∈ c.2.2 ∧
      q = (region A s, region B s) := by
  constructor
  · intro h
    obtain ⟨⟨⟨n,i,A⟩,⟨m,j,B⟩⟩, h1, h2⟩ := List.mem_filterMap.1 h
    split_ifs at h2 with h3
    dsimp only at h3
    obtain ⟨h3, rfl, rfl, rfl⟩ := h3
    exact ⟨n, h3, A, B, (List.pair_mem_product.1 h1).1, (List.pair_mem_product.1 h1).2, (Option.some.inj h2).symm⟩
  · rintro ⟨n, h, A, B, h1, h2, rfl⟩
    exact List.mem_filterMap.2 ⟨((n,0,A),(n,1,B)), List.pair_mem_product.2 ⟨h1, h2⟩, ite_eq_left ⟨h, rfl, rfl, rfl⟩⟩

/-- Nonpositive radii contribute empty balls; the code remains total. -/
def bufferedTest (c : TestCode) (k : ℕ) : S12.BufferedTest ST1.Sphere where
  ports := c.1.length
  port i := region c.1[i] (1 / ((k : ℝ) + 1))
  confinement := region c.2.1 (1 / ((k : ℝ) + 1))
  subpaths := c.2.2.filterMap fun t =>
    if h : t.1 < c.1.length ∧ t.2.1 < c.1.length then
      some (⟨t.1, h.1⟩, ⟨t.2.1, h.2⟩,
        region t.2.2 (1 / ((k : ℝ) + 1))) else none
  loops := loopRegions c (1 / ((k : ℝ) + 1))

/-- Encodable's fixed enumeration, including the empty test, is used once.
The omitted north pole is covered by finite unions on every ordinary compact. -/
def testCode (n : ℕ) : TestCode :=
  (Encodable.decode (α := TestCode) n).getD ([], [], [])

def tests (n k : ℕ) := bufferedTest (testCode n) k

def observationArray {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (T : ℕ → ℝ) (ω : Ω) :=
  observations x.index x.finite ω tests (T ∘ x.index)

def observationLimit {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (T : ℕ → ℝ) (ω : Ω) (q k : ℕ) : ℝ≥0∞ :=
  liminf (fun j => (observationArray x T ω).value j q k) atTop

/-- Compactified numerical coordinates only. No positivity, metric comparison,
endpoint continuity, or agreement of unregularized path costs is included. -/
def HasObservationLimits {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) : Prop :=
  (∀ j q k, Measurable (fun ω => (observationArray x T ω).value j q k)) ∧
  ∀ᵐ ω ∂x.law, ∀ q k,
    Tendsto (fun j => (observationArray x T ω).value j q k)
      atTop (𝓝 (observationLimit x T ω q k))

end CriticalFK.I01
