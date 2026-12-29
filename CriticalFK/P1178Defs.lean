import CriticalFK.P660Plan
import CriticalFK.P910Regular
import CriticalFK.P1153Node
import CriticalFK.P1153Child

/-! P1178: interfaces for identifying a fixed child by chronological requests.
The finite child's perimeter already converges in `Seen`; consequently one can
identify its jump by its isolated limiting size without proving stability of
the entire perimeter sort. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1178
open S48 I01

/-- The path and rank properties needed on the two fan samples. -/
def RegularPair {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) : Prop :=
  ∀ side, P661.GoodSide Φ (q.2 side) ∧
    (∀ a, P660.GoodStep T (Φ.node (q.2 side) a)) ∧
    ∀ a, Φ.path (q.2 side) a ∈ P660.RankSet

theorem regularPair_ae {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}
    {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ q ∂pairFanLaw Φ, RegularPair Φ q := by
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hg : ∀ᵐ z ∂Φ.law, P661.GoodSide Φ z ∧
      (∀ a, P660.GoodStep T (Φ.node z a)) ∧ ∀ a, Φ.path z a ∈ P660.RankSet := by
    filter_upwards [P661.side_good P661.fanNodes h, P910.ranks_ae h] with z h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  refine ae_all_iff.2 fun side => ?_
  exact Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) side).ae hg)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A fixed finite child comes from an event, rather than the terminal caller. -/
def TraceChild (p : PrimaryData Ω) (ω : Ω) (a b : S12.Address) : Prop :=
  ∀ᶠ j in atTop, ∃ (s : ℕ), ∃ e c,
    (requestTrace (p.finite j ω) a)[s]? = some e ∧
    finiteCaller (p.finite j ω) a = some c ∧
    finiteCaller (p.finite j ω) b = some (detachedCaller (p.finite j ω).2.1 c e)

/-- The limiting perimeter of the child singles out one positive jump time.
Only the path and lifetime coordinates of the parent node are used. -/
structure NodeJump (p : PrimaryData Ω) (ω : Ω) (a b : S12.Address)
    (v : S12.PrimaryNode) (τ : ℝ≥0) (m : ℝ) : Prop where
  node : (p.limit ω).tree a = .inr v
  finite : P1153.life v ≠ ⊤
  positive_time : 0 < τ
  before_end : (τ : ℝ) < (P1153.life v).toReal
  positive_size : 0 < m
  size : |P1153.G (P1153.path v) τ| = m
  unique : ∀ σ ≤ ((P1153.life v).toReal + 2).toNNReal,
    |P1153.G (P1153.path v) σ| = m → σ = τ
  perimeter : Tendsto (fun j => (P660.perAt (p.finite j ω) b : ℝ) / p.scale j)
    atTop (𝓝 m)

/-- The numerical request conclusion, before comparison with the parent's
stored extended-real lifetime. The second scale is the central blue perimeter. -/
def RequestAt (p : PrimaryData Ω) (ω : Ω) (a b : S12.Address) (Λ : ℝ) : Prop :=
  ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℝ),
    0 < ε ∧ 0 < ε' ∧ 0 < η ∧ 0 ≤ t ∧ t < Λ ∧ ∀ᶠ j in atTop,
    (∀ e ∈ requestTrace (p.finite j ω) a,
      η * p.scale j ≤ |(stepSize e.step : ℝ) - ε * p.scale j|) ∧
    ∃ s e c,
      requestJump (p.finite j ω) a (p.scale j) ε face rank = some (s, e) ∧
      requestJump (p.finite j ω) a (palmBlue (p.finite j ω)) ε' face rank' = some (s, e) ∧
      0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime (p.scale j) ∧
      finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) b = some (detachedCaller (p.finite j ω).2.1 c e)

/-- A request in scale units, with a positive size margin. -/
def ScaleRequestAt (p : PrimaryData Ω) (ω : Ω) (a b : S12.Address) (Λ : ℝ) : Prop :=
  ∃ (face : Bool) (ε : ℚ) (rank : ℕ) (t η : ℝ),
    0 < ε ∧ 0 < η ∧ 0 ≤ t ∧ t < Λ ∧ ∀ᶠ j in atTop,
    (∀ e ∈ requestTrace (p.finite j ω) a,
      η * p.scale j ≤ |(stepSize e.step : ℝ) - ε * p.scale j|) ∧
    ∃ s e c,
      requestJump (p.finite j ω) a (p.scale j) ε face rank = some (s, e) ∧
      0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime (p.scale j) ∧
      finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) b = some (detachedCaller (p.finite j ω).2.1 c e)

end CriticalFK.P1178
#print axioms CriticalFK.P1178.regularPair_ae
