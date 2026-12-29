import CriticalFK.I01StatementsActualCharts
import CriticalFK.I01StatementsPrimary
import CriticalFK.S08StatementsRoutes
import CriticalFK.S09StatementsMass

/-! Concrete interfaces for the P559 decomposition. All comparison predicates
read one joint record; no same-sample coupling of payloads is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P559
open I01

/-- Strict test evaluated directly on the joint-record space. -/
def jointStrict (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ)
    (x : BlockJoint c) : Prop :=
  let t := prefixTest n
  let T := payloadTree (x.2.1 b).2 t.1 t.2.1
  let U := x.2.2.2.2 (some b) t.1
  ∃ s > t.time, PrefixAgree T U s ∧
    (s : ℝ≥0∞) < rootDuration T ∧ (s : ℝ≥0∞) < rootDuration U

def jointPrefix (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ)
    (x : BlockJoint c) : Bool :=
  let t := prefixTest n
  decide (PrefixAgree (payloadTree (x.2.1 b).2 t.1 t.2.1)
    (x.2.2.2.2 (some b) t.1) t.time)

/-- `I01.compatibleTest` on the joint record: the query has the source of the entry. It is
query zero for a fresh entry, a query with source zero for every other entry. -/
def jointCompatible (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ) (x : BlockJoint c) : Prop :=
  let t := prefixTest n
  let mode := x.2.2.2.1 (some b) t.1
  (mode.1 = true ∧ t.2.1 = 0) ∨
    (mode.1 = false ∧ ∃ q, t.2.1 = q + 1 ∧ (diskEntryQuery q).1 = 0)

theorem measurableSet_jointCompatible (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ) :
    MeasurableSet {x | jointCompatible c b n x} := by
  have hm : Measurable (fun x : BlockJoint c =>
      (x.2.2.2.1 (some b) (prefixTest n).1).1) := by fun_prop
  exact ((hm (measurableSet_singleton true)).inter (MeasurableSet.const _)).union
    ((hm (measurableSet_singleton false)).inter (MeasurableSet.const _))

/-- Probability normalization with an explicit cemetery choice at mass zero. -/
def normalized {X : Type} [MeasurableSpace X] (x₀ : X) (μ : Measure X) : Measure X :=
  if μ univ = 0 then Measure.dirac x₀ else (μ univ)⁻¹ • μ

/-- A subsequence coupling of a test. Different subsequences may have different
auxiliary spaces. Normalization handles varying finite chart masses. -/
def TestCouplings {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (x₀ : X) (μ : ℕ → Measure X) (ν : Measure X) (S : X → Prop) (B : X → Bool) : Prop :=
  MeasurableSet {x | S x} ∧ Measurable B ∧
  (ν ≠ 0 → ∀ ι : ℕ → ℕ, StrictMono ι → ∃ κ : ℕ → ℕ, StrictMono κ ∧
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ)
      (Y : ℕ → Ξ → X) (Z : Ξ → X),
      IsProbabilityMeasure Q ∧ (∀ j, Measurable (Y j)) ∧ Measurable Z ∧
      (∀ j, Q.map (Y j) = normalized x₀ (μ (ι (κ j)))) ∧
      Q.map Z = normalized x₀ ν ∧
      ∀ᵐ ω ∂Q, Tendsto (fun j => Y j ω) atTop (𝓝 (Z ω)) ∧
        (S (Z ω) → ∀ᶠ j in atTop, B (Y j ω) = true))

def emptyJoint (c : FiniteChartCode) : BlockJoint c :=
  (S12.emptyPrimary,
    (fun _ => ((fun _ => 0, fun _ => stepWordPath 0 []),
      (fun _ => (stepWordPath 0 [], 0, fun _ => 0, 0), fun _ => S12.emptyPrimary))),
    ((fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 []),
      fun _ _ => freshMode, fun _ _ => S12.emptyPrimary))

/-- The observation available to a local projector. -/
def localInput (c : FiniteChartCode) (b : Fin c.blocks) (x : BlockJoint c) :
    BlockPayload × (ℕ → EntryMode) := ((x.2.1 b).2, x.2.2.2.1 (some b))

def continuation (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ)
    (x : BlockJoint c) : S12.PrimaryInput := x.2.2.2.2 (some b) i

/-- A measure with precisely the common null events of all mark bounds. -/
def jointEnvelope {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) : Measure (BlockJoint c) :=
  Measure.sum (limitChartJoint p L c)

/-- Two copies with identical local observations. No independence is presumed;
the statements below apply, in particular, to the relatively independent copy. -/
def LocalJoining {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (obs : X → Y) (ρ : Measure (X × X)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.fst = μ ∧ ρ.snd = μ ∧
    ∀ᵐ v ∂ρ, obs v.1 = obs v.2

abbrev NodeShape := ℕ × Bool × Bool × ℝ × ℝ≥0∞ × S12.SidePath ×
  (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)

/-- All node coordinates except area; absence and terminal lifetime are retained. -/
def nodeShape : Unit ⊕ S12.PrimaryNode → Unit ⊕ NodeShape
  | .inl u => .inl u
  | .inr v => .inr (v.1, v.2.1, v.2.2.1, v.2.2.2.1,
      v.2.2.2.2.1, v.2.2.2.2.2.2)

def nodeArea : Unit ⊕ S12.PrimaryNode → ℝ≥0∞
  | .inl _ => 0
  | .inr v => v.2.2.2.2.2.1

theorem node_eq_of_shape_area {v w : Unit ⊕ S12.PrimaryNode}
    (hs : nodeShape v = nodeShape w) (ha : nodeArea v = nodeArea w) : v = w := by
  cases v with
  | inl v => cases w <;> simp_all [nodeShape]
  | inr v =>
    cases w with
    | inl w => simp [nodeShape] at hs
    | inr w =>
      rcases v with ⟨a,b,c,d,e,f,g⟩
      rcases w with ⟨a',b',c',d',e',f',g'⟩
      simp only [nodeShape, Sum.inr.injEq, Prod.mk.injEq] at hs
      simp only [nodeArea] at ha
      rcases hs with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      subst f'
      rfl

theorem measurable_localInput (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable (localInput c b) := by unfold localInput; fun_prop

theorem measurable_continuation (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) :
    Measurable (continuation c b i) := by unfold continuation; fun_prop

theorem measurable_limitJointAt {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω)
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) :
    Measurable (limitJointAt p L c) :=
  (hp.1.1.2.2.1.2.1.comp measurable_fst).prodMk
    ((Measurable.of_eval fun b => hp.2.2.2.1 c b).prodMk (hp.2.2.2.2.1 c))

/-- Two rational endpoints inside every nonempty real interval; the fixed
source zero is the prescribed active slot of a nonfresh entry. -/
theorem rational_query_window {u v : ℝ} (huv : u < v) :
    ∃ l r : ℚ, u < (l : ℝ) ∧ l < r ∧ (r : ℝ) < v := by
  obtain ⟨l, hul, hlv⟩ := exists_rat_btwn huv
  obtain ⟨r, hlr, hrv⟩ := exists_rat_btwn hlv
  exact ⟨l,r,hul,by exact_mod_cast hlr,hrv⟩

end CriticalFK.P559
