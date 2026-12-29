import CriticalFK.S15DefsGerms
import CriticalFK.S12DefsCoordinates
import CriticalFK.S10DefsWalls
import CriticalFK.S11DefsBirths

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The fields of the owner's designated-birth comparison are DATA, not law
assertions. L is retained interior path/volume/perimeter/placement data; V is
its full all-target payload. Entry occurrences and signed labels are retained. -/
structure FreshKernelComparison (Ω : Type*) (D E : Type) (L V : Type*) [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSpace V] where
  pairLaw : ℂ → ℕ → Measure (Ω × Ω)
  birth : Ω → ℕ → Option (S11.BirthData D E)
  labels : Ω → ℕ → ℤ × ℤ
  seam : Ω → Set ℂ
  interior : Ω → ℕ → L
  fullKernel : Ω → ℕ → Measure V
  integratedKernel : Kernel L V
  reroot : ℕ → V → V
  payloadProjection : V → L
  exactSizeLaw : ℕ → Measure V
  coordinateCount : ℕ → ℕ
  childCoordinate : (a : ℕ) → Fin (coordinateCount a)
  retained : (a : ℕ) → (Fin (coordinateCount a) → ℤ) → (ℕ → ℤ)

def FreshKernelComparison.disk {D E : Type} {L V : Type*} [MeasurableSpace L] [MeasurableSpace V]
    (b : FreshKernelComparison Ω D E L V) (ω : Ω) (i : ℕ) : Set ℂ :=
  match b.birth ω i with
  | none => ∅
  | some birth => match birth.child with
    | none => ∅
    | some child => child.chart '' Metric.ball 0 1

/-- G2 in its full conditioned form: common arbitrarily small disks and the
SAME integrated kernel, exact joint reroot identity, and no remaining child-size
residue in the retained fibre. Empty/fake birth records do not satisfy this goal. -/
def FreshBirthIdentity {D E : Type} {L V : Type*} [MeasurableSpace L] [MeasurableSpace V]
    (b : FreshKernelComparison Ω D E L V) : Prop :=
  (∀ x n, ∀ᵐ p ∂b.pairLaw x n, ∀ ε > 0, ∃ i j,
    (∃ birth, b.birth p.1 i = some birth ∧ birth.kind = S11.BirthKind.positive) ∧
    x ∈ b.disk p.1 i ∧ b.disk p.1 i ⊆ Metric.ball x ε ∧
    b.disk p.1 i ⊆ points (germWindow x n) ∧
    b.disk p.1 i = b.disk p.2 j ∧ b.labels p.1 i = b.labels p.2 j ∧
    Disjoint (closure (b.disk p.1 i)) (b.seam p.1 ∪ b.seam p.2) ∧
    b.interior p.1 i = b.interior p.2 j ∧
    b.fullKernel p.1 i = b.integratedKernel (b.interior p.1 i) ∧
    b.fullKernel p.2 j = b.integratedKernel (b.interior p.2 j)) ∧
  (∀ ℓ r, (b.exactSizeLaw ℓ).map (fun v => (b.payloadProjection (b.reroot r v), b.reroot r v)) =
    (b.exactSizeLaw ℓ).map (fun v => (b.payloadProjection v, v))) ∧
  (∀ a (y : Fin (b.coordinateCount a) → ℤ) (ℓ : ℤ),
    ∃ y', b.retained a y' = b.retained a y ∧ y' (b.childCoordinate a) = ℓ)

/-- Versioned conditional first and second moments. Joint measurability is
explicit, and the diagonal is excluded only in the spatial product assertion. -/
def SpatialConditionalMean (P : Measure Ω) (F : MeasurableSpace Ω)
    (V : Set ℂ) (Y m : Ω → ℂ → ℝ) : Prop :=
  letI : MeasurableSpace Ω := mΩ
  Measurable (Function.uncurry m) ∧ (∃ M : ℝ, ∀ ω x, |m ω x| ≤ M) ∧
  (∀ᵐ x ∂volume.restrict V, (fun ω => m ω x) =ᵐ[P] P[fun ω => Y ω x | F]) ∧
  (∀ᵐ p ∂(volume.restrict V).prod (volume.restrict V), p.1 ≠ p.2 →
    P[fun ω => Y ω p.1 * Y ω p.2 | F] =ᵐ[P]
      (fun ω => m ω p.1 * m ω p.2))

def GermMeasurableMean (d : GermData Ω) (V : Set ℂ) (m : Ω → ℂ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict V,
    @Measurable Ω ℝ (d.fieldGerm x) inferInstance (fun ω => m ω x)

example (P : Measure Ω) (V : Set ℂ) (d : GermData Ω) :
    GermMeasurableMean d V (fun _ _ => 0) :=
  Filter.Eventually.of_forall (fun _ => measurable_const)
end CriticalFK.S15
