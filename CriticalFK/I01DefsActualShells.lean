import CriticalFK.I01DefsActualSupport
import CriticalFK.I01DefsOrdinaryWitness
import CriticalFK.I01DefsOrdinaryBorel
import CriticalFK.I01StatementsS15General3
import CriticalFK.S18StatementsModification

/-! Data of Lemma 9.6 for the actual ordinary maps (task I02), pp.161--168. Two records without theorem fields:
the shell system (finite recipes, private success test, one transport kernel for each recipe) and the aligned
grid of P8.1. Everything here is chosen BEFORE the tolerance eta. The graph space is `OrdinaryProposalSample`:
fields, maps and one private pool of proposals for each shell. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- The private pool of one shell: compartment number and rational height. -/
abbrev ShellPool (Ω : Type) := ℕ × ℚ → OrdinaryFieldSample Ω

abbrev ShellTest (Ω : Type) := (PlaneField × S10.AuxiliaryField) × ShellPool Ω

/-- m, K₁, e_*, a', δ_*, K₀, Λ, the recipes f_0..f_count, the tests, the kernels ω ↦ law of the output, and a
reference measure. The ordinary law has a density in area and loop lengths whose ratio under a shift is unbounded;
the uniform Λ of p.168 therefore refers to an equivalent quasi-invariant measure (in the paper: the slab). -/
structure ShellSystem (Ω : Type) [MeasurableSpace Ω] where
  offset : ℕ
  chamber : ℝ
  error : ℝ
  length : ℝ
  saving : ℝ
  diameter : ℝ
  likelihood : ℝ≥0
  count : ℕ
  recipe : Fin (count+1) → S18.Recipe
  reference : Measure (OrdinaryProposalSample Ω)
  test : S15.GridCode → Set (ShellTest Ω)
  transport : S15.GridCode → Fin (count+1) → Kernel (OrdinaryProposalSample Ω) (OrdinaryProposalSample Ω)

/-- Finite candidate shells for each N, the alignment event (a function of the fields), β, a and M of P8.1. -/
structure AlignedGrid where
  codes : ℕ → Finset S15.GridCode
  aligned : S15.GridCode → Set (PlaneField × S10.AuxiliaryField)
  density : ℝ
  rate : ℝ
  multiplicity : ℕ

abbrev actualShell (c : S15.GridCode) : S15.Shell := S15.gridShell shellGeometry c

/-- What the shell c can see: the fields and its own proposals. -/
def shellView {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (c : S15.GridCode)
    (ω : OrdinaryProposalSample Ω) : ShellTest Ω :=
  (ordinaryFields x ω.1, fun k => ω.2 (c, k.1, k.2))

/-- The success event before alignment. -/
def ShellSystem.success {Ω : Type} [MeasurableSpace Ω] (y : ShellSystem Ω) (x : OrdinaryData Ω)
    (c : S15.GridCode) : Set (OrdinaryProposalSample Ω) := shellView x c ⁻¹' y.test c

/-- Conditional success probability of the shell c given the two fields; the pool is private. -/
def ShellSystem.chance {Ω : Type} [MeasurableSpace Ω] (y : ShellSystem Ω) (x : OrdinaryData Ω)
    (c : S15.GridCode) (F : PlaneField × S10.AuxiliaryField) : ℝ≥0∞ :=
  Measure.infinitePi (fun k : ℕ × ℚ => ordinaryGivenFields x (shift F.1 k.2, F.2))
    {pool | (F, pool) ∈ y.test c}

/-- The annulus between the omitted hole and the enlarged disk, in shell coordinates. -/
def shellWindow : Window :=
  ⟨{z : ℂ | shellGeometry.inner - shellGeometry.clearance < ‖z‖ ∧ ‖z‖ < shellGeometry.enlargement},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- Compacts that avoid the finite marks 0 and 1 (the third mark is at infinity). -/
def MarkFree (K : Set ℂ) : Prop := IsCompact K ∧ (0:ℂ) ∉ K ∧ (1:ℂ) ∉ K

/-- Off the marks success is the SAME local test after zooming, at each label, and at a fraction α of the labels in every long
interval it has probability at least 1 - q in the fixed prototype band around 10. -/
def ShellSystem.Likely {Ω : Type} [MeasurableSpace Ω] (y : ShellSystem Ω) (x : OrdinaryData Ω)
    (α q : ℝ) : Prop :=
  (∀ c, MeasurableSet (y.test c)) ∧
  ∃ Ψ : ℤ → S15.LocalPair shellWindow → ℝ≥0∞, (∀ i, Measurable (Ψ i)) ∧
    (∀ c, MarkFree (Metric.closedBall (actualShell c).center
        (shellGeometry.enlargement * (actualShell c).radius)) → ∀ᵐ ω ∂ordinaryFieldLaw x, y.chance x c (ordinaryFields x ω) =
      Ψ (actualShell c).label (S15.zoomPair shellWindow (actualShell c).center (actualShell c).radius
        ((actualShell c).label * Real.log 2) (x.field ω.1) ω.2.1)) ∧
    ∀ᶠ N : ℕ in atTop, ∃ G : Finset ℤ, S15.GoodLabels α N G ∧ ∀ i ∈ G,
      ∫⁻ ω, (1 - Ψ i (S15.zoomPair shellWindow prototypeShell.center prototypeShell.radius 0
        (x.field ω.1) ω.2.1)) ∂ordinaryFieldLaw x ≤ ENNReal.ofReal q

/-- The saving of ONE output ω' for all its minimizing paths (conclusion of L9.6), C is the upper factor. -/
def ShellGain {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric)
    (y : ShellSystem Ω) (C : ℝ) (c : S15.GridCode) (V : Set prototypeChart.1) (p₀ p₁ : prototypeChart.1)
    (ω : OrdinaryProposalSample Ω) : Prop :=
  let disk : Set prototypeChart.1 := {z | z.1 ∈ S15.enlargedDisk shellGeometry (actualShell c)}
  let u := S18.weight ξ.val ((actualShell c).label + y.offset)
  ∀ (U : Set prototypeChart.1) (L : ℝ) (γ : C(ℝ, prototypeChart.1)), IsOpen U → disk ⊆ U →
    S18.ArcGeodesic (x.metric ξ D ω.1.1) V p₀ p₁ L γ →
    (∃ K : Set prototypeChart.1, IsCompact K ∧ K ⊆ U ∧ range γ ⊆ K) →
    ∃ s t : ℝ, S18.GainInterval ((ordinaryProposalExtension x).passage ξ.val 0) ω U disk γ L C y.saving u
      ((y.chamber + 12 * y.error) * u) y.length s t

/-- A measurable choice of the recipe which works for the given anchors, on every successful shell whose hole is
visited by a minimizing path. -/
def ShellEffect {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric)
    (y : ShellSystem Ω) (C : ℝ) (c : S15.GridCode) (V : Set prototypeChart.1) (p₀ p₁ : prototypeChart.1)
    (pick : OrdinaryProposalSample Ω → Fin (y.count+1)) : Prop :=
  Measurable pick ∧ ∀ᵐ ω ∂ordinaryProposalLaw x, ω ∈ y.success x c →
    (∃ (L : ℝ) (γ : C(ℝ, prototypeChart.1)), S18.ArcGeodesic (x.metric ξ D ω.1.1) V p₀ p₁ L γ ∧
      ∃ t ∈ Icc 0 L, (γ t).1 ∈ S15.shellHole shellGeometry (actualShell c)) →
    ∀ᵐ ω' ∂y.transport c (pick ω) ω, ShellGain x ξ D y C c V p₀ p₁ ω'

/-- Transport of ONE recipe: a probability kernel, dominated by Λ times the reference measure; it adds the recipe to the
real field, keeps J, and keeps both fields and all profiles in the hole and outside the enlarged disk. -/
def ShellTransport {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ)
    (y : ShellSystem Ω) (c : S15.GridCode) (a : Fin (y.count+1)) : Prop :=
  IsMarkovKernel (y.transport c a) ∧
  (y.reference.restrict (y.success x c)).bind (y.transport c a) ≤ (y.likelihood : ℝ≥0∞) • y.reference ∧
  ∀ᵐ ω ∂(ordinaryProposalLaw x).restrict (y.success x c), ∀ᵐ ω' ∂y.transport c a ω,
    ordinaryFields x ω'.1 =
      S16.changedFields ((y.recipe a).placed (actualShell c)) (ordinaryFields x ω.1) ∧
    supportedPair x ξ (actualShell c) ω'.1 = supportedPair x ξ (actualShell c) ω.1

/-- The density of the ordinary law against the reference falls at most by a factor 2 under every recipe, off a set of small
probability, at all small scales (P567, P569). Equivalence and domination do not give this, and the visit argument needs it
after the modification has been chosen; so it belongs to the choice. -/
def ShellSystem.ReferenceStable {Ω : Type} [MeasurableSpace Ω] (y : ShellSystem Ω) (x : OrdinaryData Ω) : Prop :=
  let μ := ordinaryProposalLaw x
  let φ := μ.rnDeriv y.reference
  ∀ K : Set ℂ, MarkFree K → ∀ a : ℝ, 0 < a →
    ∃ G : ℕ → Set (OrdinaryProposalSample Ω),
      (∀ N, MeasurableSet (G N)) ∧
      Tendsto (fun N => μ (G N)ᶜ) atTop (𝓝 0) ∧
      ∀ (N : ℕ) c, (actualShell c).center ∈ K →
        0 < (actualShell c).radius →
        (actualShell c).radius ≤ Real.exp (-a * N) →
        ∀ b, ∀ᵐ ω ∂μ.restrict (G N ∩ y.success x c),
          ∀ᵐ ω' ∂y.transport c b ω, φ ω ≤ 2 * φ ω'

/-- All clauses of L9.6 except the counting of shells. C is the upper factor. -/
def ShellSystem.Valid {Ω : Type} [MeasurableSpace Ω] (y : ShellSystem Ω) (x : OrdinaryData Ω)
    (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (C : ℝ) : Prop :=
  (0 < y.chamber ∧ 0 < y.error ∧ 0 < y.length ∧ 0 < y.saving ∧ 0 < y.diameter ∧ 0 < y.likelihood) ∧
  (SigmaFinite y.reference ∧ ordinaryProposalLaw x ≪ y.reference ∧ y.reference ≪ ordinaryProposalLaw x) ∧
  (∀ a, (y.recipe a).Supported (Metric.closedBall 0 (shellGeometry.inner - shellGeometry.clearance))
    (Metric.ball 0 2)) ∧
  (∀ c, MeasurableSet (y.success x c) ∧ ∀ a, ShellTransport x ξ.val y c a) ∧
  (∀ c, ∀ᵐ ω ∂(ordinaryProposalLaw x).restrict (y.success x c), ∀ p q : prototypeChart.1,
    dist p.1 (actualShell c).center = 2 * (actualShell c).radius →
    dist q.1 (actualShell c).center = 2 * (actualShell c).radius →
    P02.internalDistance (x.metric ξ D ω.1.1)
      {z | shellGeometry.inner * (actualShell c).radius < dist z.1 (actualShell c).center ∧
        dist z.1 (actualShell c).center < shellGeometry.enlargement * (actualShell c).radius} p q ≤
      ENNReal.ofReal (y.diameter * S18.weight ξ.val (actualShell c).label)) ∧
  (∀ (c : S15.GridCode) (V : Set prototypeChart.1) (p₀ p₁ : prototypeChart.1), IsOpen V →
    (∀ z : prototypeChart.1, z.1 ∈ S15.enlargedDisk shellGeometry (actualShell c) → z ∈ V) →
    p₀.1 ∉ S15.enlargedDisk shellGeometry (actualShell c) →
    p₁.1 ∉ S15.enlargedDisk shellGeometry (actualShell c) →
    ∃ pick, ShellEffect x ξ D y C c V p₀ p₁ pick) ∧
  y.ReferenceStable x

/-- Successful and aligned. -/
def goodShell {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (y : ShellSystem Ω) (g : AlignedGrid)
    (c : S15.GridCode) : Set (OrdinaryProposalSample Ω) :=
  y.success x c ∩ {ω | ordinaryFields x ω.1 ∈ g.aligned c}

/-- Conclusion of P8.1 in the ordinary experiment. Labels in [N,2N], radii at most e^{-aN}; at most M aligned
enlarged disks of one label contain a point; alignment does not see a change of the field inside the attachment
circle; every point of a mark-free compact lies in at least βN good holes. -/
def AlignedGrid.Covers {Ω : Type} [MeasurableSpace Ω] (g : AlignedGrid) (x : OrdinaryData Ω)
    (y : ShellSystem Ω) : Prop :=
  0 < g.density ∧ 0 < g.rate ∧
  (∀ N, ∀ c ∈ g.codes N, (N:ℤ) ≤ (actualShell c).label ∧ (actualShell c).label ≤ 2 * N ∧
    0 < (actualShell c).radius ∧ (actualShell c).radius ≤ Real.exp (-g.rate * N)) ∧
  (∀ c, MeasurableSet (g.aligned c)) ∧
  (∀ᵐ ω ∂ordinaryFieldLaw x, ∀ N, S15.OverlapAtMost shellGeometry g.multiplicity
    (((g.codes N).filter (fun c => ordinaryFields x ω ∈ g.aligned c)).image actualShell)) ∧
  (∀ c (r : S18.Recipe), r.Supported (Metric.closedBall 0 (shellGeometry.inner - shellGeometry.clearance))
    (Metric.ball 0 2) → ∀ᵐ ω ∂ordinaryFieldLaw x, ordinaryFields x ω ∈ g.aligned c →
      S16.changedFields (r.placed (actualShell c)) (ordinaryFields x ω) ∈ g.aligned c) ∧
  ∀ K : Set ℂ, MarkFree K → Tendsto (fun N : ℕ => ordinaryProposalLaw x
    {ω | ¬ ∀ z ∈ K, g.density * N ≤ (((g.codes N).filter (fun c => ω ∈ goodShell x y g c ∧
      z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)}) atTop (𝓝 0)

/-- L9.6 and P8.1 together, for one system and one grid. No tolerance eta occurs. -/
def ModificationSpec {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric)
    (z : ShellSystem Ω × AlignedGrid) : Prop :=
  z.1.Valid x ξ D ((x.comparison ξ D).C 0).toReal ∧ z.2.Covers x z.1

def emptyModification (Ω : Type) [MeasurableSpace Ω] : ShellSystem Ω × AlignedGrid :=
  (⟨0, 0, 0, 0, 0, 0, 0, 0, fun _ => S18.zeroRecipe, 0, fun _ => ∅, fun _ _ => 0⟩,
    ⟨fun _ => ∅, fun _ => ∅, 0, 0, 0⟩)

/-- One choice for all later statements; it is made before eta, the witness and the mesh. -/
def modification {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) :
    ShellSystem Ω × AlignedGrid :=
  if h : ∃ z, ModificationSpec x ξ D z then h.choose else emptyModification Ω

theorem modification_spec {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)}
    {D : ST2.DGMetric} (h : ∃ z, ModificationSpec x ξ D z) : ModificationSpec x ξ D (modification x ξ D) := by
  rw [modification, dif_pos h]; exact h.choose_spec

theorem goodShell_success {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (y : ShellSystem Ω)
    (g : AlignedGrid) (c : S15.GridCode) : goodShell x y g c ⊆ y.success x c := inter_subset_left

end CriticalFK.I01
