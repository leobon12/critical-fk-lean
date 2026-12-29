import CriticalFK.P38S43Readout
import CriticalFK.P38NodeMeasurable
import CriticalFK.P38BoundarySeparation
import CriticalFK.P38HeightShift
import CriticalFK.P203Generations
import CriticalFK.P25Union
import CriticalFK.S10DefsTraces

/-! A rooted Gibbs law includes the FIELD and
the entire addressed tree. It does not assert that a spherical wall system,
or its randomly chosen root, is determined by the whole-plane field.
Full-record conditional identities are separate predicates below. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

abbrev Address := List ℕ

/-- Product measurable code, using exactly S43's states, layers and addresses.
Inactive entries are retained; no quotient of enumerations is introduced. -/
abbrev Hierarchy := (Address → Window × ℝ) × (Address → Layer) × (Address → Bool)

def Hierarchy.state (T : Hierarchy) : Address → Window × ℝ := T.1
def Hierarchy.layer (T : Hierarchy) : Address → Layer := T.2.1
def Hierarchy.active (T : Hierarchy) (s : Address) : Prop := T.2.2 s = true

def diskHierarchy (U : Window) (c : ℝ) (h : Fld U) : Hierarchy :=
  (S43.nodeState U c h, S43.nodeLayer U c h,
    fun s => decide (S43.ActiveNode U c h s))

/-- One rooted sample. This is the full canonical subtree, not only its
unmarked loop marginal. Root geometry and regularity are asserted on the
original sample space by the corresponding theorems. -/
def FullGibbsSample (U : Window) (c : ℝ) (h : Fld U) (T : Hierarchy) : Prop :=
  T = diskHierarchy U c h

/-- The exact joint field/tree law of a fresh rooted disk. This definition
retains every finite collection of fillings jointly. For a random root it
is to be used as a conditional kernel, never as an unconditional marginal. -/
def fullGibbsLaw (U : Window) (c : ℝ) : Measure (Fld U × Hierarchy) :=
  (gffLaw U (fun _ => c)).map (fun h => (h, diskHierarchy U c h))

def FullGibbsHierarchy (U : Window) (c : ℝ)
    (Q : Measure (Fld U × Hierarchy)) : Prop := Q = fullGibbsLaw U c

def HasFullGibbsLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (c : ℝ) (h : Ω → Fld U) (T : Ω → Hierarchy) : Prop :=
  Measurable h ∧ Measurable T ∧
    FullGibbsHierarchy U c (P.map (fun ω => (h ω, T ω)))

/-- Geometry for deterministic arguments. The root need not be Jordan;
every nonroot active cell is Jordan. Compact containment and disjoint
sibling closures use P38's existing domain-tree structure. Labels are
physical real heights, not residues in {0,1,2,3}. -/
structure JordanHierarchy where
  tree : P38.SeparatedDomainTree ST3.Sphere
  height : Address → ℝ
  root_active : tree.active []
  jordan : ∀ s, s ≠ [] → tree.active s → JordanDisk (tree.domain s)
  steps : ∀ i s, tree.active (i :: s) →
    height (i :: s) = height s - 2 * heightGap ∨
      height (i :: s) = height s + 2 * heightGap
  finite_large : ∀ ε > 0,
    {s | s ≠ [] ∧ tree.active s ∧ ε ≤ Metric.diam (frontier (tree.domain s))}.Finite
  dense_children : ∀ s, tree.active s →
    tree.domain s ⊆ closure (⋃ i, ⋃ (_ : tree.active (i :: s)), tree.domain (i :: s))
  shrink : ∀ a : ℕ → Address, (∀ n, tree.active (a n)) →
    (∀ n, ∃ i, a (n + 1) = i :: a n) →
    Tendsto (fun n => Metric.diam (tree.domain (a n))) atTop (𝓝 0)

/-- A planar code is realized in the sphere. The coordinate pole is
allowed in a cell: its plane window alone must not remove that prime end. -/
def RealizesHierarchy (T : Hierarchy) (D : JordanHierarchy) : Prop :=
  (∀ s, D.tree.active s ↔ T.active s) ∧
  (∀ s, D.tree.active s → points (T.state s).1 = pt ⁻¹' D.tree.domain s) ∧
  ∀ s, D.tree.active s → D.height s = (T.state s).2

/-- One integer shift on the ENTIRE overlap. A new shift may not be
chosen for a different pair of cells or a different test function. -/
structure AlignedRealLift (U V O : Window) (h : Fld U) (k : Fld V) where
  left_le : O ≤ U
  right_le : O ≤ V
  shift : ℤ
  eq : restrictField O k =
    P38.fieldHeightEquiv O ((shift : ℝ) * commonPeriod) (restrictField O h)

def AlignedRealLift.alignedHeight {U V O : Window} {h : Fld U} {k : Fld V}
    (a : AlignedRealLift U V O h k) (d : ℝ) : ℝ :=
  d - (a.shift : ℝ) * commonPeriod

/-- Exterior observations include the actual distribution on all tests
away from D. This is a sigma algebra on the ORIGINAL sample space. -/
def exteriorRecord {Ω : Type} (V D : Window) (h : Ω → Fld V) : MeasurableSpace Ω :=
  ⨆ φ : Test V, if Disjoint (tsupport φ) (points D) then
    MeasurableSpace.comap (fun ω => h ω φ) inferInstance else ⊥

/-- Conditional Gaussian identity through a possibly fat removed set.
The mean is a distribution on V; equality to a harmonic function is only
asserted off the removed set. The record retains the success/bad flag. -/
structure FullRecord {Ω : Type} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (V : Window)
    (h g : Ω → Fld V) (O : Ω → Window) : Prop where
  le : 𝒢 ≤ mΩ
  hm : Measurable h
  gm : Measurable[𝒢] g
  om : Measurable[𝒢] O
  sub : ∀ᵐ ω ∂P, O ω ≤ V
  cond : ∀ E : Set Ω, MeasurableSet[𝒢] E → ∀ φ : Test V,
    (∫ ω in E, cis (h ω φ) ∂P) =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂P

/-- Distributional harmonic mean in an arbitrary planar window. -/
def HarmonicMean (D : Window) (g : Fld D) : Prop :=
  ∃ v : ℂ → ℝ, Harmonic (points D) v ∧ ∀ φ : Test D, g φ = ∫ z, v z * φ z

/-- Full conditional characters on a retained success event. No conditional
Gaussian marginal is asserted after selecting that event. -/
structure FullRecordOn {Ω : Type} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (V : Window) (G : Set Ω)
    (h g : Ω → Fld V) (O : Ω → Window) : Prop where
  le : 𝒢 ≤ mΩ
  hm : Measurable h
  gm : Measurable[𝒢] g
  om : Measurable[𝒢] O
  success : MeasurableSet[𝒢] G
  sub : ∀ᵐ ω ∂P, ω ∈ G → O ω ≤ V
  cond : ∀ E : Set Ω, MeasurableSet[𝒢] E → E ⊆ G → ∀ φ : Test V,
    (∫ ω in E, cis (h ω φ) ∂P) =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂P

/-- Deterministic test windows whose exterior tests determine the boundary
values: bounded neighbourhoods of the CLOSURE have Green variance arbitrarily
close to that of the window. Round disks and finite unions of round disks are
stable. A slit disk is not: its closure, hence its exterior record, is the one
of the full disk. `V` is bounded because `greenCov`
has no meaning on the whole plane. -/
def StableWindow (D : Window) : Prop :=
  ∀ φ : Test (⊤ : Window), ∀ ε : ℝ, 0 < ε → ∃ V : Window,
    Bornology.IsBounded (points V) ∧ closure (points D) ⊆ points V ∧
      greenCov (points V) φ φ ≤ greenCov (points D) φ φ + ε

/-- Deterministic-window Markov property with the joint exterior record.
This is an input to joint locality. The full law is retained, and only
characters on the recorded success event are prescribed. The windows are the
stable ones (K12): for others the exterior record does not see the boundary. -/
def InteriorMarkov {Ω : Type} (flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window) (h : Ω → Fld U) (k : Ω → Fld V)
    (G : Set Ω) : Prop :=
  ∀ D : Window, StableWindow D → closure (points D) ⊆ points O →
    ∃ g : Ω → Fld D,
      FullRecordOn (flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k)
        P D G (fun ω => restrictField D (h ω)) g (fun _ => D) ∧
      ∀ᵐ ω ∂P, ω ∈ G → HarmonicMean D (g ω)

/-- An admissible comparison keeps the full two records, both field
marginals, and the common-window Markov property. It does NOT condition
the law on success. `G` is retained in `flags`, even when the second set
is the whole domain on its complement. -/
structure AdmissiblePair {Ω : Type} (𝒢 𝒦 flags : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (U V O : Window) (c d : ℝ)
    (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
    (G : Set Ω) : Prop where
  probability : IsProbabilityMeasure P
  left : HasFullGibbsLaw P U c h T
  right : HasFullGibbsLaw P V d k R
  left_record : Measurable[𝒢] T
  right_record : Measurable[𝒦] R
  left_le : 𝒢 ≤ mΩ
  right_le : 𝒦 ≤ mΩ
  flags_le : flags ≤ mΩ
  success : MeasurableSet[flags] G
  aligned : ∀ᵐ ω ∂P, ω ∈ G → Nonempty (AlignedRealLift U V O (h ω) (k ω))
  independent : LQGMetric.CondIndepEv
    (MeasurableSpace.comap (fun ω => (h ω, k ω)) inferInstance) 𝒢 𝒦 P
  markov : InteriorMarkov flags P U V O h k G

/-- P25 is used without a replacement local-set notion. Keeping the
full record, rather than replacing it by germs, preserves localizing events. -/
abbrev HalfPlaneLocalSet := @P25.LSet

/-- The exact bound needed by X6.Extremal, including bumps crossing A. -/
def BoundedFullMean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (g : Ω → LQGMetric.DistOn InteractingSLE.upperHalfPlaneOpens) (K : ℝ) : Prop :=
  ∀ δ (hδ : 0 < δ) z, ∀ᵐ ω ∂P, |P25.pt δ hδ (g ω) z| ≤ K

theorem diskHierarchy_sample (U : Window) (c : ℝ) (h : Fld U) :
    FullGibbsSample U c h (diskHierarchy U c h) := rfl

theorem fullGibbsLaw_spec (U : Window) (c : ℝ) :
    FullGibbsHierarchy U c (fullGibbsLaw U c) := rfl

theorem measurable_diskHierarchy (hF : S43.U6_1a) (U : Window) (c : ℝ) :
    Measurable (diskHierarchy U c) := by
  have hs := (P38.measurable_nestingTree hF.1 U).comp
    (measurable_const.prodMk measurable_id : Measurable (fun h : Fld U => (c, h)))
  have hl : Measurable (fun h : Fld U => fun s => S43.nodeLayer U c h s) := by
    apply measurable_pi_iff.2
    intro s
    simpa only [P38.s43_nodeLayer, Function.comp_def] using (P38.measurable_nodeLayer hF.1 U s).comp
      (measurable_const.prodMk measurable_id : Measurable (fun h : Fld U => (c, h)))
  have ha : Measurable (fun h : Fld U => fun s => decide (S43.ActiveNode U c h s)) := by
    apply measurable_pi_iff.2
    intro s
    have he : MeasurableSet {h : Fld U | S43.ActiveNode U c h s} := by
      simpa only [P38.s43_activeNode, Set.preimage_setOf_eq] using
        (measurable_const.prodMk measurable_id : Measurable (fun h : Fld U => (c, h)))
          (P38.measurableSet_activeNode hF.1 U s)
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using he
  have hs' : Measurable (fun h : Fld U => S43.nodeState U c h) := by
    apply measurable_pi_iff.2
    intro s
    simpa only [P38.s43_nodeState, Function.comp_def] using
      (measurable_pi_apply s).comp hs
  exact hs'.prodMk (hl.prodMk ha)

/-- The law definition is nonvacuous: its field marginal is the original
GFF and it is a probability measure on every bounded disk. -/
theorem fullGibbsLaw_field (hF : S43.U6_1a) (U : Window) (c : ℝ) :
    (fullGibbsLaw U c).map Prod.fst = gffLaw U (fun _ => c) := by
  have hm : Measurable (fun h : Fld U => (h, diskHierarchy U c h)) :=
    measurable_id.prodMk (measurable_diskHierarchy hF U c)
  rw [fullGibbsLaw, Measure.map_map measurable_fst hm]
  exact Measure.map_id

theorem fullGibbsLaw_probability (hF : S43.U6_1a) {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) : IsProbabilityMeasure (fullGibbsLaw U c) := by
  letI := P201.gff_prob hU.2 c
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMk (measurable_diskHierarchy hF U c)).aemeasurable).2 inferInstance

end CriticalFK.P801
