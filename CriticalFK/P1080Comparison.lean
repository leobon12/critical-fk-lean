import CriticalFK.P1080Geometry
import CriticalFK.P1080Outline
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! A sufficient local comparison certificate. The cover below dominates
THE specified triple law. It is not an existential replacement coupling. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1080
open S10 P801

abbrev PairSample := AuxiliaryField × (WallSystem × WallSystem)

/-- Whole physical sides and child boundaries in one common spherical
chart. No conclusion of STAR is included in this geometric certificate. -/
structure RootMatch (p : Bool) (h : PlaneField) (S : WallSystem)
    (W V : S10.Wall) (s t : Side) (T R : Hierarchy) (O : Window)
    (shift : ℝ) where
  chart : ST3.Sphere ≃ₜ ST3.Sphere
  outer : Address
  inner : Address
  valid : ValidSystem p S
  inner_valid : W.Valid
  outer_occurs : Occurs S V
  outer_active : T.active outer
  inner_active : R.active inner
  outer_inside : nodeWindow T outer ≤ O
  inner_inside : nodeWindow R inner ≤ O
  outer_domain : points (nodeWindow T outer) = pt ⁻¹' (chart '' V.side t)
  inner_domain : points (nodeWindow R inner) = pt ⁻¹' (chart '' W.side s)
  height_difference : nodeHeight T outer - (nodeHeight R inner - shift) =
    realSideMean h V t - realSideMean h W s
  children : ∀ i, T.active (i :: outer) → ∃ X u,
    Occurs S X ∧
    points (nodeWindow T (i :: outer)) = pt ⁻¹' (chart '' X.side u) ∧
    closure (X.side u) ⊆ V.side t

theorem RootMatch.star {p : Bool} {h : PlaneField} {S : WallSystem}
    {W V : S10.Wall} {s t : Side} {T R : Hierarchy} {O : Window} {shift : ℝ}
    (m : RootMatch p h S W V s t T R O shift)
    (hs : TreeStar T R O shift) (hsub : W.side s ⊆ V.side t)
    (hg : 2 * heightGap ≤ |realSideMean h W s - realSideMean h V t|) :
    ∃ X u, DirectChild S V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t := by
  have hi : nodeWindow R m.inner ≤ nodeWindow T m.outer := by
    change points (nodeWindow R m.inner) ⊆ points (nodeWindow T m.outer)
    rw [m.inner_domain, m.outer_domain]
    exact preimage_mono (image_mono hsub)
  have hgap : 2 * heightGap ≤
      |nodeHeight T m.outer - (nodeHeight R m.inner - shift)| := by
    rw [m.height_difference, abs_sub_comm]
    exact hg
  obtain ⟨i, hai, hci⟩ := hs m.outer m.inner m.outer_active m.inner_active
    m.outer_inside m.inner_inside hi hgap
  obtain ⟨X, u, hX, hdom, hcl⟩ := m.children i hai
  have hWX : W.side s ⊆ X.side u := by
    apply image_side_subset_of_plane m.chart
      (P209.side_open m.inner_valid s) (m.valid.1 X hX).1 u
    rw [← m.inner_domain, ← hdom]
    exact hci
  exact directChild_of_closure m.valid m.outer_occurs hX t u hcl hWX

def SlotStar (i j : ℕ) (s t : Side) (x : PairSample) : Prop :=
  let W := selectedWall x.2.1 i
  let V := selectedWall x.2.2 j
  (x.2.1 i).isSome → (x.2.2 j).isSome → W.side s ⊆ V.side t →
    2 * heightGap ≤ |realSideMean x.1.rep W s - realSideMean x.1.rep V t| →
    ∃ X u, DirectChild x.2.2 V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t

/-- Each experiment keeps its two unconditional disk laws and the full
success record. Only its success readout participates in the cover. -/
structure ComparisonExperiment (p : Bool) (i j : ℕ) (s t : Side) where
  Ω : Type
  [measurable : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  [inhabited : Nonempty Ω]
  P : Measure Ω
  U : Window
  V : Window
  O : Window
  boundedU : S43.BoundedDisk U
  boundedV : S43.BoundedDisk V
  c : ℝ
  d : ℝ
  h : Ω → Fld U
  k : Ω → Fld V
  T : Ω → Hierarchy
  R : Ω → Hierarchy
  leftRecord : MeasurableSpace Ω
  rightRecord : MeasurableSpace Ω
  flags : MeasurableSpace Ω
  G : Set Ω
  admissible : @AdmissiblePair Ω leftRecord rightRecord flags measurable
    P U V O c d h k T R G
  sample : Ω → PairSample
  sample_measurable : @Measurable Ω PairSample measurable inferInstance sample
  identify : ∀ᵐ ω ∂P, ω ∈ G →
    let x := sample ω
    let W := selectedWall x.2.1 i
    let B := selectedWall x.2.2 j
    (x.2.1 i).isSome → (x.2.2 j).isSome → W.side s ⊆ B.side t →
    2 * heightGap ≤ |realSideMean x.1.rep W s - realSideMean x.1.rep B t| →
    ∃ a : AlignedRealLift U V O (h ω) (k ω),
      Nonempty (RootMatch p x.1.rep x.2.2 W B s t (T ω) (R ω) O
        ((a.shift : ℝ) * commonPeriod))

attribute [instance] ComparisonExperiment.measurable ComparisonExperiment.standard
  ComparisonExperiment.inhabited

def ComparisonExperiment.successLaw {p : Bool} {i j : ℕ} {s t : Side}
    (C : ComparisonExperiment p i j s t) : Measure PairSample :=
  (C.P.restrict C.G).map C.sample

/-- Mutual null domination expresses exhaustion of the original product
by finite success experiments. No Borel assumption about STAR is needed. -/
def ComparisonCover (p : Bool) (P : Measure PairSample) (i j : ℕ) (s t : Side) : Prop :=
  ∃ C : ℕ → ComparisonExperiment p i j s t,
    P ≪ Measure.sum (fun n => (C n).successLaw) ∧
    ∀ n, (C n).successLaw ≪ P

theorem ComparisonExperiment.ae_star (hb : BoundaryComparison)
    {p : Bool} {i j : ℕ} {s t : Side} (C : ComparisonExperiment p i j s t) :
    ∀ᵐ x ∂C.successLaw, SlotStar i j s t x := by
  letI : IsProbabilityMeasure C.P := C.admissible.probability
  letI := P206.auxiliary_standardBorel
  letI := P206.wall_standardBorel
  have hmG : MeasurableSet C.G := C.admissible.flags_le _ C.admissible.success
  apply Lib.N22_1.ae_map_pred_source_sigmaFinite C.sample_measurable
  apply (ae_restrict_iff' hmG).2
  have hc := (hb.2 C.Ω C.leftRecord C.rightRecord C.flags C.P C.U C.V C.O
    C.boundedU C.boundedV C.c C.d C.h C.k C.T C.R C.G C.admissible).1
  filter_upwards [hc, C.identify] with ω hc hm hg
  intro hi hj hsub hgap
  obtain ⟨a, ⟨m⟩⟩ := hm hg hi hj hsub hgap
  exact m.star (hc hg a).1 hsub hgap

theorem ComparisonCover.ae_star (hb : BoundaryComparison)
    {p : Bool} {P : Measure PairSample} {i j : ℕ} {s t : Side}
    (hC : ComparisonCover p P i j s t) : ∀ᵐ x ∂P, SlotStar i j s t x := by
  obtain ⟨C, hdom, -⟩ := hC
  apply hdom.ae_le
  exact Measure.ae_sum_iff.2 fun n => (C n).ae_star hb

theorem quantitativePairStar_of_slots {P : Measure PairSample}
    (hs : ∀ i j s t, ∀ᵐ x ∂P, SlotStar i j s t x) :
    ∀ᵐ x ∂P, QuantitativePairStar x.1.rep x.2.1 x.2.2 := by
  have hall : ∀ᵐ x ∂P, ∀ i j s t, SlotStar i j s t x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun s => ae_all_iff.2 fun t => hs i j s t
  filter_upwards [hall] with x hx W V s t hW hV hsub hgap
  obtain ⟨i, hi⟩ := hW
  obtain ⟨j, hj⟩ := hV
  have hh := hx i j s t (by simp [hi]) (by simp [hj])
  simp only [selectedWall, hi, hj, Option.getD_some] at hh
  exact hh hsub hgap

def pairSwap : PairSample ≃ᵐ PairSample :=
  (MeasurableEquiv.refl AuxiliaryField).prodCongr MeasurableEquiv.prodComm

theorem product_swap (K L : Kernel AuxiliaryField WallSystem)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    (auxiliaryLaw.compProd (K.prod L)).map pairSwap =
      auxiliaryLaw.compProd (L.prod K) := by
  rw [← Kernel.map_prod_swap K L, Measure.compProd_map measurable_swap]
  rfl

theorem ae_product_swap {K L : Kernel AuxiliaryField WallSystem}
    [IsMarkovKernel K] [IsMarkovKernel L] {A : PairSample → Prop}
    (h : ∀ᵐ x ∂auxiliaryLaw.compProd (L.prod K), A x) :
    ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L), A (pairSwap x) := by
  rw [← product_swap K L] at h
  exact ae_of_ae_map pairSwap.measurable.aemeasurable h

end CriticalFK.P1080
