import CriticalFK.P1171Gaps
import CriticalFK.P1171Catch
import IGBlueprint.Lib.N80_5FinLvl
import IGBlueprint.Lib.N34_4PushCov
import IGBlueprint.Lib.N27_4FiberBridge

/-! P1307: countable families of tests which are sequentially dense among the tests with support in
one rational block and with a further property; continuity of the Gaussian characters. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal Distributions
namespace CriticalFK.P1307
open IGBlueprint.Root80_5 (block exists_block Disc)

/-- Tests with support in one rational block. -/
abbrev BT (l : List Disc) := 𝓓^{⊤}_{block l}(ℂ, ℝ)

/-- A test of a block as a test of a window. -/
def inB {l : List Disc} {U : Window} (h : (block l : Set ℂ) ⊆ points U) (p : BT l) : Test U :=
  TestFunction.ofSupportedIn h p

theorem inB_apply {l : List Disc} {U : Window} (h : (block l : Set ℂ) ⊆ points U) (p : BT l)
    (z : ℂ) : inB h p z = p z := rfl

theorem continuous_inB {l : List Disc} {U : Window} (h : (block l : Set ℂ) ⊆ points U) :
    Continuous (inB h) := TestFunction.continuous_ofSupportedIn h

/-- A test of a block as a plane test. -/
def pl {l : List Disc} (p : BT l) : PlaneTest := inB (U := ⊤) (subset_univ _) p

theorem continuous_pl {l : List Disc} : Continuous (pl (l := l)) := continuous_inB _

theorem pl_supp {l : List Disc} (p : BT l) : tsupport (pl p) ⊆ (block l : Set ℂ) :=
  p.tsupport_subset

theorem dense_in {l : List Disc} (S : Set (BT l)) : ∃ T ⊆ S, T.Countable ∧ ∀ p ∈ S,
    ∃ u : ℕ → BT l, (∀ n, u n ∈ T) ∧ Tendsto u atTop (𝓝 p) := by
  have h1 : SecondCountableTopology (BT l) := secondCountableTopology_testK _
  obtain ⟨T, hT, hc, hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  exact ⟨T, hT, hc, fun p hp => mem_closure_iff_seq_limit.1 (hd hp)⟩

/-- The tests of a block which avoid `D`. -/
def avoid (D : Window) (l : List Disc) : Set (BT l) :=
  {p | Disjoint (tsupport (p : ℂ → ℝ)) (points D)}

def avT (D : Window) (l : List Disc) : Set (BT l) := (dense_in (avoid D l)).choose

/-- Countably many plane tests which avoid `D`. -/
def offT (D : Window) : Set PlaneTest := ⋃ l : List Disc, pl '' avT D l

theorem offT_countable (D : Window) : (offT D).Countable :=
  countable_iUnion fun l => (dense_in (avoid D l)).choose_spec.2.1.image _

theorem offT_dense (D U : Window) (φ : PlaneTest) (h1 : tsupport φ ⊆ points U)
    (h2 : Disjoint (tsupport φ) (points D)) : ∃ u : ℕ → offT D,
      (∀ n, tsupport (u n : PlaneTest) ⊆ points U ∧ Disjoint (tsupport (u n : PlaneTest)) (points D)) ∧
      Tendsto (fun n => (u n : PlaneTest)) atTop (𝓝 φ) := by
  obtain ⟨l, hl, hlU⟩ := exists_block U.isOpen φ.hasCompactSupport.isCompact h1
  have hs := (dense_in (avoid D l)).choose_spec
  obtain ⟨u, hu, ht⟩ := hs.2.2 (mkT ⊤ φ hl) h2
  refine ⟨fun n => ⟨pl (u n), mem_iUnion.2 ⟨l, mem_image_of_mem _ (hu n)⟩⟩,
    fun n => ⟨(pl_supp _).trans hlU, hs.1 (hu n)⟩, ?_⟩
  have h3 := (continuous_pl.tendsto (mkT ⊤ φ hl)).comp ht
  exact h3

/-- Countably many tests of one block, dense. -/
def allT (l : List Disc) : Set (BT l) := (dense_in (univ : Set (BT l))).choose

theorem allT_countable (l : List Disc) : (allT l).Countable :=
  (dense_in (univ : Set (BT l))).choose_spec.2.1

theorem allT_dense {l : List Disc} (p : BT l) : ∃ u : ℕ → BT l, (∀ n, u n ∈ allT l) ∧
    Tendsto u atTop (𝓝 p) := (dense_in (univ : Set (BT l))).choose_spec.2.2 p trivial

theorem green_nonneg {V : Window} (hV : ZBAdmissible V) (φ : Test V) :
    0 ≤ greenCov (points V) φ φ := by
  have h := zeroGFFTestCov_eq_inner hV φ φ
  exact (h.symm ▸ real_inner_self_nonneg : 0 ≤ QuantumZipper.zeroGFFTestCov V φ φ)

theorem green_nonneg_pl {V : Window} (hV : ZBAdmissible V) {l : List Disc}
    (h : (block l : Set ℂ) ⊆ points V) (p : BT l) :
    0 ≤ greenCov (points V) (pl p) (pl p) := green_nonneg hV (inB h p)

theorem continuous_green {V : Window} (hV : ZBAdmissible V) {l : List Disc}
    (h : (block l : Set ℂ) ⊆ points V) :
    Continuous fun p : BT l => greenCov (points V) (pl p) (pl p) :=
  IGBlueprint.Lib.N34_4.continuous_greenCov_supported hV (block l) h

/-- Restricted tests of the fixed side are plane tests. -/
theorem restrict_eq (U : Window) (h : PlaneField) (φ : Test U) (ψ : PlaneTest)
    (e : ∀ z, ψ z = φ z) : restrictField U h φ = h ψ :=
  IGBlueprint.Lib.N27_4.restrictField_apply_of_coe le_top h φ ψ e

end CriticalFK.P1307
