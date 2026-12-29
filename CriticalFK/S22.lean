import CriticalFK.S22StatementsAssembly
import CriticalFK.S22DefinitionChecks
import CriticalFK.F09Proofs

/-! S22 entry point. No paper assertion is assumed globally. Theorems below
only assemble named step propositions, or specialize the already proved F09
finite algebra. Import individual statement modules for independent provers.
U11_4b_repaired is a definitionally equal parenthesized variant of U11_4b.
L11_12 is the full code summation; LaminarFinitePackage is its finite analytic
input. L11_12_origin supplies the restricted acyclic forward-origin case. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S22

theorem L11_8_of (hbin : E11_12) (hallocation : AllocationException) : L11_8 :=
  ⟨hbin, hallocation⟩

theorem L11_9_of (hminor : E11_13) : L11_9 := by
  intro e k M w a hw ha
  exact ⟨F09.integrable_thresholdRank M w a, hminor e k M w a hw ha⟩

/-- Finished algebraic specialization: no F09 statement ledger is imported. -/
theorem L11_9_from_F09 : L11_9 := by
  apply L11_9_of
  intro e k M w a hw ha
  exact F09.threshold_rank_minor_profit M w a hw ha

/-- The general F09 theorem retains the original integer minor and all bins. -/
theorem P11_10_of : P11_10 := by
  intro e k h M w a B shift C β g hw ha hB hC hg bands lost hwidth hdisjoint hlost S p hS hp
  simpa only [Fintype.card_fin] using
    F09.equality_gain M w a B shift C β g hw ha hB hC hg bands lost hwidth hdisjoint hlost
      S p hS (by simpa only [Fintype.card_fin] using hp)

theorem L11_11_of (hsurvival : E11_16) (hsingular : SingularShellBound)
    (hmoment : ShellLargerMoment) : L11_11 := ⟨hsurvival, hsingular, hmoment⟩

theorem LaminarFinitePackage_of (hjoint : JointLaminarBound) (hsum : SummedLaminarBound)
    (hbin : ShellBinSummation) (herror : LaminarUniformError)
    (horigin : L11_12_origin) : LaminarFinitePackage := ⟨hjoint, hsum, hbin, herror, horigin⟩

theorem L11_12_of (F : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → AddressFamily)
    (h : DeterministicCodeGain F) : L11_12 F := by
  intro lambda θ β A a hl hl' hlt htb hb hA ha
  obtain ⟨Cs, hCs, R₀, hR₀, H⟩ := h lambda θ β A a hl hl' hlt htb hb hA ha
  refine ⟨Cs, hCs, R₀, hR₀, ?_⟩
  intro d R hR tolerance ht
  obtain ⟨η, hη, hηlim, hbound⟩ := H d R hR tolerance ht
  refine ⟨η, hη, hηlim, ?_⟩
  exact hbound.mono fun n hn c hc => hn c hc _ le_rfl

theorem P11_13_of (E : S19.SegmentExperiment) (h : AddressContradiction E) : P11_13 E := h

theorem P11_14_of {E Ω : Type} [MeasurableSpace Ω]
    {O : IGBlueprint.Window} {W : ℕ → Type} (q : S18.QuantileInput E Ω O W)
    (h : CommonJointExtraction q) : P11_14 q := by
  refine ⟨?_, h⟩
  intro n
  exact q.a_pos _

theorem L11_15_of (hroot : E11_23) (hzero : U11_7d) (hjoint : U11_7e) : L11_15 := by
  intro ξ D hD
  exact ⟨finiteCalibration D, (hroot ξ D hD).1, hzero ξ D hD, hjoint ξ D hD⟩

theorem U11_7f_of (hsphere : ST2.CriticalSphereLaw ST2.Pcrit) (hjoint : L11_15) : U11_7f :=
  ⟨hsphere, hjoint⟩

end CriticalFK.S22
