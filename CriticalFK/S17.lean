import CriticalFK.S17StatementsComparison
import CriticalFK.S17StatementsRetests
import CriticalFK.S17StatementsChains
import CriticalFK.S17StatementsUniform
import CriticalFK.S17StatementsGrowthRepaired
import CriticalFK.S17StatementsCertificates
import CriticalFK.S17StatementsShortcuts
import CriticalFK.S17StatementsProfiles
import CriticalFK.S17DefsChecks
import CriticalFK.F11Chains
import CriticalFK.F11Circuits
import CriticalFK.F11FirstFailure

/-! S17 assembly only. They glue the named steps to the printed numbered conclusions by logic.
The obsolete growth draft is explicitly excluded from every assembly premise
and conclusion; use L9_3_repaired. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

theorem L9_2_of (hu : L9_2_upper) (hl : L9_2_lower)
    (hd : L9_2_diverging) (hi : L9_2_infinite) : L9_2 := ⟨hu, hl, hd, hi⟩

theorem L9_3_of (hg : L9_3_growth_repaired) (hr : E9_2) : L9_3_repaired := ⟨hg, hr⟩

theorem L9_4_of (hu : E9_3) (hj : L9_4_join)
    (hc : L9_4_continuity) (hp : L9_4_ports) : L9_4 := ⟨hu, hj, hc, hp⟩

theorem L9_5_of (hd : L9_5_density) (hs : U9_shift) : L9_5 := ⟨hd, hs⟩

theorem U9_uniform_of (ha : U9_uniform_atoms) (ht : U9_uniform_tolerance) : U9_uniform :=
  ⟨ha, ht⟩

/-- Actual shifted shortcut density obtained from the printed unshifted event,
with the SAME p, d, δ and c₁ and the converted label i+m. -/
theorem L9_5_shifted_of (hs : U9_shift)
    {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O)
    (g : S15.ShellGeometry) (s : S15.Shell) (d δ p : ℝ) (c₁ : ℝ≥0)
    (h : ∀ᶠ N in atTop, ShortcutDensity μ E D g s d δ c₁ p (1 / 2) 0 N) :
    ∀ m : ℤ, ∀ᶠ N in atTop, ShortcutDensity μ E D g s d δ c₁ p (1 / 3) m N := by
  let A : Set ℤ := {i | ENNReal.ofReal p ≤ μ
    (ShortcutEvent (E i) D (middle g s) (buffer g s)
      (d * s.radius) (δ * s.radius) c₁)}
  have hA : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) / 2 ≤
      (((Finset.Icc (N : ℤ) (2 * N)).filter (fun i => i ∈ A)).card : ℝ) := by
    simpa [ShortcutDensity, A, div_eq_mul_inv, mul_comm] using h
  intro m
  simpa [ShortcutDensity, A] using
    hs.1 A (by simpa [A] using hA) m (1 / 3) (by norm_num) (by norm_num)

#print axioms L9_2_of
#print axioms L9_3_of
#print axioms L9_4_of
#print axioms L9_5_of
#print axioms L9_5_shifted_of
#print axioms CriticalFK.F11.upper_chain_bound
#print axioms CriticalFK.F11.lower_chain_liminf
#print axioms CriticalFK.F11.small_surrounding_circuits
#print axioms CriticalFK.F11.no_first_failure
#print axioms CriticalFK.F11.record_scales
end CriticalFK.S17
