import CriticalFK.S07DefsLimitLaws

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- L5.6a, pp.60–61: Brownian-scale signed Bessel clocks, symmetric PV drivers
and nonzero excursions converge; the standardized driver stays independent of
the Liouville parent. Half-capacity convention: ∂t g=2/(g-W).
from: L5_4, L5_5, X-Levy, X-MSW-CPI, X-Kammerer. -/
def L5_6a : Prop :=
  (∀ κ : ℕ → ℝ, (∀ n, 8 / 3 < κ n ∧ κ n < 4) → Tendsto κ atTop (𝓝 4) →
    ∀ᵐ B ∂MoT.Lev.wiener,
      LocallyUniform (fun n => speedClock (besselDimension (κ n)) B) (fun t => (t : ℝ)) ∧
      LocallyUniform (fun n => inverseClock (besselDimension (κ n)) B) id ∧
      LocallyUniform (fun n => principalValue (besselDimension (κ n)) B) (principalValue 1 B) ∧
      LocallyUniform (fun n => forceDriver (κ n) B) (forceDriver 4 B) ∧
      LocallyUniform (fun n => branchDriver (κ n) B) (branchDriver 4 B) ∧
      ExcursionsMatch (fun n => signedBessel (besselDimension (κ n)) B) (signedBessel 1 B) ∧
      (∀ δ ∈ Set.insert 1 (range fun n => besselDimension (κ n)), ∀ s,
        Tendsto (pvTruncation δ B s) (𝓝[>] 0) (𝓝 (principalValue δ B s)))) ∧
  (S05.branchLaw 4).map (fun g => (g.force, g.driver)) = criticalDriverLaw ∧
  ∀ z Q, IsGeometricLimit z Q →
    Q.map (fun w => (((limitBranch w).parent.disk, (limitBranch w).parent.target),
      ((limitBranch w).exploration.geometry.force,
        (limitBranch w).exploration.geometry.driver))) =
      (S05.J 2 z).prod criticalDriverLaw

/-- The symmetric jump sum has no drift left over in the critical clock. -/
def SymmetricJumpRecovery (v : CornerPath) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < v.1 → ∀ a, ∀ η > 0,
    ∀ᶠ n in atTop, ∀ t ≤ H,
      |sidePath v a t - sidePath v a 0 -
        ∑' j, (match jumpEnumeration v j with
        | none => 0
        | some k => if k.2 = a ∧ k.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < |sideJump v a k.1|
            then sideJump v a k.1 else 0)| < η

/-- L5.6b, p.62: positive-loop counts recover intrinsic time, and the actual
geometry fixes every sign, magnitude, pinch and side. The a.s. count identity
is transferred by localization; transformed counts are not asserted Poisson.
from: L4.5, L5_1, L5_5, L5_6a, X-Levy. -/
def L5_6b : Prop := ∀ z Q, IsGeometricLimit z Q → ∀ᵐ w ∂Q,
  let b := limitBranch w
  MatchedJumps b ∧ IntrinsicClock (branchPath b) ∧ SymmetricJumpRecovery (branchPath b)

/-- L5.6c, pp.62–63: remaining disks have their past-only two-mark kernel;
all jump disks have the whole-path product kernel, including future-dependent
length selections. Only abstract marked-surface tests are used.
from: P4.6, L4.7, L5_4, L5_5a, L5_6b, X-MSW-LQG, X-Kammerer. -/
def L5_6c : Prop := ∀ z Q, IsGeometricLimit z Q →
  FullMarkedLaw Q limitBranch ∧ MarkedPastLaw Q limitBranch

/-- Identification step inside L5.6: the entire geometric readout is determined
by the parent and independent limiting driver, with the recovered length clock.
This is a proof obligation, not an extra hypothesis on the limiting law.
from: L5_6a, L5_6b, L5_5, actual charge-2 pullbacks in L5_4b. -/
def DriverReadout_identification : Prop := ∀ z Q, IsGeometricLimit z Q →
  Q.map limitBranch = (cutSampleLaw 2 z).map (cutReadout 2) ∧
    Q.map (fun w => ((limitBranch w).parent.disk, (limitBranch w).parent.target)) = S05.J 2 z

/-- L5.6, pp.60–63: every geometric subsequential limit is the prescribed
independent critical branch, with its actual marked cutting laws.
from: L5_4, L5_5, L5_6a, L5_6b, L5_6c, DriverReadout_identification. -/
def L5_6 : Prop := ∀ z Q, IsGeometricLimit z Q →
  Q.map limitBranch = (cutSampleLaw 2 z).map (cutReadout 2) ∧ CriticalMarkedCuttingLaw Q limitBranch z ∧
    (∀ᵐ w ∂Q, MatchedJumps (limitBranch w) ∧ IntrinsicClock (branchPath (limitBranch w)))

end CriticalFK.S07
