import CriticalFK.S08DefsPalmLimits

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

/-- P5.9e, p.69: finite-window convergence of the COMPLETE abstract matched
pair with phase. Repair: use homogeneous rescaling, never convergence of
regular conditional laws at an individual fixed area.
from: P5_9a, P5_9c, P5_9d_repaired, S04.L4_1, S05.L4_7, X_AGArea. -/
def P5_9e : Prop :=
  (∀ γ C : ℝ, (S04.Subcritical γ ∨ γ = 2) → 0 < C →
    homogeneousPairLaw γ C = separatedQuantumPairLaw γ C) ∧
  ∀ ν νdisk, SimpleCLEFamily ν νdisk → ∀ γ : ℕ → ℝ, EndpointSequence γ →
    ∀ c C ε : ℝ, 0 < c → c < C → 0 ≤ ε → ε < 1 / 2 →
      (separatedQuantumPairLaw 2 criticalPalmConstant) (frontier (pairWindow c C ε)) = 0 →
      S03.WeakLimit
        (fun n => (separatedQuantumPairLaw (γ n) (cutConstant ν νdisk (γ n))).restrict
          (pairWindow c C ε))
        ((separatedQuantumPairLaw 2 criticalPalmConstant).restrict (pairWindow c C ε))

/-- P5.9f, pp.69–70: the limiting disks are the ACTUAL two complementary
cuts of the prescribed sphere, jointly with their closed charts, stable area
marks, and every boundary length label. Repairs G4/G7: side areas are bounded
away from zero before exhaustion, and finite masses are handled separately.
from: P5_9b, P5_9d_repaired, P5_9e, S06.L4_9, S06.P4_10, S06.E4_1,
S01.L2_5, X_Devlin, X_GaussianPalm, X_Koebe. -/
def P5_9f : Prop :=
  ∃ J₀ : Measure CutRecord,
    SeparatedCutMeasure 2 criticalPalmConstant (ST2.Pcrit : Measure ST2.State)
      (ST3.cle4Law : Measure ST3.LoopCollection)
      (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) J₀ ∧
    ∀ ν νdisk, SimpleCLEFamily ν νdisk → ∀ γ : ℕ → ℝ, EndpointSequence γ →
      ∃ J : ℕ → Measure CutRecord,
        (∀ n, SeparatedCutMeasure (γ n) (cutConstant ν νdisk (γ n))
          (ST2.subcriticalLaw (γ n)) (ν (γ n ^ 2)) (νdisk (γ n ^ 2)) (J n)) ∧
        ∀ K W c C ε : ℝ, 0 < K → 0 < W → 0 < c → c < C →
          0 < ε → ε < 1 / 2 →
          J₀ (frontier (cutWindow K W c C ε)) = 0 →
          (∀ n, J n (cutWindow K W c C ε) < ⊤) ∧
          J₀ (cutWindow K W c C ε) < ⊤ ∧
          FiniteCutCoupling J J₀ (cutWindow K W c C ε)

/-- P5.9g, pp.70–71: divide the separated intensity by 2v(1-v), keep both
interior CLE kernels, and mix a specified positive scale density. G5 repair:
this is equivalence of null sets under Lebesgue-class mixing in A>0.
from: P5_9f, S01.E2_5, ST2.T1_1, X_ACSWLoop, X_KWSphere. -/
def P5_9g : Prop :=
  (∀ᵐ x ∂criticalLoopPalm, 0 < sideArea x ∧ sideArea x < 1) ∧
  (∀ μ ρ : Measure PalmPoint,
    (∀ᵐ x ∂μ, 0 < sideArea x ∧ sideArea x < 1) →
    (∀ᵐ x ∂ρ, 0 < sideArea x ∧ sideArea x < 1) →
    Measurable sideArea → separatedPalm μ = separatedPalm ρ → μ = ρ) ∧
  CriticalCutIdentity ∧ ScaledCutIdentity ∧ AllAreaClass

/-- Generic positive-density mixture fact used in the all-area clause.
It stays general for arbitrary measurable kernels, rather than hard-coding
critical surfaces or a spurious probability law for 'arbitrary area'.
from: measure.withDensity absolute continuity, kernel integration. -/
def U5_9_scale_class : Prop :=
  ∀ (E : Type) [MeasurableSpace E] (μ : Measure E)
    (scale : ℝ → E → E), SigmaFinite μ → Measurable (fun x : ℝ × E => scale x.1 x.2) →
    ∀ w w', PositiveScaleDensity w → PositiveScaleDensity w' →
      (scaleMixture w scale μ).AbsolutelyContinuous (scaleMixture w' scale μ) ∧
      (scaleMixture w' scale μ).AbsolutelyContinuous (scaleMixture w scale μ)

end CriticalFK.S08
