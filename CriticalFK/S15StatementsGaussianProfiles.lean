import CriticalFK.S15StatementsGaussian
import CriticalFK.S15DefsTrials
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The geometric and conditional-Gaussian obligations G1. These are additional
clauses of the mapped tilt/harmonic/trial packets, not assumed facts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

/-- U8.2-tilt, pp.140–141. Exact moving-circle logarithmic covariance. Strict
DISK containment is required. At coinciding angular parameters Real.log 0 is
irrelevant to the integral, not a licence to ignore a positive-mass singularity.
from: X-Gaussian (logarithmic circle-potential identity). -/
def U8_2_tilt_covariance : Prop :=
  ∀ (z : ℕ → ℂ) (m R c : ℝ), 1 < m → 0 < R →
    (∀ j k : ℕ, j < k → dist (z j) (z k) + R*m^(-(k : ℤ)) < R*m^(-(j : ℤ))) →
    ∀ j k : ℕ,
      (2 * Real.pi)^(-2 : ℤ) *
        (∫ θ in Icc (0 : ℝ) (2*Real.pi), ∫ φ in Icc (0 : ℝ) (2*Real.pi),
          c - Real.log ‖(z j + R*m^(-(j : ℤ))*Complex.exp (θ*Complex.I)) -
            (z k + R*m^(-(k : ℤ))*Complex.exp (φ*Complex.I))‖) =
        Real.log m * min j k + c - Real.log R

/-- U8.2-harmonic, pp.141–142. ACTUAL profile law after conditioning on the
entire real circle path under every terminal tilt: mean bound, covariance operator
bound and trace bound on every finite deterministic sublist, and the selected
leader tail. E is the chosen Hilbert charge/profile realization. No independence
of the profiles from the path selecting them is an assumption.
from: U8.2-clumps, U8.2-regression, U8.2-harmonic, U8.2-harmonic_profiles. -/
def U8_2_harmonic_conditional {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (Pstar : ℕ → Measure Ω) (X : Ω → ℕ → ℝ) (Z : Ω → ℕ → E)
    (K : ℕ → Kernel (ℕ → ℝ) (ℕ → E)) (leaders : ℕ → Ω → Finset ℕ) (m : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ k, (Pstar k).map (fun ω => (X ω, Z ω)) = ((Pstar k).map X) ⊗ₘ K k) ∧
    (∀ k, ∀ᵐ x ∂(Pstar k).map X,
      (∀ v : ℕ → E, IsGaussianProcess (fun j z => inner ℝ (v j) (z j)) (K k x)) ∧
      (∀ j, 0 < j → j ≤ k → Integrable (fun z => z j) (K k x) ∧
        ‖∫ z, z j ∂K k x‖ ≤ C * regressionTail m x j k) ∧
      ∀ (n : ℕ) (a : Fin n → ℕ), Function.Injective a → (∀ i, 0 < a i ∧ a i ≤ k) →
        (∑ i, ∫ z, ‖z (a i) - ∫ y, y (a i) ∂K k x‖^2 ∂K k x) ≤ C*n ∧
        ∀ v : Fin n → E,
          covariance (fun z => ∑ i, inner ℝ (v i) (z (a i)))
            (fun z => ∑ i, inner ℝ (v i) (z (a i))) (K k x) ≤ C * ∑ i, ‖v i‖^2) ∧
    ∀ B η : ℝ, 0 < B → 0 < η → ∃ H C' : ℝ, 0 < H ∧ 0 < C' ∧
      ∀ N k : ℕ, 1 ≤ N →
        Pstar k {ω | η*N < (((leaders N ω).filter (fun j => j ≤ k ∧ H < ‖Z ω j‖)).card : ℝ)} ≤
          ENNReal.ofReal (C' * Real.exp (-B*N))

/-- U8.2-trials, p.142. The selected shell set, stopping path and permitted
harmonic observations are exterior measurable, and the actual innovations/private
pools retain the product law. Deterministic finite ancestry FIRST; grid union LATER.
The input maps/laws are those of that joint construction, not arbitrary events
which one is allowed to put into the exterior sigma field.
from: T7.17, C7.25, L7.20, L7.22, U8.2-candidates; GFF Markov decomposition. -/
def U8_2_trials_exterior {Ω L E H S : Type} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace S]
    (P : Measure Ω) (n : ℕ) (selected : Ω → Finset (Fin n))
    (circlePath : Ω → ℕ → ℝ) (harmonic : Ω → H)
    (innovation : Ω → Fin n → E) (pools : Ω → Fin n → S)
    (dirichlet : Fin n → Measure E) (privatePool : Fin n → Measure S) : Prop :=
  ∃ exterior : Ω → L, Measurable exterior ∧
    ∃ (select : L → Finset (Fin n)) (circles : L → ℕ → ℝ) (profile : L → H),
      Measurable select ∧ Measurable circles ∧ Measurable profile ∧
      selected = select ∘ exterior ∧ circlePath = circles ∘ exterior ∧ harmonic = profile ∘ exterior ∧
      P.map (fun ω => (exterior ω, innovation ω, pools ω)) =
        (P.map exterior).prod ((Measure.pi dirichlet).prod (Measure.pi privatePool))
end CriticalFK.S15
