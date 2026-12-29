import CriticalFK.I01DefsActual10Passages
import CriticalFK.I01DefsActual10Kernels
import CriticalFK.I01DefsActual10Model
import CriticalFK.I01DefsActual10Ordinary
import CriticalFK.I01StatementsMainTangents
import CriticalFK.S20StatementsTangents
import CriticalFK.S20StatementsRecords
import CriticalFK.S20StatementsGeometry
import CriticalFK.I01DefsCriticalExponent

/-! Section 10.3 to 10.5 (pp.180--196): closed statements for the actual helpers,
passages and buffered records in the contradiction branch of Section 11 (task I03). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-- The contradiction branch: admissible sizes and too many bad times. -/
def ForFailure (Q : (c : S20.ScaleParameters) → S19.Buffers → (ℕ → S20.LargeParameters) →
    (ℕ → ℕ) → Prop) : Prop :=
  ∀ c buffers s interval, buffers.Admissible → S20.AdmissibleSequence c s →
    PersistentFailure c buffers s interval → Q c buffers s interval

/-- The contradiction branch for the exponent of the critical metric. -/
def ForCritical (Q : (c : S20.ScaleParameters) → S19.Buffers → (ℕ → S20.LargeParameters) →
    (ℕ → ℕ) → Prop) : Prop :=
  ForFailure fun c buffers s interval => CriticalExponent c.xi → Q c buffers s interval

/-- The same along one joint extraction of all readings, at one base. -/
def ForPassages (Q : S20.TangentSystem HelperSample → Prop) : Prop :=
  ForFailure fun c buffers s interval => ∀ φ ν, IsPassageExtraction c buffers s interval φ ν →
    ∀ a, Q (passageSystem c buffers s interval φ ν a)

/-- p.182. The enlarged experiment is a probability space over the main sample.
from: MainProbability, S08 raw-word normalization, finite products. -/
def HelperProbability : Prop := ∀ d p, IsProbabilityMeasure (helperLaw d p) ∧
  (helperLaw d p).map HelperSample.main = finiteBalancedLaw p

/-- p.182. Bad times and conditioning read the main sample only, so the lift of the
enlarged experiment projects to the main lift. from: HelperProbability. -/
def HelperLiftMarginal : Prop := ∀ c buffers s interval n,
  (S20.liftedLaw c (helperExperiment c buffers s interval) n).map (fun x => (x.1.main,x.2)) =
    S20.liftedLaw c (mainExperiment c buffers s interval) n

/-- p.181. The general lift statements apply to the enlarged experiment.
from: MainRawAdmissible, HelperProbability (`labelPath` has the same increments). -/
def HelperRawAdmissible : Prop := ForFailure fun c buffers s interval =>
  ∃ n₀, S20.RawAdmissible c
    (helperExperiment c buffers (fun n => s (n+n₀)) (fun n => interval (n+n₀)))

/-- U10.3-helpers, p.182. Original law, any fixed addresses and any offspring disk:
before each prescription the unexplored polygons are independent critical disks
given the prior, and the augmented word is dominated by the raw word. ONE constant
serves all disks, addresses and prescriptions.
from: S20.U10_3_helpers (pattern), FreshQueryProduct, D10_2, StoppedFreshness,
MainRawDomination, L10_11, HelperKernelFacts, HelperProbability. -/
def U10_3_helpers_actual : Prop := ∃ (C : ℝ≥0∞) (p₀ : ℕ), C < ∞ ∧
  ∀ (d p : ℕ) (t : Fin d → ℤ) (u : ℕ), 0 < p →
    let E := helperKernels d p t u
    ∀ k, IsProbabilityMeasure (E.historyLaw k) ∧
      E.unusedJoint k = E.historyLaw k ⊗ₘ S20.unusedFillingKernel ∧
      (E.augmentedWordJoint k).restrict
          {z | z.1.available = true ∧ p₀ ≤ z.1.startingPerimeter} ≤
        C • ((E.historyLaw k).restrict {h | h.available = true ∧ p₀ ≤ h.startingPerimeter} ⊗ₘ
          S20.helperRawKernel)

/-- p.183. Selecting the positive half, the near helper and the interfering run is a
Borel function of the joint reading; hence `limitLaw` is a true image law.
from: TangentMeasurability, càdlàg paths are determined at rational times. -/
def PassageReadingMeasurable : Prop :=
  ∀ d : ℕ, BorelSpace (BaseReading d) ∧ Measurable (passageOf : BaseReading d → _)

/-- L10.12, pp.182--185. Joint limits of the main windows, apertures and all helper runs
exist along subsequences. from: HelperRawAdmissible, U10_3_helpers_actual,
MainTangentExtractionExists, U10_3_liftEntropy, CommonKernel_entropy, U10_3_scales. -/
def PassageExtractionExists : Prop := ForFailure fun c buffers s interval =>
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (ν : Measure (PassageArray c.moment)),
    StrictMono ψ ∧ IsPassageExtraction c buffers s interval (φ ∘ ψ) ν

/-- p.182. The main part of a joint limit is a main tangent limit, so L10.12 applies.
from: HelperLiftMarginal, the projection is continuous. -/
def PassageMainMarginal : Prop := ∀ c buffers s interval φ ν,
  IsPassageExtraction c buffers s interval φ ν →
    IsMainTangentExtraction c buffers s interval φ (ν.map fun x h a => (x h a).main)

/-- L10.12 for the enlarged system, pp.182--183, in the form of the pattern.
from: S20.L10_12 (pattern), HelperRawAdmissible, PassageMainMarginal,
PassageReadingMeasurable, L10_12_main, L10_12_extraction_actual. -/
def L10_12_passages : Prop := ForPassages fun S =>
  S20.L10_12_absoluteContinuity S ∧ S20.L10_12_stationarity S ∧ S20.L10_12_core S

/-- U10.3-aperture, pp.183--184. With exactly one positive half its aperture is
infinitely far; its margin is zero or infinite; margin zero gives far near-links.
from: S20.U10_3_aperture (pattern), L10_11, L10_12_passages, U10_3_ring. -/
def U10_3_aperture_actual : Prop := ForPassages S20.U10_3_aperture

/-- U10.3-interference, pp.184--185. In a protected aperture either the near helper is
accessible, or an earlier run consumes a slot near the label at a record.
from: S20.U10_3_interference (pattern), U10_3_helpers_actual, U10_3_aperture_actual,
U10_3_ring, L10_11, U11_1_Consumption, L10_12_passages. -/
def U10_3_interference_actual : Prop := ForPassages S20.U10_3_interference

/-- U10.3-helperTangent, p.185. The accessible helper has raw windows and is singular,
positive on one side, or dips on both sides.
from: S20.U10_3_helperTangent (pattern), U10_3_helpers_actual, U10_3_interference_actual,
U10_4_entropy, RawJointUpperMass, L10_12_passages. -/
def U10_3_helperTangent_actual : Prop := ForPassages S20.U10_3_helperTangent

/-- Average over the levels of the shorter range, p.180. -/
def levelAverage (c : S20.ScaleParameters) (s : S20.LargeParameters) (f : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i ∈ S20.logLevels c s, f i) / ((S20.logLevels c s).card : ℝ≥0∞)

/-- L10.14 (reading), pp.187--189. Every retained lifted record has a completion.
from: S20.L10_14_reading (pattern), DiskEncoding, SegmentGeometryRealization, HelperProbability. -/
def L10_14_reading_actual : Prop := ForFailure fun c buffers s interval =>
  ∀ (N : IncidenceNames) (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
    S20.L10_14_reading (passageModel N c buffers s interval e a level)

/-- L10.14, pp.187--189. If the reference masses of regular events tend to zero
uniformly in the level, then their lifted masses tend to zero ON AVERAGE over the levels.
(The pattern has one level for each n; for a chosen level the claim is false, because the
entropy bound is a bound for the average.) The full record with fillings is transferred.
from: S20.L10_14_transfer (pattern), HelperRawAdmissible, U10_3_helpers_actual, U10_3_liftEntropy,
U10_4_record, U10_4_conflicts, U10_4_entropy, U10_4_binary, RawJointUpperMass, U10_3_ring. -/
def L10_14_actual : Prop := ForFailure fun c buffers s interval =>
  ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
  ∀ B : ℕ → ℤ → Set PassageRecord,
    (∀ n i, B n i ⊆ {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R}) →
    Tendsto (fun n => ⨆ i ∈ S20.logLevels c (s n),
      referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (B n i)) atTop (𝓝 0) →
    Tendsto (fun n => levelAverage c (s n) fun i =>
      liftedRecords c buffers s interval e a n i (B n i)) atTop (𝓝 0)

/-- L10.15, pp.189--191. For each test type one design of the ordinary experiment
dominates a fixed multiple of the reference on ALL regular records, for all large units.
The three recipes are the three values of `e.kind`. from: S20.L10_15 (pattern),
S20.SyntheticMinorization, S08.E5_1, S08.L5_10, U10_5_localMass, U10_3_ring, ReferenceNormalization. -/
def L10_15_actual : Prop := ∀ (d : ℕ) (e : PassageCase), e.Valid d →
  ∃ δ : TargetedDesign, δ.Valid ∧ ∃ (κ : ℝ≥0∞) (r₀ : ℝ), 0 < κ ∧ κ < ∞ ∧ ∀ r ≥ r₀,
    IsProbabilityMeasure (targetedLaw e δ r (unitPerimeter r)) ∧
    κ • (referenceRecord e r (unitPerimeter r)).restrict
        {R | RegularRecord e r (unitPerimeter r) R} ≤
      targetedRecords e δ r (unitPerimeter r)

/-- The text of L10.16 for one system of incidence names: ordinary buffered REGULAR records
carry one separator of cost `K B(P)` which is a good-time witness in EVERY balanced
completion, for any diverging K, with probability tending to one. The dips and the bounds of
the record are in `RegularRecord` (p. 191: "the strict regular subsets of records"); a
buffered record without dips has no such separator. -/
def CertificatesFor (N : IncidenceNames) : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ)
    (δ : TargetedDesign) (K : ℕ → ℝ),
    buffers.Admissible → S20.AdmissibleSequence c s → CriticalExponent c.xi →
    e.Valid c.moment → δ.Valid →
    (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) → Tendsto K atTop atTop →
    let E := passageModel N c buffers s interval e a level
    Tendsto (fun n => targetedRecords e δ (E.timeUnit n) (E.perimeterUnit n)
      {R | RegularRecord e (E.timeUnit n) (E.perimeterUnit n) R ∧
        N.apply R ∈ S20.witnessFailure E n (K n * E.costUnit (E.perimeterUnit n))})
      atTop (𝓝 0)

/-- L10.16, pp.191--196. The names of the incidences are functions of the record.
from: S20.L10_16 (pattern), U10_5_transfer_actual, U10_5_stars, L10_11, L5_14, P5_16, T1_1,
and the four steps S20.U10_5_nearFar, U10_5_corridor, U10_5_pairings, U10_5_cap of its proof. -/
def L10_16_actual : Prop := ∃ N : IncidenceNames, CertificatesFor N

/-- U10.5-transfer, pp.195--196. A certificate which is present in all completions, has odd
sides and no omitted visit is a good-time witness in all of them.
from: S20.U10_5_transfer (pattern), U10_3_scales, E9_13, the definition of `certificateIndex`. -/
def U10_5_transfer_actual : Prop :=
  ∀ (N : IncidenceNames) (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment)
    (level : ℕ → ℤ), buffers.Admissible → S20.AdmissibleSequence c s → CriticalExponent c.xi →
    e.Valid c.moment → (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
    S20.U10_5_transfer (passageModel N c buffers s interval e a level)

/-- U10.5-failure, p.196. Regular records without a universal witness at the true budget
have small reference mass at every level and small lifted mass on average.
from: S20.U10_5_failure (pattern), L10_15_actual, L10_14_actual, U10_3_scales, E9_13. -/
def U10_5_failure_actual : Prop := ∀ N : IncidenceNames, CertificatesFor N →
  ForCritical fun c buffers s interval => ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
    let F := fun (n : ℕ) (i : ℤ) =>
      {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R ∧
        N.apply R ∈ S20.witnessFailure (passageModel N c buffers s interval e a fun _ => i) n
          (S20.goodBudget c (S18.scale A) (s n))}
    Tendsto (fun n => ⨆ i ∈ S20.logLevels c (s n),
      referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (F n i)) atTop (𝓝 0) ∧
    Tendsto (fun n => levelAverage c (s n) fun i =>
      liftedRecords c buffers s interval e a n i (F n i)) atTop (𝓝 0)

/-- P10.13, pp.185, 196. In the limit neither four dips, nor a protected half with an initial
wall or with an accessible helper that dips twice, has positive probability.
from: S20.P10_13 (pattern), L10_16_actual, U10_5_failure_actual, L10_14_reading_actual,
L10_12_passages, U10_3_aperture_actual, U10_3_interference_actual, U10_3_helperTangent_actual,
PassageReadingMeasurable, D10_8 (a good witness makes the time good, so the base is not bad). -/
def P10_13_actual : Prop := ForCritical fun c buffers s interval =>
  ∀ φ ν, IsPassageExtraction c buffers s interval φ ν →
    ∀ a, S20.P10_13 (passageSystem c buffers s interval φ ν a)

end CriticalFK.I01
