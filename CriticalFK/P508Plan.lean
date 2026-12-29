import CriticalFK.P508Events
import CriticalFK.P508Transport
import CriticalFK.I01StatementsActual11Failure
import CriticalFK.I01StatementsPrimary

/-! P508: independent finite geometry, measurable selection, band estimates,
time estimates, counting, and all-vertex access. No gap assumes another gap.
The old unrestricted P10_9 is deliberately replaced by BadTimeBound_close. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P508
open I01

/-- Finite combinatorial realization.
Use P505.embeddedCut_exists (P505Incidence) for the roots and DiskEncoding
to identify every retained/detached code. Induct through balancedFillings;
F14.segment_child_nodes_lt (F14DiskProofs) is the abstract node-decrease model.
The budget is positive, so every positive child has had at least one peel.
Retain the stopped survivor; the nodes+1 fuel is not a probabilistic cutoff. -/
def Gap1 : Prop :=
  I01.DiskEncoding → I01.FiniteFanRealization →
  ∀ n, ∀ᵐ x ∂finiteLaw n,
    (rootBalancedCodes x).length = 2 ∧
    ∀ z ∈ sphereBalancedCodes x, ∀ q ∈ balancedChildren z,
      q.1.nodes < z.1.nodes

/-- Chronological geometry in the original sphere.
Transport SegmentGeometryRealization along each embedded disk's flag map,
using P508.originalAdvanceCode_marks (P508Transport) for mark changes.
The repaired advanceRegion includes both active edges. Glue adjacent selected
polygonal pieces at their common tip; use exact state/word length for padding.
P506Selectors supplies selector correctness and state-length bounds. -/
def Gap2 : Prop :=
  I01.DiskEncoding → I01.FiniteFanRealization → I01.SegmentGeometryRealization →
  ∀ n, ∀ᵐ x ∂finiteLaw n, ∀ z ∈ sphereBalancedCodes x,
    Continuous (originalTrunkPoint x.1 z) ∧ (originalTrunk x.1 z).Padded

/-- Borel family of continuous paths.
P507.diskCode_prefix (P507Measurable) reduces root tapes to finitely many bits;
all descendant codes are deterministic functions of the two root codes.
Use P508.originalTrunk_curve_marks and P508Placement's jointly
continuous uniformization; curry into C(ℝ,Sphere), then use IGBlueprint.listSigma.
The continuity guard is invariant under change of normalization marks. -/
def Gap3 : Prop := I01.DiskEncoding →
  ∀ n, Measurable (sphereTrunks (n := n))

/-- Finite occurrence events, including quantified times.
For fixed map and root coin prefixes, moving marks conjugates the trajectory
and all flag triangles by the same homeomorphism (P508Transport).
Thus the least containing flag, blue dart, graph distance and these two
predicates are mark-independent. Factor through the finite prefixes as in
P507.measurableSet_geometry_readout (P507Measurable); no uncountable Borel union. -/
def Gap4 : Prop := I01.DiskEncoding →
  (∀ n K M, MeasurableSet (coarseCount n K M)) ∧
  (∀ n ε K, MeasurableSet (coarseCover n ε K))

/-- Whole-trunk band decay.
Choose StartClose exponents via exists_closeExponents and apply the repaired
bad-time bound. Sum failures using P10_6 expected counts and apply the
recurrence backwards from U10_10_terminal. Convert joins by L10_7 and use
MarginalVolumeTransfer on each root separately under exact-size conditioning.
P386Crossing and P390 give the stopping-line/count tools; no joint domination. -/
def Gap5 : Prop :=
  I01.L10_4 → I01.U10_10_recurrence_real →
  S19.U10_10_terminal → S19.P10_6 → I01.BadTimeBound_close →
  S19.L10_7 → S19.U10_8_parameters → I01.TrunkRealization →
  ∃ β > 0, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
    finiteLaw n (diameterFailure n β C) ≤ ENNReal.ofReal η

/-- Chronological modulus on bounded bands.
Use the same admissible close exponents and recurrence, starting at a large
time level N rather than the base level. U10_10_terminal controls the finite
last scale uniformly. P10_6 counts the bounded-band callers; the exponential
failure sum is uniform in n, and the normalized time width tends to zero.
Transfer each root marginal with S19.L10_7, preserving its one sampled tape. -/
def Gap6 : Prop :=
  I01.L10_4 → I01.U10_10_recurrence_real →
  S19.U10_10_terminal → S19.P10_6 → I01.BadTimeBound_close →
  S19.L10_7 → S19.U10_8_parameters → I01.TrunkRealization →
  ∀ K : ℕ, ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
    finiteLaw n (timeFailure n K ε r) ≤ ENNReal.ofReal η

/-- Tight number of callers in every bounded band.
Apply P10_6.CrossingTight and ExpectedBandCounts to the balanced recursion
identified by D10_2. Transfer to the original exact-size law with the two
separate marginal bounds in L10_7; use Markov's inequality for the finite sum
of counts. Central-loop window truncation precedes the choice of M.
This counting lemma has no metric modulus or all-vertex coverage premise. -/
def Gap7 : Prop := I01.D10_2 → S19.P10_6 → S19.L10_7 →
  ∀ K : ℕ, ∀ η > 0, ∃ M : ℕ, ∀ᶠ n in atTop,
    finiteLaw n (coarseCount n K M)ᶜ ≤ ENNReal.ofReal η

/-- All-vertex access to coarse trunks.
Use I01.L10_3's TutteAccess on every ancestry, P10_6.SimultaneousAncestry,
and L10_7.LocalPrimalJoins for the face-incidence cost. Sum the decreasing
trunk-diameter costs from I01.U10_10_trunks along small-band descendants.
Charge central-ring vertices explicitly to the two root boundaries; they
are not inside either disk. This lemma does not assert a bound on the count. -/
def Gap8 : Prop := I01.L10_3 → S19.P10_6 → S19.L10_7 → I01.U10_10_trunks →
  ∀ η > 0, ∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop,
    finiteLaw n (coarseCover n ε K)ᶜ ≤ ENNReal.ofReal η

theorem TrunkRealization_plan (h1 : Gap1) (h2 : Gap2)
    (hD : I01.DiskEncoding) (hF : I01.FiniteFanRealization)
    (hG : I01.SegmentGeometryRealization) : I01.TrunkRealization := by
  intro n
  filter_upwards [h1 hD hF n, h2 hD hF hG n] with x hx hy
  exact ⟨hx.1, hy, hx.2⟩

theorem EndpointReadersMeasurable_plan (h3 : Gap3) (h4 : Gap4)
    (hD : I01.DiskEncoding) : I01.EndpointReadersMeasurable := by
  refine ⟨h3 hD, ?_, fun n r ε => endpointFailure_measurable b n r ε⟩
  intro n ε K M
  rw [trunkApproximation_eq]
  exact (((h4 hD).1 n K M).inter ((h4 hD).2 n ε K)).nullMeasurableSet

theorem U10_10_trunks_plan (h5 : Gap5) (h6 : Gap6)
    (hL : I01.L10_4) (hR : I01.U10_10_recurrence_real)
    (hT : S19.U10_10_terminal) (hP : S19.P10_6) (hB : I01.BadTimeBound_close)
    (hJ : S19.L10_7) (hE : S19.U10_8_parameters)
    (hG : I01.TrunkRealization) : I01.U10_10_trunks :=
  ⟨h5 hL hR hT hP hB hJ hE hG, h6 hL hR hT hP hB hJ hE hG⟩

theorem U10_10_approximation_plan (h7 : Gap7) (h8 : Gap8)
    (hL : I01.L10_3) (hP : S19.P10_6) (hJ : S19.L10_7)
    (hT : I01.U10_10_trunks) : I01.U10_10_approximation := by
  intro η hη ε hε
  have hh : 0 < η / 2 := half_pos hη
  obtain ⟨K, hK⟩ := h8 hL hP hJ hT (η / 2) hh ε hε
  obtain ⟨M, hM⟩ := h7 hL.1 hP hJ K (η / 2) hh
  refine ⟨K, M, ?_⟩
  filter_upwards [hK, hM] with n hn hm
  calc
    finiteLaw n (trunkApproximation n ε K M)ᶜ ≤
        finiteLaw n (coarseCount n K M)ᶜ + finiteLaw n (coarseCover n ε K)ᶜ :=
      approximation_failure_le n ε K M
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hm hn
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hh.le hh.le, add_halves]

end CriticalFK.P508
