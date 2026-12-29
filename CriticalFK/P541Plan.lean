import CriticalFK.P541Close
import CriticalFK.P541Affine
import CriticalFK.P541Code
import CriticalFK.P541Dens
import CriticalFK.P541Rect
import CriticalFK.P541Trans
import CriticalFK.I01StatementsConformalBridge
import CriticalFK.I01StatementsChartReadouts

/-! P541: pieces of the first plan for `ExactDensityBudgets`, `L8_2_rectangles`, `ExactConformalInput`: convergence of the exact
charts to the prescribed normalization from budgets on compact sets of the plane and from L8.2 under similarities. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.I01

/-- The budgets of the exact charts on compact sets of the plane (pp. 147--148). For each natural R take the constants
of `C8_4b` for `exactChartReaders x R`; almost surely all of them hold. Clause 1 is `C8_4a` (R = 1), after a comparison
of the two metrics of the sphere (`IGBlueprint.Lib.CurveBorel.sdist_le_dist`, `dist_le_sdist`, `P703.EL_metric`).
Clause 2: K lies in a ball of radius R - 1; every crossing of the ring (x, r, 2r) meets a circle |w - x| = ρ, where ρ in
(1.4 r, 1.6 r) is chosen so that the circle keeps the distance r/40 from 0 and from 1. Cover this circle by a FIXED number k of rings
(w_i, εr, 2εr) with 4ε < 1/40, all `Allowed` (`P542.Allowed`); the crossing goes through one of them, so c = c(R)/k
(finite union). The rings of `C8_4b` avoid 0 and 1, therefore the shift of ρ.
Tools: `P542.c84b_iff`, `ringFam`, `ringFam_of`, `of_ringFam`, `crossing_sub`, `extremalLength_biUnion`
(P542Geom, P542Cover, P542Repair), `P30.comparison'`. -/
def Gap1 : Prop := I01.U8_5_volume → ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
  (∀ n, 0 < T n) → IsEarlySpatialExtraction x T → ∀ᵐ ω ∂x.law, PlaneBudgets (x.coordinate ω)

/-- Limits on the plane (pp. 148--149); no claim about the source near infinity. (1) The inverse charts are asymptotically
equicontinuous: `P350.inverse_equicontinuous`, whose proof uses only the first clause of `RingBudgets` (copy it).
(2) `P350.exists_uniform_subseq` gives s and h: C(S,S) with (f (s n))⁻¹ → h uniformly; h is onto (`surjective_of_uniform`).
(3) The fibre of h over pt z is one point for every z in ℂ: `P350.inverse_limit_injective` with x = pt z and the
rings around z itself (`exists_avoiding`, `Opp`, `exists_separating`); clause 2 of `PlaneBudgets` is enough.
(4) So h has an inverse g on ℂ, continuous since S is compact, and f (s n) (pt z) → g z locally uniformly: a limit point y of
f (s n) (pt z_n), z_n → z, has h y = pt z. (5) g(ℂ) is not S (ℂ is not compact); take μ Möbius with μ p = pole for
a missed point p (inverse of `P541.exists_mobius_pole`), G = val ∘ μ ∘ g. -/
def Gap2 : Prop := ∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (a : ℕ → Fin 3 → ST2.Sphere) (b : Fin 3 → ST2.Sphere),
  PlaneBudgets f → Function.Injective b → (∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) →
  (∀ n i, f n (a n i) = ST2.standardMarks i) →
  ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ μ G, PlaneLimit (fun n => f (s n)) μ G

/-- The metric criterion for the limit on the plane (p. 149). Put F n = (f n).trans μ; its ring readings are bounded below on
compacts (`P541.PlaneBudgets.rings_trans`). On a closed ball F n avoids the pole for large n and planarVersion (F n) → G uniformly
(as `P351.planar_uniform`, with a limit on the ball only). `P351.quarter_one` passes to the limit (as `P351.quarter_limit`): on each
ball G has a quarter bound with one constant. G restricted to a ball is an `OpenPartialHomeomorph` (injective and continuous on the
plane: invariance of domain, see the chart in P29SphereChart for the pattern); `P29.quarter_bound`, `P29.metric_criterion` give
the differentiability and |det| > 0 almost everywhere, `P29.weak_derivative_of_quarter_bound` the partial integration (every
test lives in one ball). Sign: μ is positive (`P495.mobius_positive`), F n turns small circles positively
(`P29.positiveOrientation_localTurn`), so does G (`P351.localTurn_limit` on a disc), then `P29.determinant_nonneg_of_localTurn`. -/
def Gap3 : Prop := ∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (μ : ST2.Sphere ≃ₜ ST2.Sphere) (G : ℂ → ℂ),
  PlaneBudgets f → (∀ n, S16.PositiveOrientation (f n)) → PlaneLimit f μ G →
  WeakPartials G ∧ ∀ᵐ z, DifferentiableAt ℝ G z ∧ 0 < (S16.differentialMatrix (fderiv ℝ G z)).det

/-- The chosen reading at a point of differentiability (p. 149). (1) If PlaneLimit holds along s, the reading of any rectangle of
the plane converges along s to the extremal length of its picture under G: `P703.imageEL_pic`, `P703.tendsto_through` for
μ⁻¹ ∘ pt ∘ G ∘ zeta, and `P541.EL_mobius` for μ⁻¹. (2) It converges along the WHOLE sequence: two limits read the same,
as in `P703.limit_le` and `rectangles_converge` (squeeze by `P703.exists_test` and the convergent tests).
(3) Rectangles at 0 in direction 1 for f n ∘ gaugeHomeo are rectangles at z in direction v of the same size
(`P541.gaugeHomeo_recentering`). `P541.isCode_code` puts `upper` between the rectangle of ratio N+2 and size 1/(m+1) and the one of
ratio N+1 and size at most 2/(m+1). (4) m → ∞: `P30.tendsto_small` gives `S16.linearRectangleEL A (N+2) v` and `.. (N+1) v`;
N → ∞: `P30.linear_limit`, and (N+2)/(N+1) → 1. -/
def Gap4 : Prop := ∀ (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere),
  (∀ q k, ∃ c, Tendsto (fun n =>
    extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop (𝓝 c)) →
  (∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ μ G, PlaneLimit (fun n => f (r (s n))) μ G) →
  ∀ (s : ℕ → ℕ) (μ : ST2.Sphere ≃ₜ ST2.Sphere) (G : ℂ → ℂ), StrictMono s → PlaneLimit (fun n => f (s n)) μ G →
  ∀ (z : ℂ) (A : ℂ →L[ℝ] ℂ), HasFDerivAt G A z → (S16.differentialMatrix A).det ≠ 0 →
  ∀ v : ℂ, ‖v‖ = 1 → reading (fun n => (gaugeHomeo (recentering v⁻¹ z)).trans (f n)) =
    ENNReal.ofReal (‖A v‖ ^ 2 / |(S16.differentialMatrix A).det|)

/-- With the repaired array (`P541.germArray`) every value is a Borel function of the sample. The set Hom of the
charts which are homeomorphisms is Borel in C(S,S): injective by `P335.measurableSet_exists_sigma` as in
`P515.measurableSet_injective_sphere`, onto is closed. On Hom the inversion is continuous (`P350.uniform_symm`), and the accepted
curves of a test form an open set (P502ObservationTopology, line 17), so
{(a, γ) | a⁻¹ ∘ γ accepted} is open in Hom × Curve and `P571.upperSemicontinuous_extremalLength` applies
(density: `P30.exists_density_round`, metric: `P703.EL_metric`). Off Hom the family is empty and the value is constant. -/
def Gap5 : Prop := ∀ (M : Type) [MeasurableSpace M] (j q k : ℕ),
  Measurable fun s : GermSample M => (germArray (fun _ => 1) s).value j q k

/-- The germ input (pp. 144--145). Φ s = ((1 + ρ s)⁻¹).toReal, where ρ is `reading` written with the upper profiles (index 2 q + 1) of
`P541.germDataOf (exactGermLaw x) (fun _ => 1)`. Φ is bounded; Borel by Gap5; measurable for `localProfileSigma 0 n` for every n, because the
support of `code m N` lies in the ball of radius (N+3)/(m+1) (`P541.isCode_code`) and the limsup over m forgets finitely many m.
Apply the second half of `L8_2_similarity_repaired`; ((1 + ρ)⁻¹).toReal determines ρ. Exchange "a.e. z, a.e. s" by Fubini
(`P555.GaugeMeasurable_of`: joint measurability of regauge). Pass from exactGermLaw x (a `bind`) to x.law: the event depends
on ω only; measurability and mass one of the kernel as in P555Laws, from `HasFieldCompanion`. On the sample of ω the chart j is x.coordinate ω j
and after `regauge` it is (gaugeHomeo g).trans (x.coordinate ω j) (`P541.affineInverse_eq`), so ρ is `reading`. -/
def Gap6 : Prop := Gap5 → L8_2_similarity_repaired →
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), (∀ n, 0 < T n) →
    IsEarlySpatialExtraction x T → ∃ c : ℝ≥0∞, ∀ a : ℂ, a ≠ 0 → ∀ᵐ ω ∂x.law, ∀ᵐ z ∂(volume : Measure ℂ),
      reading (fun n => (gaugeHomeo (recentering a z)).trans (x.coordinate ω n)) = c

theorem PlaneBudgets.sub {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} (h : PlaneBudgets f) {r : ℕ → ℕ} (hr : StrictMono r) :
    PlaneBudgets fun n => f (r n) := by
  refine ⟨fun δ hδ => ?_, fun K hK => ?_⟩
  · obtain ⟨c, hc, h1⟩ := h.1 δ hδ
    exact ⟨c, hc, hr.tendsto_atTop.eventually h1⟩
  · obtain ⟨c, hc, h1⟩ := h.2 K hK
    exact ⟨c, hc, fun x s hs hx => hr.tendsto_atTop.eventually (h1 x s hs hx)⟩

theorem tests_converge {Ω : Type} [MeasurableSpace Ω] {x : I01.SpatialData Ω} {T : ℕ → ℝ}
    (hx : I01.IsEarlySpatialExtraction x T) : ∀ᵐ ω ∂x.law, ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (x.coordinate ω n) q k))
        atTop (𝓝 c) := by
  filter_upwards [hx.2.2.1.2.2] with ω hω q k
  exact ⟨_, (hω q k).1⟩

/-! L8.2 is no longer stated for the maps of area
one; their charts converge by `P556.exact_converge` (round readings from the unit companion), without Gap1 to Gap6. The gaps stay
here because other files use their proofs (P1441 to P1445). -/

end CriticalFK.P541
