import CriticalFK.S41DefsLaws

/-! S41, statements 1: packet Q3 of H05 (beads and chains, `κ → 4`), pages 36 to 39 of the paper (Lemma 4.4 and its proof) for the
weights 2 and `(κ+2)/2`. All identities are tests with `∫⁻`; every map has its own clause of measurability. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-- The two weights of beads which occur. -/
def BeadW (W : ℝ → ℝ) : Prop := W = (fun _ => 2) ∨ W = beadWeight

/-- **Q3, lengths of a bead** (p. 36). Both lengths of a shape are positive and finite with a moment of order `rate` (`rate < 4/κ`);
`D_W = ∫ dl D_W(l,·)` with the explicit `beadBy`, for each bank.
from: `MoT.S04C1H` (bank_fin, sample_ae), `MoT.S04C3`, `S04.U4_2_untilted_limit` (γ = 2), scaling of `S04.halfLength`. -/
def Q3_lengths : Prop := ∀ W, BeadW W → ∀ γ, Near γ → ∀ s : Side,
  (∀ᵐ ω ∂noise, 0 < len γ s (beadShape γ (W γ) ω) ∧ len γ s (beadShape γ (W γ) ω) < ⊤) ∧
  AEMeasurable (len γ s) (beadLaw γ (W γ)) ∧
  ∫⁻ ω, len γ s (beadShape γ (W γ) ω) ^ rate γ (W γ) ∂noise < ⊤ ∧
  AEMeasurable (fun p : Noise × ℝ => setLen γ s p.2 (beadShape γ (W γ) p.1)) (noise.prod (volume.restrict (Ioi 0))) ∧
  (∀ l, 0 < l → AEMeasurable (fun ω => setLen γ s l (beadShape γ (W γ) ω)) noise ∧
    IsFiniteMeasure (beadBy γ (W γ) s l) ∧ beadBy γ (W γ) s l ≠ 0 ∧
    ∀ᵐ h ∂beadBy γ (W γ) s l, len γ s h = ENNReal.ofReal l ∧ 0 < len γ s.opp h ∧ len γ s.opp h < ⊤) ∧
  ∀ F : HField → ℝ≥0∞, Measurable F →
    ∫⁻ h, F h ∂beadLaw γ (W γ) = ∫⁻ l in Ioi 0, ∫⁻ h, F h ∂beadBy γ (W γ) s l

/-- **Q3, densities of the two lengths.** Honest density, positive and finite a.e. on the quadrant, homogeneous of degree `-2 - rate`
(-2 for `D_2`, -5/2 for `D_3`), symmetric; a measurable version of `D_W(a,b)` exists.
from: Q3_lengths, Q3_reflect; the ratio of the lengths has a density by a shift of the lateral field (Cameron-Martin);
disintegration in the standard Borel space `HField` (`LQGMetric.standardBorelSpace_distOn`). -/
def Q3_density : Prop := ∀ W, BeadW W → ∀ γ, Near γ →
  (beadLaw γ (W γ)).map (sideLens γ) = (volume.restrict quadrant).withDensity (beadDensity γ (W γ)) ∧
  (∀ᵐ p ∂volume.restrict quadrant, 0 < beadDensity γ (W γ) p ∧ beadDensity γ (W γ) p < ⊤ ∧
    beadDensity γ (W γ) p.swap = beadDensity γ (W γ) p) ∧
  (∀ t : ℝ, 0 < t → ∀ᵐ p ∂volume.restrict quadrant,
    beadDensity γ (W γ) (t * p.1, t * p.2) = ENNReal.ofReal (t ^ (-2 - rate γ (W γ))) * beadDensity γ (W γ) p) ∧
  IsLengthKernel (beadLaw γ (W γ)) (sideLens γ) (beadAt γ (W γ))

/-- **Q3, `D_2` is the critical disk of S04, S05 with two marks** (p. 34, (4.1)): `|D_2(a,b)| = (a+b)^{-2}`, constant 1, and
`D_2(a,b)` is this number times `S05.J 2 (b,a)` (first length of S05 = positive ray = right bank).
from: `S04.U4_1_marking` at γ = 2 (limit `S04.L4_4_joint`, `L4_4_labels`), `S04.U4_1_strip_law`; `Q3_lengths` with `rate 2 2 = 0`. -/
def Q3_disk : Prop :=
  (beadDensity 2 2 =ᵐ[volume.restrict quadrant] fun p => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ))) ∧
  (∀ F : Bead 2 → ℝ≥0∞, Measurable F → ∫⁻ h, F (Bead.of 2 h) ∂D2 =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ h, F (Bead.of 2 h) ∂S04.diskHalfLaw 2 l) ∧
  (∀ p ∈ quadrant, AEMeasurable (markedField 2) (S05.J 2 (p.2, p.1))) ∧
  ∀ F : Bead 2 → ℝ≥0∞, Measurable F → ∫⁻ h, F (Bead.of 2 h) ∂D2 =
    ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * ∫⁻ d, F (Bead.of 2 (markedField 2 d)) ∂S05.J 2 (p.2, p.1)

/-- **Q3, reflections of beads.** `turnField` exchanges the marks and the banks, `mirrorField` the banks.
from: `MoT.S04C1A` (flip_rad, swap_law, law_bead), symmetry of the lateral field. -/
def Q3_reflect : Prop := ∀ W, BeadW W → ∀ γ, Near γ → ∀ R : HField → HField, R = turnField γ ∨ R = mirrorField →
  AEMeasurable R (beadLaw γ (W γ)) ∧ (∀ᵐ h ∂beadLaw γ (W γ), ∀ s, len γ s (R h) = len γ s.opp h) ∧
  ∀ F : Bead γ → ℝ≥0∞, Measurable F → ∫⁻ h, F (Bead.of γ (R h)) ∂beadLaw γ (W γ) = ∫⁻ h, F (Bead.of γ h) ∂beadLaw γ (W γ)

/-- **Q3, reflections of chains**; `turnField` reverses the order of the beads.
from: Q3_reflect, `MoT.SrfPoisson` (image of a Poisson sequence; reversal of the labels on `(0,1]`). -/
def Q3_reflect_chain : Prop := ∀ γ, Near γ → ∀ s : Side, ∀ T : ℝ, 0 < T → ∀ F : Chain (Bead γ) → ℝ≥0∞, Measurable F →
  let w := chainWeight γ
  ∫⁻ r, F (plainBeads γ (r.map mirrorField)) ∂chainBy γ w s T = ∫⁻ r, F (plainBeads γ r) ∂chainBy γ w s.opp T ∧
  ∫⁻ r, F (plainBeads γ (revChain (r.map (turnField γ)))) ∂chainBy γ w s T = ∫⁻ r, F (plainBeads γ r) ∂chainBy γ w s.opp T

/-- **Q3, canonical chart**: the same field for all charts of one surface, a measurable function, a chart of the surface; the state
in S04's space determines the surface.
from: Q3_lengths (no atoms, full support of the boundary measure), covariance of `S04.halfLength` under dilations. -/
def Q3_chart : Prop := ∀ W, BeadW W → ∀ γ, Near γ →
  AEMeasurable (canon γ) (beadLaw γ (W γ)) ∧ AEMeasurable (state γ) (beadLaw γ (W γ)) ∧
  ∀ᵐ h ∂beadLaw γ (W γ), Bead.of γ (canon γ h) = Bead.of γ h ∧ chg γ hWin Complex.log (state γ h).1 = canon γ h ∧
    ∀ a : ℝ, 0 < a → canon γ (chg γ hWin (mulChart a) h) = canon γ h

/-- **Q3, comparison with weight 2** on the half annulus `e^{-M} < |z| < e^M`: absolutely continuous, and the density has all moments,
uniformly in γ. (H05 says "bounded"; the density is `sinh(cR)/(cR)·e^{..}` in the radial part `R`, not bounded.) So everything
which holds a.e. or in probability for the disk (`S06.E4_1`, `S06.L4_9`) holds for these beads away from the marks.
from: `hat` as a process conditioned to stay below 0, Girsanov; tails `S04.U4_2_radial_tail`. -/
def Q3_compare : Prop := ∀ M : ℝ, 0 < M → ∀ q : ℝ, 1 ≤ q → ∃ C γ₀ : ℝ, γ₀ < 2 ∧ ∀ γ, γ₀ < γ → Near γ →
  let V := win {z : ℂ | 0 < z.im ∧ Real.exp (-M) < ‖z‖ ∧ ‖z‖ < Real.exp M}
  let μ := noise.map fun ω => restrictField V (beadShape γ 2 ω)
  let ν := noise.map fun ω => restrictField V (beadShape γ (beadWeight γ) ω)
  μ univ = 1 ∧ ∃ f : Fld V → ℝ≥0∞, Measurable f ∧ ν = μ.withDensity f ∧ ∫⁻ h, f h ^ q ∂μ ≤ ENNReal.ofReal C ∧
    ∃ g : Fld V → ℝ≥0∞, Measurable g ∧ μ = ν.withDensity g

/-- **Q3, limit of one bead** (Lemma 4.4 for these beads): field, area, boundary measure and both lengths converge in law, with the
total masses, when the length of one bank is prescribed; sequences with `γ_n = 2` are allowed (continuity in the length).
from: `S04.L4_1`, `S04.U4_2_untilted_limit`, `S04.U4_2_vanishing_tilt`, `S04.L4_4_joint` (weight 2); for weight `(κ+2)/2` the same
proof with Q3_compare and `S04.U4_2_radial_tail`; Q3_chart. -/
def Q3_limit : Prop := ∀ W, BeadW W →
  (∃ C γ₀ : ℝ, γ₀ < 2 ∧ ∀ γ, γ₀ < γ → Near γ → ∀ s, ∫⁻ ω, len γ s (beadShape γ (W γ) ω) ^ (3 / 4 : ℝ) ∂noise ≤ ENNReal.ofReal C) ∧
  ∀ γ : ℕ → ℝ, (∀ n, Near (γ n)) → Tendsto γ atTop (𝓝 2) → ∀ (s : Side) (l : ℕ → ℝ) (l₀ : ℝ), 0 < l₀ → Tendsto l atTop (𝓝 l₀) →
    ∀ f : S04.DiskState × (ℝ × ℝ) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun n => ∫ h, f (state (γ n) h, sideLens (γ n) h) ∂beadBy (γ n) (W (γ n)) s (l n)) atTop
        (𝓝 (∫ h, f (state 2 h, sideLens 2 h) ∂beadBy 2 (W 2) s l₀))

/-- **Q3, chains**: `D_w = ∫ dT D_w(·,T)` with the explicit `chainBy` (scaling by the stable index `rate γ (beadWeight γ) = 2/κ`);
lengths finite, infinitely many beads; honest density of the two lengths, degree `rate - 2` (-3/2 at κ = 4); below 4 the infinite
chain is `MoT.thinRaw`.
from: Q3_lengths, Q3_density, `MoT.S04C2B.n4_C2b`, `MoT.thinRaw_eq_disk`, `diskField_eq`. -/
def Q3_chain : Prop := ∀ γ, Near γ →
  let w := chainWeight γ
  (∀ᵐ r ∂chainUpTo γ w, Seen γ r ∧ ∀ s, 0 < chainLen γ s r) ∧
  (∀ᵐ r ∂chainLaw γ w, ∀ u : ℝ, 0 < u → {n | (upTo u r n).isSome}.Infinite) ∧
  (∀ (s : Side) (T : ℝ), 0 < T → IsFiniteMeasure (chainBy γ w s T) ∧ chainBy γ w s T ≠ 0 ∧
    ∀ᵐ r ∂chainBy γ w s T, Seen γ r ∧ chainLen γ s r = ENNReal.ofReal T) ∧
  (∀ (s : Side) (F : Chain (Bead γ) → ℝ≥0∞), Measurable F → ∫⁻ r, F (plainBeads γ r) ∂chainUpTo γ w =
    ∫⁻ T in Ioi 0, ∫⁻ r, F (plainBeads γ r) ∂chainBy γ w s T) ∧
  (chainUpTo γ w).map (chainLens γ) = (volume.restrict quadrant).withDensity (chainDensity γ w) ∧
  (∀ᵐ p ∂volume.restrict quadrant, 0 < chainDensity γ w p ∧ chainDensity γ w p < ⊤ ∧
    chainDensity γ w p.swap = chainDensity γ w p) ∧
  (∀ t : ℝ, 0 < t → ∀ᵐ p ∂volume.restrict quadrant,
    chainDensity γ w (t * p.1, t * p.2) = ENNReal.ofReal (t ^ (rate γ (beadWeight γ) - 2)) * chainDensity γ w p) ∧
  (∃ K, IsLengthKernel (chainUpTo γ w) (chainLens γ) K) ∧
  (γ < 2 → ∀ W ∈ ({w, 2 * w} : Set ℝ), (chainLaw γ W).map (plainBeads γ) = (thinRaw γ W).map (plainBeads γ))

/-- **Q3, limit of a chain** with prescribed length of one bank, together with the length of the other bank.
from: Q3_limit (beads larger than `cut`: convergence of the intensities), Q3_lengths; the small beads are small uniformly in γ
(index `2/κ` bounded away from 1). -/
def Q3_chain_limit : Prop :=
  (∀ γ, Near γ → ∀ (s t : Side) (g : BeadTest) (T : ℝ), 0 < T →
    AEStronglyMeasurable (laplace γ t g) (chainBy γ (chainWeight γ) s T)) ∧
  ∀ γ : ℕ → ℝ, (∀ n, Near (γ n)) → Tendsto γ atTop (𝓝 2) → ∀ (s t : Side) (T : ℕ → ℝ) (T₀ : ℝ), 0 < T₀ → Tendsto T atTop (𝓝 T₀) →
    ∀ (g : BeadTest) (f : ℝ → ℝ), Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun n => ∫ r, f (chainLen (γ n) s.opp r).toReal * laplace (γ n) t g r ∂chainBy (γ n) (chainWeight (γ n)) s (T n))
        atTop (𝓝 (∫ r, f (chainLen 2 s.opp r).toReal * laplace 2 t g r ∂chainBy 2 1 s T₀))

/-- **Q3, the tests determine the law of a pair of chains.**
from: Laplace functionals of point processes on `ℝ × S04.DiskState` (multiplicative class: `laplace g · laplace g' = laplace (g+g')`);
under `Seen` the beads are ordered by their starting points. -/
def Q3_laplace_unique : Prop := ∀ γ, Near γ → ∀ (s t : Side) (μ ν : Measure (RawChain HField × RawChain HField)),
  IsFiniteMeasure μ → IsFiniteMeasure ν → (∀ ρ ∈ ({μ, ν} : Set (Measure _)), (∀ᵐ r ∂ρ, Seen γ r.1 ∧ Seen γ r.2) ∧
    ∀ g : BeadTest, AEMeasurable (fun r => laplace γ s g r.1) ρ ∧ AEMeasurable (fun r => laplace γ t g r.2) ρ) →
  (∀ g g' : BeadTest, ∫ r, laplace γ s g r.1 * laplace γ t g' r.2 ∂μ = ∫ r, laplace γ s g r.1 * laplace γ t g' r.2 ∂ν) →
  ∀ F : Chain (Bead γ) × Chain (Bead γ) → ℝ≥0∞, Measurable F →
    ∫⁻ r, F (plainBeads γ r.1, plainBeads γ r.2) ∂μ = ∫⁻ r, F (plainBeads γ r.1, plainBeads γ r.2) ∂ν

/-- **Q3, the exponent `Φ` of the lengths** (input of Q10): `Φ(α,β) = ∫ (1 - e^{-αL-βR}) dD_3`, `∫ e^{-αL-βR} dD_1 = 1/Φ`.
from: Q3_lengths, Q3_density, Q3_chain, Campbell's formula (`MoT.SrfPoisson`). -/
def Q3_exponent : Prop := ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β → ∃ Φ : ℝ, 0 < Φ ∧
  let e := fun p : ℝ × ℝ => Real.exp (-(α * p.1 + β * p.2))
  ∫⁻ h, ENNReal.ofReal (1 - e (sideLens 2 h)) ∂D3 = ENNReal.ofReal Φ ∧
  ∫⁻ r, ENNReal.ofReal (e (chainLens 2 r)) ∂D1 = ENNReal.ofReal Φ⁻¹ ∧
  ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ENNReal.ofReal (1 - e (a, b)) * n3 a b = ENNReal.ofReal Φ ∧
  ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ENNReal.ofReal (e (a, b)) * n1 a b = ENNReal.ofReal Φ⁻¹

end CriticalFK.S41
