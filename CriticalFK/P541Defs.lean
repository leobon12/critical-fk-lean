import CriticalFK.P541Repair
import CriticalFK.P703Tests

/-! P541: the objects of the route to the coordinates of Section 8 (pp. 144--150). The limits of the actual
charts are taken on the PLANE only; nothing is assumed about the source near the point at infinity. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.I01

/-- The two raw budgets of one sequence of charts, with constants on compact sets of the plane. -/
def PlaneBudgets (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) : Prop :=
  (∀ δ > 0, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop, c ≤ S16.imageEL (f n) (S16.sphericalAdvance δ)) ∧
  ∀ K : Set ℂ, IsCompact K → ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x r, 0 < r → Metric.closedBall x (2 * r) ⊆ K →
    ∀ᶠ n in atTop, c ≤ S16.imageEL (f n) (S16.planarRing x r (2 * r))

/-- G is the locally uniform limit of the charts on the plane, read in the target coordinate μ; the inverse charts
converge uniformly on the whole sphere. -/
structure PlaneLimit (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (μ : ST2.Sphere ≃ₜ ST2.Sphere) (G : ℂ → ℂ) : Prop where
  mobius : ST2.IsMobius μ
  cont : Continuous G
  inj : Function.Injective G
  unif : ∀ K : Set ℂ, IsCompact K →
    TendstoUniformlyOn (fun n z => μ (f n (pt z))) (fun z => (pt (G z) : ST2.Sphere)) atTop K
  inverse : ∃ h : C(ST2.Sphere, ST2.Sphere), TendstoUniformly (fun n => (f n).symm) h atTop

open Classical in
/-- `I01.affineInverse` as a homeomorphism: w ↦ (w - b) / a. -/
def gaugeHomeo (g : AffineGauge) : ST2.Sphere ≃ₜ ST2.Sphere :=
  if h : ∃ f : ST2.Sphere ≃ₜ ST2.Sphere, ∀ p, f p = ST2.fractional 1 (-g.2) 0 g.1 p
  then h.choose else Homeomorph.refl _

theorem affineInverse_eq (g : AffineGauge) (p : ST2.Sphere) : affineInverse g p = gaugeHomeo g p := by
  unfold affineInverse gaugeHomeo; split_ifs <;> rfl

theorem gaugeHomeo_apply {g : AffineGauge} (hg : g.1 ≠ 0) (p : ST2.Sphere) :
    gaugeHomeo g p = ST2.fractional 1 (-g.2) 0 g.1 p := by
  have h : ∃ f : ST2.Sphere ≃ₜ ST2.Sphere, ∀ p, f p = ST2.fractional 1 (-g.2) 0 g.1 p :=
    P10.exists_frac 1 (-g.2) 0 g.1 (by simpa using hg)
  rw [gaugeHomeo, dite_eq_left h]; exact h.choose_spec p

theorem gaugeHomeo_recentering {a : ℂ} (ha : a ≠ 0) (x w : ℂ) :
    gaugeHomeo (recentering a x) (pt w) = pt (x + a⁻¹ * w) := by
  rw [gaugeHomeo_apply (g := recentering a x) ha]
  change P10.frac 1 (- -(a * x)) 0 a (pt w) = _
  rw [P10.frac_pt, ite_eq_right (by simpa using ha)]
  refine congrArg pt ?_
  have e : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  rw [zero_mul, zero_add, div_eq_mul_inv]
  linear_combination x * e

/-- The upper profile of test q for one sequence of charts. -/
def upper (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, limsup (fun n => extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop

/-- The test number q lies between the rectangle of width 1/(m+1) and ratio N+2 in direction 1 at the origin, and
the wider one of ratio N+1; its support shrinks with m. -/
def IsCode (m N q : ℕ) : Prop :=
  testSupport q ⊆ Metric.closedBall 0 (((N : ℝ) + 3) / ((m : ℝ) + 1)) ∧
  (∀ (k : ℕ) (f : ST2.Sphere ≃ₜ ST2.Sphere),
    extremalLength (X := ST2.Sphere) roundArea (P703.testFamily f q k) ≤
      S16.imageEL f (S16.rectangleFamily 0 (1 / ((m : ℝ) + 1)) ((N : ℝ) + 2) 1)) ∧
  ∃ k : ℕ, ∀ f : ST2.Sphere ≃ₜ ST2.Sphere,
    S16.imageEL f (S16.rectangleFamily 0 (1 / ((m : ℝ) + 1) * (((N : ℝ) + 3 / 2) / ((N : ℝ) + 1)))
      ((N : ℝ) + 1) 1) ≤ extremalLength (X := ST2.Sphere) roundArea (P703.testFamily f q k)

open Classical in
/-- One chosen test for each size and ratio (`P541.isCode_code`). -/
def code (m N : ℕ) : ℕ := if h : ∃ q, IsCode m N q then h.choose else 0

/-- The reading of L8.2 which is used: the extremal length of thin small rectangles at the origin in direction 1,
divided by the ratio; first the size, then the ratio. -/
def reading (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) : ℝ≥0∞ :=
  limsup (fun N : ℕ => limsup (fun m => upper f (code m N)) atTop / ENNReal.ofReal ((N : ℝ) + 1)) atTop

end CriticalFK.P541
