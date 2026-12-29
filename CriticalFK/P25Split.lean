import CriticalFK.P25Push
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N8_2From73

/-! P25, existence: the splitting of a cell by one level line, as abstract data, and its properties. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open QuantumZipper (zeroGFFTestCov)
open MoT.S13S2 (spot slot dom_eq_of_mem slot_inj measurableSet_slot)
open scoped ENNReal ContDiff Classical
namespace CriticalFK.P25

instance : Countable Side := N8_2From73.countable_side

/-- The index of a child: its side and its place in the list. -/
abbrev Ix := Side × ℕ

/-- A random splitting of the half-plane into cells with two boundary values each. -/
structure Spl where
  law : Measure Curve
  ok : Ix → Set Curve
  kid : Ix → Curve → SphereMap
  lr : Ix → ℝ × ℝ
  M : Curve → ℂ → ℝ

/-- The union of the cells. -/
def Spl.reg (S : Spl) (c : Curve) : Set ℂ := ⋃ i, ⋃ _ : c ∈ S.ok i, V (S.kid i c)

/-- The properties of a splitting of the half-plane with the boundary values `x`. -/
structure Spl.Ok (S : Spl) (x : ℝ × ℝ) (B : ℝ) : Prop where
  prob : IsProbabilityMeasure S.law
  mok : ∀ i, MeasurableSet (S.ok i)
  mkid : ∀ i z, Measurable fun c => S.kid i c (pt z)
  gd : ∀ i c, Gd (S.kid i c)
  disj : ∀ c i j, i ≠ j → c ∈ S.ok i → c ∈ S.ok j → Disjoint (V (S.kid i c)) (V (S.kid j c))
  hit : ∀ z ∈ H, ∀ᵐ c ∂S.law, z ∈ S.reg c
  bd : ∀ i, |(S.lr i).1| ≤ B ∧ |(S.lr i).2| ≤ B
  bx : |x.1| ≤ B ∧ |x.2| ≤ B
  mM : ∀ c, Measurable (S.M c)
  val : ∀ᵐ c ∂S.law, ∀ i, c ∈ S.ok i → ∀ z ∈ H,
    S.M c (localCoord (S.kid i c) z) = two (S.lr i).1 (S.lr i).2 z
  id : ∀ Φ : HTest, AEStronglyMeasurable (fun c => gc (S.reg c) (S.M c) Φ) S.law ∧
    ∫ c, gc (S.reg c) (S.M c) Φ ∂S.law = gc H (two x.1 x.2) Φ

theorem gd_chart {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    Gd p.chart ∧ V p.chart = points p.dom := by
  have hS := hp.2.2.2.2.1
  have hU := hS.1.1.1
  have hdom : points p.dom ⊆ H := by
    obtain ⟨z, -, e⟩ := hp.2.2.2.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hmaps : MapsTo p.chart half half := fun x hx => by
    obtain ⟨w, hw, e⟩ := hU.2.2.1.mapsTo hx
    exact ⟨w, hdom hw, e⟩
  refine ⟨⟨hS.1.1.2, hS.2, hmaps, fun z hz => ?_⟩, ?_⟩
  · refine (hU.2.2.2.2 z ⟨z, hz, rfl⟩ fun h => ?_).differentiableWithinAt
    obtain ⟨w, -, e⟩ := hmaps ⟨z, hz, rfl⟩
    rw [h] at e; exact OnePoint.coe_ne_infty w e
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, e⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
      have : localCoord p.chart z = w := congrArg value e.symm
      rw [this]; exact hw
    · intro hw
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hU.2.2.1.surjOn ⟨w, hw, rfl⟩
      exact ⟨z, hz, congrArg value e⟩

/-- An affine change of the mean. -/
theorem gc_affine {D : Opens ℂ} (hDH : (D : Set ℂ) ⊆ H) (hnull : ∀ᵐ z, z ∈ H → z ∈ D) {m : ℂ → ℝ}
    (hm : Measurable m) {C : ℝ} (hC : ∀ z ∈ D, |m z| ≤ C) (s : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (Φ : HTest) : gc D (fun z => s + σ * m z) Φ =
      Complex.exp (Complex.I * ((s * ∫ z, Φ z : ℝ) : ℂ)) * gCF D m (σ • Φ) := by
  have hΦ0 : ∀ z, z ∉ H → Φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (Φ.tsupport_subset h)
  have hfull : ∀ f : ℂ → ℝ, ∫ z in (D : Set ℂ), f z * Φ z = ∫ z, f z * Φ z := fun f => by
    rw [← integral_indicator D.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hnull] with z hz
    by_cases hzD : z ∈ (D : Set ℂ)
    · rw [indicator_of_mem hzD]
    · rw [indicator_of_notMem hzD, hΦ0 z fun h => hzD (hz h), mul_zero]
  have hΦi : Integrable (Φ : ℂ → ℝ) := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have hmi : IntegrableOn (fun z => m z * Φ z) D := by
    refine Integrable.mono' (g := fun z => C * |Φ z|) (hΦi.abs.const_mul C).integrableOn
      (hm.mul Φ.continuous.measurable).aestronglyMeasurable ?_
    refine (ae_restrict_iff' D.isOpen.measurableSet).2 (ae_of_all _ fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC z hz) (abs_nonneg _)
  have hG : zeroGFFTestCov D (σ • Φ : HTest) (σ • Φ : HTest) = zeroGFFTestCov D Φ Φ := by
    have h1 := InteractingSLE.Coupling.zeroGFFTestCov_sum_smul (D := D) hDH (ι := Unit)
      (fun _ => σ) (fun _ => Φ)
    simp only [Finset.univ_unique, Finset.sum_singleton, dotProduct, Matrix.mulVec,
      Matrix.of_apply] at h1
    rw [h1]
    rcases hσ with rfl | rfl <;> ring
  have hI : ∫ z in (D : Set ℂ), (s + σ * m z) * Φ z = s * (∫ z, Φ z) + ∫ z, m z * (σ • Φ : HTest) z := by
    have e : ∀ z, (s + σ * m z) * Φ z = s * Φ z + σ * (m z * Φ z) := fun z => by ring
    simp_rw [e]
    rw [integral_add (hΦi.const_mul s).integrableOn (hmi.const_mul σ), integral_const_mul,
      integral_const_mul, hfull m]
    congr 1
    · have := hfull (fun _ => 1)
      simp only [one_mul] at this
      rw [this]
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show σ * (m z * Φ z) = m z * (σ * Φ z)
      ring
  unfold gc gCF
  rw [hI, hG, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end CriticalFK.P25
