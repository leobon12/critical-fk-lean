import CriticalFK.P1012Plan
import IGBlueprint.Lib.N25_5BankProbe

/-! Countable tests identify a harmonic mean on one sample-space event. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1074
open S10 P801 Lib.N25_5BankProbe

def probe (U : Window) (i n : ℕ) : Test U :=
  if hB : Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points U then
    meanTest (rationalPoint i) (by positivity) hB
  else 0

theorem probe_support {U : Window} (i n : ℕ)
    (hB : Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points U) :
    tsupport (probe U i n) ⊆ Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) := by
  rw [probe, dite_eq_left hB]
  exact tsupport_meanTest _ _ _

theorem probe_reads {U W : Window} (hWU : W ≤ U) {v : ℂ → ℝ}
    (hv : Harmonic (points W) v) (i n : ℕ)
    (hB : Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points W) :
    (∫ z, v z * probe U i n z) = v (rationalPoint i) := by
  have hBU : Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points U :=
    hB.trans hWU
  rw [probe, dite_eq_left hBU]
  exact integral_meanTest (V := W) hv (rationalPoint i) (by positivity) hB

theorem probe_mass {U : Window} (i n : ℕ)
    (hB : Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points U) :
    (∫ z, probe U i n z) = 1 := by
  have hc : Harmonic (points U) (fun _ => (1 : ℝ)) := fun z _ => by
    exact InnerProductSpace.harmonicAt_const (E := ℂ) (c := (1 : ℝ))
  simpa only [one_mul] using probe_reads le_rfl hc i n hB

theorem harmonic_eq_of_probes {U W : Window} (hWU : W ≤ U)
    {g : Fld U} {v : ℂ → ℝ} {b : ℝ} (hv : Harmonic (points W) v)
    (hrep : ∀ φ : Test U, tsupport φ ⊆ points W → g φ = ∫ z, v z * φ z)
    (he : ∀ i n, tsupport (probe U i n) ⊆ points W →
      g (probe U i n) = b * ∫ z, probe U i n z) :
    ∀ z ∈ points W, v z = b := by
  have hr : ∀ i, rationalPoint i ∈ points W → v (rationalPoint i) = b := by
    intro i hi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 W.isOpen _ hi
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hB : Metric.closedBall (rationalPoint i) (1 / (n + 1 : ℝ)) ⊆ points W :=
      (Metric.closedBall_subset_ball hn).trans hball
    have hs := (probe_support i n (hB.trans hWU)).trans hB
    rw [← probe_reads hWU hv i n hB, ← hrep _ hs, he i n hs,
      probe_mass i n (hB.trans hWU), mul_one]
  intro z hz
  by_contra hne
  have hc : ContinuousAt v z := (hv z hz).1.continuousAt
  have hn : ∀ᶠ w in 𝓝 z, v w ≠ b ∧ w ∈ points W :=
    (hc.eventually (isOpen_compl_singleton.mem_nhds hne)).and (W.isOpen.mem_nhds hz)
  obtain ⟨r, hrpos, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hrpos⟩
  exact (hball _ hi).1 (hr i (hball _ hi).2)

/-- No measurability of the indexed representatives, or of their indexing
types, is needed: only countably many almost-sure test equalities are used. -/
theorem ae_pointwise_of_tested {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {W : Ω → Window} {g : Ω → Fld U} {v : Ω → ℂ → ℝ}
    {A : Ω → Type} {H : (ω : Ω) → A ω → Prop} {b : (ω : Ω) → A ω → ℝ}
    (hr : ∀ᵐ ω ∂P, ∀ a : A ω, H ω a →
      W ω ≤ U ∧ Harmonic (points (W ω)) (v ω) ∧
        ∀ φ : Test U, tsupport φ ⊆ points (W ω) → g ω φ = ∫ z, v ω z * φ z)
    (he : ∀ φ : Test U, ∀ᵐ ω ∂P, ∀ a : A ω, H ω a →
      tsupport φ ⊆ points (W ω) → g ω φ = b ω a * ∫ z, φ z) :
    ∀ᵐ ω ∂P, ∀ a : A ω, H ω a → ∀ z ∈ points (W ω), v ω z = b ω a := by
  have ht := ae_all_iff.2 fun i => ae_all_iff.2 fun n => he (probe U i n)
  filter_upwards [hr, ht] with ω hr ht a ha
  exact harmonic_eq_of_probes (hr a ha).1 (hr a ha).2.1 (hr a ha).2.2
    (fun i n hs => ht i n a ha hs)

end CriticalFK.P1074
