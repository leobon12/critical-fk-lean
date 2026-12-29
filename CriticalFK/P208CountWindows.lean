import CriticalFK.P208CountConstant
import CriticalFK.P209Window

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open P202 P209

/-- Every compact part of an open domain is eventually covered by its
increasing finite rational-ball exhaustion. -/
theorem rational_exhaustion_eventually (W : Window) {S : Set ℂ}
    (hS : IsCompact S) (hSW : S ⊆ points W) :
    ∀ᶠ n in atTop, S ⊆ points (fb (wq W n)) := by
  have hm : Monotone (fun n => points (fb (wq W n))) :=
    fun _ _ h => fb_mono (wq_mono W h)
  obtain ⟨N, hN⟩ := hS.elim_directed_cover
    (fun n => points (fb (wq W n))) (fun _ => (fb _).isOpen)
    (by change S ⊆ ⋃ i, (fb (wq W i) : Set ℂ); rwa [iUnion_wq]) hm.directed_le
  exact (eventually_ge_atTop N).mono fun n hn => hN.trans (hm hn)

/-- A nonempty open set admits a nonempty rational-ball exhaustion after
discarding a finite initial segment. Each closed-ball union stays inside. -/
theorem nonempty_rational_exhaustion {W : Window} (hne : (points W).Nonempty) :
    ∃ N : ℕ,
      (∀ n, (points (fb (wq W (n + N)))).Nonempty) ∧
      ∀ S : Set ℂ, IsCompact S → S ⊆ points W →
        ∀ᶠ n in atTop, S ⊆ points (fb (wq W (n + N))) := by
  obtain ⟨z, hz⟩ := hne
  rw [← iUnion_wq W] at hz
  obtain ⟨N, hN⟩ := mem_iUnion.1 hz
  refine ⟨N, fun n => ⟨z, fb_mono (wq_mono W (Nat.le_add_left N n)) hN⟩, ?_⟩
  intro S hS hSW
  exact (rational_exhaustion_eventually W hS hSW).mono fun n hn =>
    hn.trans (fb_mono (wq_mono W (Nat.le_add_right n N)))

/-- Countably many fixed collars suffice for conditional Gaussian
rigidity. This is the form which can be descended simultaneously through
a layer disintegration without an uncountable exceptional-set claim. -/
theorem gaussian_count_constant_of_rational_collars {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hne : (points W).Nonempty)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W)
    {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountableOrCountablyGenerated (Fld U) Z]
    (K : Kernel (Fld U) Z) (hfin : ∀ᵐ T ∂κ, K T univ < ∞)
    (hlocal : ∀ F : Finset (ℕ × ℕ), kb F ⊆ points W →
      ∃ C : Window, C ≤ U ∧ Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) Z, ∀ᵐ T ∂κ, K T = L (restrictField C T)) :
    ∃ ν : Measure Z, IsFiniteMeasure ν ∧ ∀ᵐ T ∂κ, K T = ν := by
  obtain ⟨N, hN, hex⟩ := nonempty_rational_exhaustion hne
  exact gaussian_count_constant_of_local_versions hU hWU hm hH hκ
    (fun n => fb (wq W (n + N))) (fun n => fb_wq_le W (n + N)) hN hex K hfin
    (fun n => hlocal (wq W (n + N)) (kb_wq W (n + N)))

end CriticalFK.P208
