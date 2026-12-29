import CriticalFK.P05DirichletCovariance
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib.N76_1Fin
namespace CriticalFK.P05

lemma ae_circleGood_bounded (U : Window) (hU : Bornology.IsBounded (points U)) :
    ∀ᵐ g ∂gffLaw U 0, CircleGood g :=
  (step_chart U hU).mono fun _ hg => (raw_id hg).circleGood

lemma compact_circle_collar (U : Window) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) :
    ∃ R ∈ Ioo (0 : ℝ) 1, ∀ x ∈ K, closedBall x R ⊆ points U := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  refine ⟨min δ (1 / 2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun x hx => ?_⟩
  exact (closedBall_subset_closedBall (min_le_left _ _)).trans
    ((closedBall_subset_cthickening hx δ).trans hδK)

lemma continuous_circle_increment {U : Window} {g : Fld U} (hg : CircleGood g)
    {K : Set ℂ} {R : ℝ} (hR : 0 < R)
    (hKR : ∀ x ∈ K, closedBall x R ⊆ points U) :
    Continuous (fun p : K × Ioo (0 : ℝ) R =>
      quantumCircle g p.1 p.2 - quantumCircle g p.1 R) := by
  have hc1 : Continuous (fun p : K × Ioo (0 : ℝ) R => quantumCircle g p.1 p.2) :=
    hg.2.comp_continuous
      (by fun_prop : Continuous (fun p : K × Ioo (0 : ℝ) R => ((p.1 : ℂ), (p.2 : ℝ))))
      fun p => ⟨p.2.2.1, (closedBall_subset_closedBall p.2.2.2.le).trans (hKR _ p.1.2)⟩
  have hc2 : Continuous (fun p : K × Ioo (0 : ℝ) R => quantumCircle g p.1 R) :=
    hg.2.comp_continuous
      (by fun_prop : Continuous (fun p : K × Ioo (0 : ℝ) R => ((p.1 : ℂ), R)))
      fun p => ⟨hR, hKR _ p.1.2⟩
  exact hc1.sub hc2

lemma continuous_circle_log_correction (K : Set ℂ) (R : ℝ) :
    Continuous (fun p : K × Ioo (0 : ℝ) R => 2 * Real.log (1 / (p.2 : ℝ))) := by
  have hc : Continuous (fun p : K × Ioo (0 : ℝ) R => Real.log (p.2 : ℝ)) :=
    (by fun_prop : Continuous (fun p : K × Ioo (0 : ℝ) R => (p.2 : ℝ))).log
      (fun p => p.2.2.1.ne')
  simpa only [one_div, Real.log_inv, Pi.neg_apply] using hc.neg.const_mul 2

lemma circle_coarse_bounded {U : Window} {g : Fld U} (hg : CircleGood g)
    {K : Set ℂ} (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    (hKR : ∀ x ∈ K, closedBall x R ⊆ points U) :
    ∃ B : ℝ, ∀ x ∈ K, quantumCircle g x R ≤ B := by
  have hc : ContinuousOn (fun x : ℂ => quantumCircle g x R) K := by
    apply hg.2.comp (by fun_prop : ContinuousOn (fun x : ℂ => (x, R)) K)
    intro x hx
    exact ⟨hR, hKR x hx⟩
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc).bddAbove
  exact ⟨B, fun x hx => hB (mem_image_of_mem _ hx)⟩

end CriticalFK.P05
