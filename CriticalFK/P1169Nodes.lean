import CriticalFK.P1169Const
import CriticalFK.P1169Law2
import CriticalFK.P38DiskLaw

/-! P1169: both traces of every loop of the nested tree, from the screens. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1169
open S10

/-- For a fixed tame layer, one full-measure event for all cells, sides, charts,
rotations and angular tests. -/
def FixedCentered : Prop := ∀ U : Window, S43.BoundedDisk U → ∀ A : Layer, Tame U A →
  ∀ Q : Measure (Fld U), IsProbabilityMeasure Q → Prescribed Q A → ∀ᵐ h ∂Q, CellsCentered U A h

/-- The event is null measurable, jointly in the layer and the field. -/
def NullCentered : Prop := ∀ U : Window, S43.BoundedDisk U →
  ∀ μ : Measure (Layer × Fld U), IsFiniteMeasure μ → (∀ᵐ q ∂μ, Tame U q.1) →
    NullMeasurableSet {q : Layer × Fld U | CellsCentered U q.1 q.2} μ

variable {U W : Window} {A : Layer} {h : Fld U}

theorem region_frontier (hW : closure (onSphere W) ⊆ onSphere U) (e : Bool) :
    frontier (region W e) ⊆ onSphere U := by
  cases e
  · exact frontier_subset_closure.trans hW
  · show frontier (closure (onSphere W))ᶜ ⊆ _
    rw [frontier_compl]
    exact frontier_closure_subset.trans (frontier_subset_closure.trans hW)

theorem frontier_plane (hb : Bornology.IsBounded (points W))
    (hW : closure (onSphere W) ⊆ onSphere U) : frontier (points W) ⊆ points U := by
  intro z hz
  have h1 : pt z ∈ frontier (onSphere W) := by
    rw [P38.frontier_onSphere_of_bounded hb]
    exact ⟨z, hz, rfl⟩
  obtain ⟨w, hw, he⟩ := hW (frontier_subset_closure h1)
  rwa [← OnePoint.coe_injective he]

theorem inner_trace (hA : Tame U A) (hc : CellsCentered U A h) {n : ℕ} (hn : CellIndex U A n)
    (hb : Bornology.IsBounded (points (cell U A n)))
    (hW : closure (onSphere (cell U A n)) ⊆ onSphere U) :
    FullTrace h (region (cell U A n) false) (A.label n) := by
  intro f hf hi
  obtain ⟨C, hC⟩ := tame_mean hA
  refine trace_of_means hf hi (region_frontier hW false) 0 fun δ _ =>
    ⟨layerMean U A, P202.measurable_layerMean_z U A, hC,
      hc n hn (frontier_plane hb hW) false f hf hi, fun y _ _ => Eventually.of_forall fun z hz => ?_⟩
  obtain ⟨w, hw, he⟩ := hz
  rw [← OnePoint.coe_injective he]
  exact P202.layerMean_of_mem hw

/-- Values on the closed set do not matter for tests inside the window. -/
theorem centered_patch (hA : Tame U A) (b : ℝ) (φ : Test U) :
    ∫ z, (if z ∈ A.trace then b else layerMean U A z) * φ z = ∫ z, layerMean U A z * φ z := by
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA.2.1] with z hz
  by_cases h1 : z ∈ A.trace
  · have h2 : φ z = 0 := by
      by_contra hn
      exact hz ⟨h1, φ.tsupport_subset (subset_tsupport _ hn)⟩
    rw [h2, mul_zero, mul_zero]
  · rw [ite_eq_right h1]

theorem outer_trace {B : ℕ → Layer} (hA : ∀ k, Tame U (B k)) (hc : ∀ k, CellsCentered U (B k) h)
    (hb : Bornology.IsBounded (points W)) (hW : closure (onSphere W) ⊆ onSphere U) {b : ℝ}
    (hs : Screened U B W b) : FullTrace h (region W true) b := by
  intro f hf hi
  obtain ⟨x, C, H⟩ := hs
  refine trace_of_means hf hi (region_frontier hW true) (C := |C| + |b|) x fun δ hδ => ?_
  obtain ⟨k, n, hn, he, hC, hy⟩ := H δ hδ
  refine ⟨fun z => if z ∈ (B k).trace then b else layerMean U (B k) z,
    Measurable.ite (B k).closed.isClosed.measurableSet measurable_const
      (P202.measurable_layerMean_z U (B k)), fun z => ?_, fun θ ψ hψ => ?_, fun y hyV hyx => ?_⟩
  · beta_reduce
    split_ifs
    · linarith [abs_nonneg C]
    · linarith [hC z, le_abs_self C, abs_nonneg b]
  · simp only [centered_patch (hA k)]
    have h1 := hc k n hn (by rw [he]; exact frontier_plane hb hW) true
    rw [he] at h1
    exact h1 f hf hi θ ψ hψ
  · have h1 : pt y ∈ frontier (onSphere W) := by
      have h2 : pt y ∈ frontier (closure (onSphere W))ᶜ := hyV
      rw [frontier_compl] at h2
      exact frontier_closure_subset h2
    rw [P38.frontier_onSphere_of_bounded hb] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    rw [OnePoint.coe_injective hwy] at hw
    filter_upwards [hy y hw hyx] with z hz hzV
    split_ifs with ht
    · rfl
    · exact hz (fun hcl => hzV (image_closure_subset_closure_image OnePoint.continuous_coe
        ⟨z, hcl, rfl⟩)) ht

theorem node_closure {c : ℝ} (hh : P38.ChildClosureInside U c h) {i : ℕ} {s : List ℕ}
    (hs : S43.ActiveNode U c h (i :: s)) :
    closure (onSphere (S43.nodeState U c h (i :: s)).1) ⊆ onSphere U := by
  rw [P38.s43_nodeState]
  exact (hh s i ((P38.s43_activeNode U c h _).1 hs)).trans
    (image_mono (P38.node_domain_subset_root U c h s))

theorem nodeTraces_of (hF : S43.U6_1a) (h1 : FixedCentered) (h2 : NullCentered)
    (h3 : NodeScreens) : NodeTraces := by
  intro U hU c
  obtain ⟨B, hB, hS⟩ := h3 U hU c
  have hc : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ k, CellsCentered U (B k h) h :=
    ae_all_iff.2 fun k => ae_screen (LQGMetric.zbAdmissible_of_isBounded hU.2) (hB k)
      (h2 U hU) (h1 U hU)
  filter_upwards [hS, hc, ae_all_iff.2 fun k => (hB k).tame,
    P38.ae_childClosureInside hF.1 hU c] with h hh hc ht hi i s hs
  obtain ⟨⟨k, n, hn, he, hl⟩, hsc⟩ := hh i s hs
  have hcl := node_closure hi hs
  have hb : Bornology.IsBounded (points (S43.nodeState U c h (i :: s)).1) := by
    rw [P38.s43_nodeState]
    exact P38.node_domain_bounded hU.2 c h _
  refine ⟨?_, outer_trace ht hc hb hcl hsc⟩
  have h5 := inner_trace (ht k) (hc k) hn (by rw [he]; exact hb) (by rw [he]; exact hcl)
  rwa [he, hl] at h5

end CriticalFK.P1169
