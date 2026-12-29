import CriticalFK.P129Slab
import CriticalFK.P129WDist
import CriticalFK.P125Meas
import CriticalFK.P124Proxy

/-! Measurability of the slab majorant. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {U : Window} {D : Ω → ℂ → ℂ → ℝ≥0∞} {B : Set ℂ}

theorem Reads.mono {W W' B : Set ℂ} (h : Reads W B) (hW : W ⊆ W') : Reads W' B :=
  ⟨h.1.trans hW, h.2.trans hW, h.3.trans hW, fun n x hx => (h.4 n x hx).trans hW, fun n x hx => (h.5 n x hx).trans hW⟩

theorem aem_coarse (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ))) (hB : IsOpen B)
    (hBU : B ⊆ points U) (h0 : P120.ann (hub 0) (1 / 4) ⊆ points U) (h1 : P120.ann (hub 1) (1 / 4) ⊆ points U)
    (h2 : ∀ x ∈ Icc (-(6 / 10) : ℝ) (6 / 10), P120.ann (boxCenter 0 x) (scale 0) ⊆ points U) :
    AEMeasurable (fun ω => coarseIn B (D ω)) P := by
  unfold coarseIn
  refine (((aem_winding' hm hc h0).add (aem_winding' hm hc h1)).add (P125.aem_setCost hm hc hB hBU
    Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet)).add ?_
  · refine Finset.aemeasurable_fun_sum _ fun j hj => ?_
    exact (aem_winding' hm hc (h2 _ (coarse_range hj))).add
      (P125.aem_setCost hm hc hB hBU Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet)
where
  aem_winding' (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
      (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ))) {z : ℂ} {r : ℝ}
      (h : P120.ann z r ⊆ points U) : AEMeasurable (fun ω => windingCost (D ω) z r) P := P125.aem_winding hm hc h

theorem box_open (n : ℕ) (x : ℝ) : IsOpen (connectorBox n x) := by
  have c1 : Continuous fun z : ℂ => |z.re - x| := (Complex.continuous_re.sub continuous_const).abs
  exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const))

theorem aem_node (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ))) (hR : Reads (points U) B)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-(508 / 1000) : ℝ) (1 / 2)) : AEMeasurable (fun ω => nodeCost (D ω) (n + 1) x) P := by
  have hx' : x ∈ Icc (-(6 / 10) : ℝ) (6 / 10) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold nodeCost
  refine AEMeasurable.add (P125.aem_winding hm hc (hR.4 _ _ hx')) (Finset.aemeasurable_fun_sum _ fun j _ => ?_)
  exact (P125.aem_winding hm hc (hR.4 _ _ (parent_range n hx j))).add (P125.aem_setCost hm hc (box_open _ _) (hR.5 _ _ hx')
    Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet)

theorem aem_slabIn (hm : ∀ x ∈ U, ∀ y ∈ U, AEMeasurable (fun ω => D ω x y) P)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun q : ℂ × ℂ => D ω q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ))) (hB : IsOpen B)
    (hR : Reads (points U) B) {m : Ω → Measure ℝ} (hμ : ∀ a b : ℝ, AEMeasurable (fun ω => m ω (Ioo a b)) P) (γ θ : ℝ) :
    AEMeasurable (fun ω => slabIn B γ θ (D ω) (m ω)) P := by
  unfold slabIn fineSup
  refine ((aem_coarse hm hc hB hR.1 hR.2 hR.3 fun x hx => hR.4 0 x hx).div ((hμ 1 2).pow_const _)).add ?_
  refine AEMeasurable.iSup fun x => AEMeasurable.iSup fun hx => AEMeasurable.iSup fun N => ?_
  exact Finset.aemeasurable_fun_sum _ fun n _ => (aem_node hm hc hR n (fine_range n hx)).div ((hμ _ _).pow_const _)

/-- The weighted local version. -/
def wP (U : Window) (w : ℂ → ℝ≥0∞) (g : Fld U) : ℂ → ℂ → ℝ≥0∞ := weightedDistance (points U) (localProxy U g) w

theorem wP_facts {w : ℂ → ℝ≥0∞} (hU : IsConnected (points U)) (hw : ContinuousOn w (points U)) (hw1 : ∀ x ∈ points U, w x ≠ ⊤)
    {g : Ω → Fld U} (hg : Measurable g) (H : MoT.Anc.LocGFF U (P.map g)) :
    (∀ x y, AEMeasurable (fun ω => wP U w (g ω) x y) P) ∧
    ∀ᵐ ω ∂P, InteriorMetric (points U) (localProxy U (g ω)) ∧
      ContinuousOn (fun q : ℂ × ℂ => wP U w (g ω) q.1 q.2) ((U : Set ℂ) ×ˢ (U : Set ℂ)) := by
  have hV := P124.localProxy_version
  have h1 := ae_of_ae_map hg.aemeasurable (hV.2.1 U _ H hU)
  refine ⟨fun x y => P125.aem_wdist (fun a _ b _ => ?_) (h1.mono fun ω h => h.2.2.2.2.1) hw x y, h1.mono fun ω h =>
    ⟨h, wdist_continuousOn h U.isOpen hw hw1⟩⟩
  exact ((measurable_pi_iff.1 (measurable_pi_iff.1 (hV.1 U).1 a) b).comp hg).aemeasurable

end CriticalFK.P129
