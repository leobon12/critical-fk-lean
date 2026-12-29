import CriticalFK.P38PointBranch
import CriticalFK.P38DiskLaw

/-! Around every fixed interior point, the actual disk nesting tree supplies
arbitrarily small loop boundaries. The enclosed domains contain a neighborhood
of the point. This is a statement about the constructed tree, not a new
assumption on a whole-plane reader. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem pointAddress_drop (U : Window) (c : ℝ) (k : Fld U) (z : ℂ) (m n : ℕ) :
    (pointAddress U c k z (m + n)).drop m = pointAddress U c k z n := by
  rw [pointAddress_add]
  simp only [List.drop_append, pointAddress_length, Nat.sub_self,
    List.drop_zero]
  rw [List.drop_eq_nil_of_le (by rw [pointAddress_length]), List.nil_append]

theorem pointState_diam_tendsto {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    (hb : BranchesShrink U c k)
    (hv : ∀ n, ActiveNode U c k (pointAddress U c k z n)) :
    Tendsto (fun n => Metric.diam (points (pointState U c k z n).1)) atTop (𝓝 0) := by
  let f : (n : ℕ) → ActiveLevel U c k n := fun n =>
    ⟨pointAddress U c k z n, pointAddress_length U c k z n, hv n⟩
  apply hb f
  intro i j hij
  apply Subtype.ext
  change (pointAddress U c k z j).drop (j - i) = pointAddress U c k z i
  simpa only [Nat.sub_add_cancel hij] using pointAddress_drop U c k z (j - i) i

theorem small_window_closure_inside_ball {V : Window} {z : ℂ} {r : ℝ}
    (hV : Bornology.IsBounded (points V)) (hz : z ∈ points V)
    (hr : 0 < r) (hd : Metric.diam (points V) < r / 2) :
    closure (onSphere V) ⊆ OnePoint.some '' Metric.ball z r := by
  have hs : onSphere V ⊆ OnePoint.some '' Metric.closedBall z (r / 2) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, (Metric.dist_le_diam_of_mem hV hw hz).trans hd.le, rfl⟩
  have hc : IsClosed (OnePoint.some '' Metric.closedBall z (r / 2)) :=
    ((isCompact_closedBall z (r / 2)).image OnePoint.continuous_coe).isClosed
  exact (closure_minimal hs hc).trans
    (image_mono (Metric.closedBall_subset_ball (by linarith)))

theorem pointState_eventually_inside_ball {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U} {z : ℂ}
    (hb : BranchesShrink U c k)
    (hv : ∀ n, ActiveNode U c k (pointAddress U c k z n) ∧
      z ∈ points (pointState U c k z n).1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop,
      closure (onSphere (pointState U c k z n).1) ⊆ OnePoint.some '' Metric.ball z r := by
  filter_upwards [(pointState_diam_tendsto hb (fun n => (hv n).1)).eventually_lt_const
    (show (0 : ℝ) < r / 2 by positivity)] with n hn
  exact small_window_closure_inside_ball
    (node_domain_bounded hU c k _) (hv n).2 hr hn

theorem s43_ae_pointState_diam_tendsto (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      Tendsto (fun n => Metric.diam (points (pointState U c k z n).1)) atTop (𝓝 0) := by
  filter_upwards [s43_ae_branchesShrink h hU c,
    ae_pointAddress_valid h.1 hU c hz] with k hb hv
  exact pointState_diam_tendsto hb (fun n => (hv n).1)

theorem s43_ae_point_separating_loops (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ r : ℝ, 0 < r →
      ∃ (V : Window) (i : Occurrence (nestingCollectionReader U c k)) (δ : ℝ),
        0 < δ ∧ Metric.ball z δ ⊆ points V ∧
        closure (onSphere V) ⊆ OnePoint.some '' Metric.ball z r ∧
        (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace = frontier (onSphere V) := by
  filter_upwards [s43_ae_branchesShrink h hU c,
    ae_pointAddress_valid h.1 hU c hz,
    s43_ae_nestingCollectionReader h hU c] with k hb hv hread
  intro r hr
  obtain ⟨n, hn, hnpos⟩ :=
    ((pointState_eventually_inside_ball hU.2 hb hv hr).and
      (eventually_gt_atTop 0)).exists
  let s : ActiveIndex U c k :=
    ⟨pointAddress U c k z n, by
      constructor
      · intro he
        have hl := pointAddress_length U c k z n
        rw [he] at hl
        simp only [List.length_nil] at hl
        omega
      · exact (hv n).1⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (pointState U c k z n).1.isOpen
    z (hv n).2
  obtain ⟨e, he⟩ := (s43_readout_iff.1 hread.1).1
  refine ⟨(pointState U c k z n).1, e s, δ, hδ, hball, hn, ?_, ?_⟩
  · exact (s43_readout_iff.1 hread.1).2 (e s)
  · exact he s

#print axioms s43_ae_pointState_diam_tendsto
#print axioms s43_ae_point_separating_loops

end CriticalFK.P38
