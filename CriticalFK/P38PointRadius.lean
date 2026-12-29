import CriticalFK.P38RadiusContraction
import CriticalFK.P38PointSeparation
import CriticalFK.P38NodeDomains

/-! The conformal-radius process of the actual branch containing a fixed
point. Its monotonicity and convergence are almost-sure statements about the
constructed tree, and its one-step event is the fresh layer event. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

def pointRadius (U : Window) (c : ℝ) (z : ℂ) (n : ℕ) (k : Fld U) : ℝ :=
  conformalRadius (pointState U c k z n).1 z

theorem measurable_pointRadius_joint (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (n : ℕ) : Measurable
      (fun p : (ℝ × Fld U) × ℂ => conformalRadius (pointState U p.1.1 p.1.2 p.2 n).1 p.2) := by
  have hm := measurable_conformalRadius.comp
    ((measurable_pointState hF U n).fst.prodMk measurable_snd)
  simpa only [Function.comp_def] using hm

theorem measurable_pointRadius (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (c : ℝ) (z : ℂ) (n : ℕ) : Measurable (pointRadius U c z n) := by
  unfold pointRadius
  have hm := (measurable_pointRadius_joint hF U n).comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const :
      Measurable (fun k : Fld U => ((c, k), z)))
  simpa only [Function.comp_def, id_eq] using hm

theorem ae_pointRadius_pos_antitone (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), (∀ n, 0 < pointRadius U c z n k) ∧
      Antitone (fun n => pointRadius U c z n k) := by
  filter_upwards [s43_ae_node_boundedDisk h hU c,
    ae_pointAddress_valid h.1 hU c hz] with k hb hv
  have hd (n : ℕ) := boundedDisk_disky (hb _ (hv n).1) (hv n).2
  exact ⟨fun n => conformalRadius_pos (hd n), fun m n hmn =>
    conformalRadius_mono (hd n) (hd m) (pointState_antitone U c k z hmn)⟩

theorem ae_pointRadius_tendsto_zero (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      Tendsto (fun n => pointRadius U c z n k) atTop (𝓝 0) := by
  filter_upwards [s43_ae_node_boundedDisk h hU c,
    ae_pointAddress_valid h.1 hU c hz,
    s43_ae_pointState_diam_tendsto h hU c hz] with k hb hv ht
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (norm_nonneg _)
  · intro a ha
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < a / 2 by positivity)] with n hn
    have hV : S43.BoundedDisk (pointState U c k z n).1 := hb _ (hv n).1
    have hd := boundedDisk_disky hV (hv n).2
    have hs : points (MoT.S05M2.cpt (pointState U c k z n).1 z) ⊆ ball z (a / 2) := by
      rw [boundedDisk_component hV (hv n).2]
      intro w hw
      exact (dist_le_diam_of_mem (hb _ (hv n).1).2 hw (hv n).2).trans_lt hn
    exact (conformalRadius_le_of_subset_ball hd hs).trans_lt (by linarith)

theorem smallPointCell_iff_selected {U : Window} {A : Layer} {z : ℂ} {r : ℝ}
    (hz : z ∈ points (cell U A (cellIndexAt U A z))) :
    SmallPointCell U A z r ↔ conformalRadius (cell U A (cellIndexAt U A z)) z < r := by
  constructor
  · rintro ⟨i, hi, hr⟩
    rwa [P202.cell_unique hi hz] at hr
  · exact fun hr => ⟨_, hz, hr⟩

theorem pointRadius_succ_event {U : Window} {c : ℝ} {k : Fld U} {z : ℂ} {n : ℕ}
    (hz : z ∈ points (pointState U c k z (n + 1)).1) (r : ℝ) :
    SmallPointCell (pointState U c k z n).1
      (rootLayer (pointState U c k z n).1 (pointState U c k z n).2
        (restrictField (pointState U c k z n).1 k)) z r ↔
      pointRadius U c z (n + 1) k < r := by
  exact smallPointCell_iff_selected hz

#print axioms ae_pointRadius_tendsto_zero
#print axioms pointRadius_succ_event

end CriticalFK.P38
