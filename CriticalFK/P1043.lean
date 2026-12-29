import CriticalFK.P1030Law
import CriticalFK.P1030Match
import CriticalFK.P470Two
import CriticalFK.P983Plan

/-! P1043: `P983.Gap2`, the remaining disks after a fork correspond to the remaining disks of the child, with field, tip and target. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1043
open S05 S07 P933
open S04 (DiskAut autMap)
open P470 (Par)
open P100 (state)

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- Just after a time of a link both explorations cut off corresponding points near their tips. -/
theorem near_tip (P : Par f φ d d' g g' x₀ X X') {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ IGBlueprint.D, ‖z - (state 2 d' g' (φ s)).1.2‖ < ε ∧ ∀ y ∈ IGBlueprint.D,
      componentChart (targetComponent d g s) y = f (componentChart (targetComponent d' g' (φ s)) z) →
        ‖y - (state 2 d g s).1.2‖ < ε := by
  obtain ⟨δ, hδ, k⟩ := P229.source_limit P.marks P.fin.gen s hε
  obtain ⟨δ', hδ', k'⟩ := P229.source_limit P.marks' P.fin'.gen (φ s) hε
  obtain ⟨v, hv, hv'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (P.maps s hs hs')
  obtain ⟨r, hr, hr'⟩ : ∃ r, φ s < r ∧ r < min v (φ s + δ') :=
    exists_between (lt_min (ENNReal.coe_lt_coe.1 hv) (lt_add_of_pos_right _ hδ'))
  obtain ⟨p, hp, hpX, rfl⟩ := P.onto r ((ENNReal.coe_lt_coe.2 (hr'.trans_le (min_le_left _ _))).trans hv')
  have hsp : s < p := (P.lt_iff hs hs' hp hpX).1 hr
  obtain ⟨q, hq, hq'⟩ : ∃ q, s < q ∧ q < min p (s + δ) := exists_between (lt_min hsp (lt_add_of_pos_right _ hδ))
  have hqp : q < p := hq'.trans_le (min_le_left _ _)
  have hqX : (q : ℝ≥0∞) < X := (ENNReal.coe_lt_coe.2 hqp).trans hpX
  have h1 : φ s < φ q := P.mono s q hs hq hqX
  have h2 : φ q < φ s + δ' := (P.mono q p (hs.trans hq.le) hqp hpX).trans (hr'.trans_le (min_le_right _ _))
  have hc' := P100.target_chart P.marks' P.fin'.gen (φ s)
  obtain ⟨b, hb, hbn⟩ := not_subset.1 (fun h : targetComponent d' g' (φ s) ⊆ targetComponent d' g' (φ q) =>
    h1.ne (P229.target_inj P.marks' P.fin'.gen (h.antisymm (P470.target_anti d' g' h1.le))))
  obtain ⟨z, hz, rfl⟩ := hc'.bij.surjOn hb
  refine ⟨z, hz, k' (φ q) h1.le h2 z hz hbn, fun y hy e => ?_⟩
  refine k q hq.le (hq'.trans_le (min_le_right _ _)) y hy fun h => hbn ?_
  rw [e] at h
  exact (P.mem_iff (P.sub' _ hb) (hs.trans hq.le) hqX).1 h

/-- **The remaining disks of two linked explorations correspond**, with field, tip and target. -/
theorem state_link (P : Par f φ d d' g g' x₀ X X') (hy : f d'.2 = d.2) {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) :
    P983.StateCorrespondence (state 2 d g s) (state 2 d' g' (φ s)) := by
  have hF := P100.target_chart P.marks P.fin.gen s
  have hF' := P100.target_chart P.marks' P.fin'.gen (φ s)
  have h2 := P100.target_sub d g P.marks P.fin.fair s
  have h2' := P100.target_sub d' g' P.marks' P.fin'.fair (φ s)
  obtain ⟨θ, hθ⟩ := P470.chart_comp P.cht hF hF' h2' (P.dom s hs hs').symm
  have hW := P100.target_sub d g P.marks P.fin.fair x₀
  obtain ⟨-, m2, m3, -, -⟩ := P229.state_marks P.marks P.fin.gen s
  obtain ⟨m1', m2', -, m4', m5'⟩ := P229.state_marks P.marks' P.fin'.gen (φ s)
  refine ⟨θ, P470.field_comp P.cht hW hF h2 hF' h2' P.field hθ, ?_, ?_, m4', m1', ?_⟩
  · choose z hz h3 h4 using fun n : ℕ => near_tip P hs hs' (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Tendsto z atTop (𝓝[Metric.closedBall 0 1] (state 2 d' g' (φ s)).1.2) := tendsto_nhdsWithin_iff.2
      ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h3 n).le) t0),
        Eventually.of_forall fun n => Metric.ball_subset_closedBall (hz n)⟩
    have t2 : Tendsto (fun n => autMap θ (z n)) atTop (𝓝 (state 2 d g s).1.2) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => (h4 n _ (P100.aut_ball θ (hz n)) (hθ _ (P100.mem_D.1 (hz n)).le)).le) t0)
    exact tendsto_nhds_unique ((P100.aut_cont θ _ (mem_closedBall_zero_iff.2 m4'.le)).tendsto.comp t1) t2
  · refine m3 _ (P88.autMap_circle θ m1') ?_
    rw [hθ _ m1'.le, m2', hy]
  · exact m5'

end CriticalFK.P1043

open CriticalFK CriticalFK.P1030 CriticalFK.P933 in
/-- The only hypothesis is the named statement `S44.Q13_fresh`: it makes the exploration of the child regular (`P1030.ae_child`). -/
theorem CriticalFK.P1043.Gap2_of (hf : CriticalFK.S44.Q13_fresh) : CriticalFK.P983.Gap2 := by
  intro H h z hz c a u hu huz
  filter_upwards [ae_parent H h hz c, ae_redirect H h hz c a u hu huz, ae_child H hf h hz c a u] with w h1 h2 h3
  intro t _ D _
  have hm := child_marks D h1.1 h1.2.1 h2.1 h2.2.1
  have hneg : D.raw.positive = false := by
    have := D.negative
    rw [D.pinched] at this; exact this
  have h4 := h3 D.index D.raw D.raw_eq hneg
  dsimp only at h4
  rw [← D.pinched, D.time_eq] at h4
  have P := fork_par D h1.1 h1.2.1 h2.1 h2.2.1 (h4 hm).1
  refine Filter.Eventually.of_forall fun s _ _ => ?_
  have h5 := P1043.state_link P D.label
    (s := D.start + S05.completeAt 2 (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) s.toNNReal / D.rate)
    (le_add_of_nonneg_right zero_le) ENNReal.coe_lt_top
  simp only [add_tsub_cancel_left, mul_div_cancel₀ _ D.rate_pos.ne'] at h5
  exact h5
