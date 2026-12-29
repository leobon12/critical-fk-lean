import CriticalFK.P766JRead
import CriticalFK.P470Rem
import CriticalFK.P470Two

/-! P766: the raw split of the remaining disk (for the marks at the tip and at the target) as one more readout. It corresponds under links of
explorations. No measurability and no continuity in the time is used here. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)

/-- The two arcs of a marked disk with a good boundary measure; `0` if the boundary measure is not good. -/
def gs (m : MarkedD) : Split := if FineD m.1.1 then ownSplit m else 0

/-- The raw split of the remaining disk at the quantum time `t`. -/
def remSplit (e : E) (t : ℝ≥0) : Split := (e.remaining t).elim 0 fun c => gs (c.disk, c.target)

theorem rem_run {d : MarkedD} {g : Geometry} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    remSplit (pinchRun 2 d g) t = gs (state 2 d g (completeAt 2 d g t)) := by
  unfold remSplit
  have e : (pinchRun 2 d g).remaining t = some (stateAt 2 d g (completeAt 2 d g t)) := ite_eq_left ht
  rw [e]; rfl

theorem rem_dead {d : MarkedD} {g : Geometry} {t : ℝ≥0} (ht : ¬ (t : ℝ≥0∞) < duration 2 d g) : remSplit (pinchRun 2 d g) t = 0 := by
  unfold remSplit
  have e : (pinchRun 2 d g).remaining t = none := ite_eq_right ht
  rw [e]; rfl

theorem gs_moved {m m' : MarkedD} (hd : m.1.1 = S04.diskState 2 m.1.1.1) (hd' : m'.1.1 = S04.diskState 2 m'.1.1.1) {θ : DiskAut}
    (hu : unitField 2 m'.1.1 = chg 2 dWin (autMap θ) (unitField 2 m.1.1)) (h1 : ‖m'.1.2‖ = 1) (h2 : ‖m'.2‖ = 1) (hne : m'.1.2 ≠ m'.2)
    (e1 : autMap θ m'.1.2 = m.1.2) (e2 : autMap θ m'.2 = m.2) : gs m = gs m' := by
  obtain ⟨⟨D, x⟩, y⟩ := m
  obtain ⟨⟨D', x'⟩, y'⟩ := m'
  simp only at hd hd' hu h1 h2 hne e1 e2
  have hu' : unitField 2 (S04.diskState 2 D'.1) = chg 2 dWin (autMap θ) (unitField 2 (S04.diskState 2 D.1)) := by rw [← hd, ← hd']; exact hu
  have e : MoT.Anc6.ofStrip 2 D'.1 = P88.moved 2 θ (MoT.Anc6.ofStrip 2 D.1) := P100.moved_unit 2 θ hu'
  have hiff : FineD D ↔ FineD D' := by
    unfold FineD
    rw [e]
    refine ⟨fun h => h.moved _, fun h => ?_⟩
    rw [← P104.moved_one (MoT.Anc6.ofStrip 2 D.1) θ]; exact h.moved _
  unfold gs
  by_cases h : FineD D
  · have h' := hiff.1 h
    rw [ite_eq_left (show FineD ((D, x), y).1.1 from h), ite_eq_left (show FineD ((D', x'), y').1.1 from h')]
    have k := fine_split h hu' (p := x) (p' := x') (q := y) (q' := y') h1 e1 h2 e2 hne
    rw [← hd, ← hd'] at k
    obtain ⟨-, -, -, -, c⟩ := fine_corr h hu'
    rw [← hd, ← hd'] at c
    have c' : (D.2.2 : Measure ℂ) univ = (D'.2.2 : Measure ℂ) univ := by
      rw [c, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]
    unfold ownSplit
    simp only
    rw [k, c']
  · rw [ite_eq_right (show ¬ FineD ((D, x), y).1.1 from h), ite_eq_right (show ¬ FineD ((D', x'), y').1.1 from mt hiff.2 h)]

variable {d d' : MarkedD} {g g' : Geometry} {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- **The tips correspond.** -/
theorem link_tip (P : Par f φ d d' g g' x₀ X X') {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) {θ : DiskAut}
    (hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → componentChart (targetComponent d g s) (autMap θ z) = f (componentChart (targetComponent d' g' (φ s)) z)) :
    autMap θ (state 2 d' g' (φ s)).1.2 = (state 2 d g s).1.2 := by
  have hF' := P100.target_chart P.marks' P.fin'.gen (φ s)
  have s1 := (P229.state_marks P.marks' P.fin'.gen (φ s)).2.2.2.1
  have hsub : targetComponent d' g' (φ s) ⊆ IGBlueprint.D := P.sub' _
  have key : ∀ ε > 0, ∃ z, ‖z‖ < 1 ∧ ‖z - (state 2 d' g' (φ s)).1.2‖ < ε ∧ ‖autMap θ z - (state 2 d g s).1.2‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδ, k⟩ := P229.source_limit P.marks P.fin.gen s hε
    obtain ⟨δ', hδ', k'⟩ := P229.source_limit P.marks' P.fin'.gen (φ s) hε
    have hX' := P.maps s hs hs'
    obtain ⟨v, hv, hv'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hX'
    obtain ⟨w, hw0, hw⟩ : ∃ w, φ s < w ∧ w < min v (φ s + δ') := exists_between (lt_min (ENNReal.coe_lt_coe.1 hv) (lt_add_of_pos_right _ hδ'))
    obtain ⟨u₂, b1, b2, b3⟩ := P.onto w ((ENNReal.coe_lt_coe.2 (hw.trans_le (min_le_left _ _))).trans hv')
    have hu2 : s < u₂ := by
      by_contra hc
      rcases (not_lt.1 hc).lt_or_eq with h | h
      · have := P.mono u₂ s b1 h hs'
        rw [b3] at this; exact absurd this hw0.not_gt
      · rw [h] at b3; exact absurd b3 hw0.ne
    obtain ⟨u, hu, hu'⟩ : ∃ u, s < u ∧ u < min u₂ (s + δ) := exists_between (lt_min hu2 (lt_add_of_pos_right _ hδ))
    have huX : (u : ℝ≥0∞) < X := (ENNReal.coe_lt_coe.2 (hu'.trans_le (min_le_left _ _))).trans b2
    have hφu : φ u < φ s + δ' := by
      have := P.mono u u₂ (hs.trans hu.le) (hu'.trans_le (min_le_left _ _)) b2
      rw [b3] at this; exact this.trans (hw.trans_le (min_le_right _ _))
    have hφ0 : φ s < φ u := P.mono s u hs hu huX
    have hss : ¬ targetComponent d' g' (φ s) ⊆ targetComponent d' g' (φ u) := fun h =>
      hφ0.ne (P229.target_inj P.marks' P.fin'.gen (h.antisymm (target_anti d' g' hφ0.le)))
    obtain ⟨p, hp, hpn⟩ := not_subset.1 hss
    obtain ⟨z, hz, rfl⟩ := hF'.bij.surjOn hp
    have hz1 : ‖z‖ < 1 := P100.mem_D.1 hz
    refine ⟨z, hz1, k' (φ u) hφ0.le hφu z hz hpn, ?_⟩
    refine k u hu.le (hu'.trans_le (min_le_right _ _)) _ (P100.mem_D.2 (P88.autMap_lt θ hz1)) fun hin => hpn ?_
    rw [hθ z hz1.le] at hin
    exact (P.mem_iff (hsub hp) (hs.trans hu.le) huX).1 hin
  choose z hz h3 h4 using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
  have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t1 : Tendsto z atTop (𝓝[Metric.closedBall 0 1] (state 2 d' g' (φ s)).1.2) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h3 n).le) t0),
      Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hz n).le⟩
  have t2 : Tendsto (fun n => autMap θ (z n)) atTop (𝓝 (state 2 d g s).1.2) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h4 n).le) t0)
  exact tendsto_nhds_unique (((P100.aut_cont θ) _ (mem_closedBall_zero_iff.2 s1.le)).tendsto.comp t1) t2

/-- **The raw splits correspond.** -/
theorem link_gs (P : Par f φ d d' g g' x₀ X X') (hy : f d'.2 = d.2) {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) :
    gs (state 2 d g s) = gs (state 2 d' g' (φ s)) := by
  have hU : targetComponent d g s = f '' targetComponent d' g' (φ s) := P.dom s hs hs'
  have hF := P100.target_chart P.marks P.fin.gen s
  have hF' := P100.target_chart P.marks' P.fin'.gen (φ s)
  obtain ⟨h1, h2⟩ := target_is P.marks P.fin s
  obtain ⟨h1', h2'⟩ := target_is P.marks' P.fin' (φ s)
  obtain ⟨θ, hθ⟩ := chart_comp P.cht hF hF' h2' hU.symm
  have hW := P100.target_sub d g P.marks P.fin.fair x₀
  have hu : unitField 2 (state 2 d' g' (φ s)).1.1 = chg 2 dWin (autMap θ) (unitField 2 (state 2 d g s).1.1) :=
    field_comp P.cht hW hF h2 hF' h2' P.field hθ
  obtain ⟨-, m2, m3, -, -⟩ := P229.state_marks P.marks P.fin.gen s
  obtain ⟨m1', m2', -, m4', m5'⟩ := P229.state_marks P.marks' P.fin'.gen (φ s)
  have ht : autMap θ (state 2 d' g' (φ s)).2 = (state 2 d g s).2 := by
    refine m3 _ (P88.autMap_circle θ m1') ?_
    rw [hθ _ m1'.le, m2', hy]
  exact gs_moved rfl rfl hu m4' m1' m5' (link_tip P hs hs' hθ) ht

/-- **The raw split of the remaining disk behind a link.** -/
theorem raw_rem {h h' : HField} (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (R' : RawOK h' d' g') (hy : f d'.2 = d.2) (t : ℝ≥0) :
    remSplit (pinchRun 2 d g) (base d g x₀ + t) = remSplit (pinchRun 2 d' g') t := by
  by_cases ht : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g
  · obtain ⟨h1, h2⟩ := raw_complete P h0 R R' ht
    rw [rem_run ht, rem_run ((raw_dur P h0 R R' t).1 ht), link_gs P hy h1 ENNReal.coe_lt_top, h2]
  · rw [rem_dead ht, rem_dead (mt (raw_dur P h0 R R' t).2 ht)]

end CriticalFK.P766.J
