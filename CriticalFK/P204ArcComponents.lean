import CriticalFK.P204ChartArcs
import CriticalFK.P204ArcCountable
import CriticalFK.P204Complement
import CriticalFK.P204IntervalReadout

/-! A directed interval with its interior in a window and its endpoints
outside the window is exactly a proper component of the loop in that window. -/
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

theorem directedOn_properArc {B : Window} {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) (hinside : a.openTrace ⊆ onSphere B)
    (h0 : a.start ∉ onSphere B) (h1 : a.finish ∉ onSphere B) : ProperArc B W a := by
  have hs := directedOn_simple hW ha
  have ht := directedOn_trace_subset hW ha
  have hsub : a.openTrace ⊆ W.loop.trace ∩ onSphere B := fun z hz =>
    ⟨ht ((image_mono Ioo_subset_Icc_self) hz), hinside hz⟩
  have htr : ∀ z ∈ a.trace, z ∈ onSphere B → z ∈ a.openTrace := by
    intro z hz hB
    rcases Lib.N9_3Fin.trace_split a hz with hz | rfl | rfl
    · exact hz
    · exact (h0 hB).elim
    · exact (h1 hB).elim
  have hnon : a.openTrace.Nonempty := by
    exact ⟨a.run (1 / 2), ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  obtain ⟨z, hz⟩ := hnon
  have hb := complementaryArm_spec hW ha
  have hc : a.openTrace = connectedComponentIn (W.loop.trace ∩ onSphere B) z := by
    apply Subset.antisymm
    · exact (Lib.N14_1.isPreconnected_openTrace a).subset_connectedComponentIn hz hsub
    · intro y hy
      have hyB := (connectedComponentIn_subset _ _ hy).2
      apply htr y ?_ hyB
      by_contra hyn
      have hyb : y ∈ (complementaryArm W a).trace := by
        have hyl := (connectedComponentIn_subset _ _ hy).1
        rw [← hb.2.2.2.1] at hyl
        exact hyl.resolve_right hyn
      have hcover : connectedComponentIn (W.loop.trace ∩ onSphere B) z ⊆
          a.trace ∪ (complementaryArm W a).trace := by
        intro v hv
        rw [union_comm, hb.2.2.2.1]
        exact (connectedComponentIn_subset _ _ hv).1
      obtain ⟨v, hv, hva, hvb⟩ := isPreconnected_closed_iff.1
        (isPreconnected_connectedComponentIn) a.trace (complementaryArm W a).trace
        (Lib.N9_8.isClosed_trace a) (Lib.N9_8.isClosed_trace _) hcover
        ⟨z, mem_connectedComponentIn (hsub hz), image_mono Ioo_subset_Icc_self hz⟩
        ⟨y, hy, hyb⟩
      have hvo := htr v hva ((connectedComponentIn_subset _ _ hv).2)
      rw [complementaryArm_trace hW ha] at hvb
      exact hvb.2 hvo
  have hcl : a.trace ⊆ closure (onSphere B) := by
    rw [trace_eq_closure_openTrace]
    exact closure_mono hinside
  refine ⟨hs, directedOn_distinct_ends hW ha, ha, ⟨z, hsub hz, hc⟩, ?_, ?_⟩
  · exact ⟨hcl (Lib.N15_8Fin.start_mem a), fun h => h0 (interior_subset h)⟩
  · exact ⟨hcl (Lib.N15_8Fin.finish_mem a), fun h => h1 (interior_subset h)⟩

theorem chartArc_start {f : SphereMap} {U : Region} (hf : Extended f disc U)
    (s t : ℝ) : (chartArc f s t).start = f (cpt s) := by
  rw [chartArc, Lib.N4_3Rep.start_ofFun (chartPath_continuous hf s t).continuousOn]
  simp [chartPath]

theorem chartArc_finish {f : SphereMap} {U : Region} (hf : Extended f disc U)
    (s t : ℝ) : (chartArc f s t).finish = f (cpt (s + t)) := by
  rw [chartArc, Lib.N77_4Narrow.finish_ofFun (chartPath_continuous hf s t).continuousOn]
  simp [chartPath]

theorem excursion_chartArc_proper {B : Window} {W : Wall} (hW : W.Valid)
    {f : SphereMap} (hf : Extended f disc W.left) (hi : InjOn f (closure disc))
    {g : C(ℝ, Sph)} (he : ∀ t, g t = f (cpt t)) {q : ℝ} {v : ℝ × ℝ}
    (hv : ExcursionInterval (onSphere B) q g v) :
    ProperArc B W (chartArc f v.1 (v.2 - v.1)) := by
  have ht : 0 < v.2 - v.1 := sub_pos.2 (hv.1.trans hv.2.1)
  apply directedOn_properArc hW (directedOn_chartArc hW hf v.1 ht hv.2.2.1)
  · rw [chartArc_openTrace hf hi v.1 ht hv.2.2.1]
    rintro z ⟨t, ht, rfl⟩
    change f (cpt t) ∈ onSphere B
    rw [← he]
    apply hv.2.2.2.2.2
    simpa only [add_sub_cancel] using ht
  · rw [chartArc_start hf, ← he]
    exact hv.2.2.2.1
  · rw [chartArc_finish hf, add_sub_cancel, ← he]
    exact hv.2.2.2.2.1

/-- Every proper arc is found by a rational parameter in one of its
intervals, in any orientation-preserving boundary chart of the left side. -/
theorem properArc_chart_interval {B : Window} {W : Wall} (hW : W.Valid)
    {f : SphereMap} (hf : Extended f disc W.left) (hi : InjOn f (closure disc))
    {g : C(ℝ, Sph)} (he : ∀ t, g t = f (cpt t)) {a : Curve}
    (ha : ProperArc B W a) :
    ∃ q : ℚ, ∃ v : ℝ × ℝ, ExcursionInterval (onSphere B) (q : ℝ) g v ∧
      a = chartArc f v.1 (v.2 - v.1) := by
  obtain ⟨r, u, hu, hu', har⟩ := ha.2.2.1
  obtain ⟨s, t, ht, ht', heq⟩ := chartArc_change hf
    (P205.sideChart_spec hW .left).1 (wall_left_omits_point hW) r hu hu'
  have hat : a = chartArc f s t := har.trans heq
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show s < s + t by linarith)
  have hins : a.openTrace ⊆ onSphere B := by
    obtain ⟨z, hz, hz'⟩ := ha.2.2.2.1
    rw [hz']
    exact (connectedComponentIn_subset _ _).trans inter_subset_right
  have ho := Lib.N4_1.isOpen_onSphere B
  have hstart : g s ∉ onSphere B := by
    have hn := ha.2.2.2.2.1.2
    rw [ho.interior_eq, hat, chartArc_start hf, ← he] at hn
    exact hn
  have hfinish : g (s + t) ∉ onSphere B := by
    have hn := ha.2.2.2.2.2.2
    rw [ho.interior_eq, hat, chartArc_finish hf, ← he] at hn
    exact hn
  refine ⟨q, (s, s + t), ⟨hq, hq', by simpa using ht', hstart, hfinish, ?_⟩, ?_⟩
  · intro v hv
    apply hins
    rw [hat, chartArc_openTrace hf hi s ht ht', he]
    exact ⟨v, hv, rfl⟩
  · simpa using hat

end CriticalFK.P204
