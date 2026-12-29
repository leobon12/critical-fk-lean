import CriticalFK.P227Sampled
import CriticalFK.P222Local
import IGBlueprint.Lib.N78_MzjOph
import IGBlueprint.Lib.N44_1FinBac

/-! The sampled fan of a caller is a geometric fan in the sense of Lemma 6.12. New here:
no path has a time interval on the boundary, and a path which meets a crosscut of the fan
runs through it. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

/-- The line of κ = 4 contains no interval of the real line. -/
theorem ae_no_interval : ∀ᵐ c ∂chordal 4 lineWord, c.Simple ∧ halfChord c ∧
    noRealInterval c .left ∧ noRealInterval c .right := by
  have h : ∀ᵐ c ∂chordal 4 lineWord, ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt (q : ℝ) ∉ c.trace := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) = 0
    · exact ae_of_all _ fun c h => absurd hq h
    · exact (ae_miss hq).mono fun c hc _ => hc
  filter_upwards [ae_simple_chord, h] with c h1 h2
  have key : ∀ s : Side, noRealInterval c s := by
    intro s
    unfold noRealInterval
    by_contra hne
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior (nonempty_iff_ne_empty.2 hne)
    have hq' := interior_subset hq
    refine h2 q (fun h0 => ?_) hq'.1
    have h3 : 0 < s.sign * (q : ℝ) := hq'.2
    rw [h0, mul_zero] at h3
    exact lt_irrefl _ h3
  exact ⟨h1.1, h1.2, key .left, key .right⟩

/-- No time interval on the circle. -/
def FreePath (c : Curve) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ r ∈ Ioo s t, c.run r ∈ disc

theorem free_image {x y : ℂ} (h : Ends (x, y)) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (hl : noRealInterval c .left) (hr : noRealInterval c .right) :
    FreePath (c.map (discChord x y)) := by
  intro s t hs0 hst ht1
  have hcont := continuous_discChord h.1 h.2.1 h.2.2
  have hinj := (injective_discChord h.1 h.2.1 h.2.2).injOn (s := closure half)
  have hne : ¬ c.trace.Subsingleton := fun hh => by
    have := hh (mem_image_of_mem c.run (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ unitInterval))
      (mem_image_of_mem c.run (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ unitInterval))
    exact OnePoint.coe_ne_infty 0 (hc.1.symm.trans (this.trans hc.2.1))
  obtain ⟨hmono, -, hsur, -, -, hrun, -⟩ :=
    N5_4.mapped_prefix_clock isClosed_closure.isCompact hc.2.2 hcont.continuousOn hinj hne
  obtain ⟨s', hs', hss⟩ := exists_between hst
  obtain ⟨t', ht', htt⟩ := exists_between hss
  obtain ⟨u, hu⟩ := hsur ⟨s', hs0.trans hs'.le, hss.le.trans ht1⟩
  obtain ⟨v, hv⟩ := hsur ⟨t', (hs0.trans hs'.le).trans ht'.le, htt.le.trans ht1⟩
  have huv : u < v := hmono.lt_iff_lt.1 (by rw [hu, hv]; exact ht')
  have h1 := E3.no_bdry_arc hs hc.2.2 hl hr u.2.1 huv v.2.2
  push Not at h1
  obtain ⟨w, hw, hwh⟩ := h1
  let w' : unitInterval := ⟨w, u.2.1.trans hw.1, hw.2.trans v.2.2⟩
  have e := hrun w'
  have h2 := hmono.monotone (show u ≤ w' from hw.1)
  have h3 := hmono.monotone (show w' ≤ v from hw.2)
  rw [hu] at h2
  rw [hv] at h3
  exact ⟨_, ⟨hs'.trans_le h2, lt_of_le_of_lt h3 htt⟩,
    e ▸ (discChord_chart h.1 h.2.1 h.2.2).1.1.2.2.1.mapsTo hwh⟩

theorem fresh_free : FreshFact fun e h => ∀ i, FreePath (fan0 e h i) := by
  intro μ hμ hd
  let Q : Curve → Prop := fun c => c.Simple ∧ halfChord c ∧
    noRealInterval c .left ∧ noRealInterval c .right
  let N := toMeasurable (chordal 4 lineWord) {c | ¬ Q c}
  have hN0 : chordal 4 lineWord N = 0 := (measure_toMeasurable _).trans (ae_iff.1 ae_no_interval)
  have h1 : ∀ k, ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), Q (halfPath (w.2, (w.1.1, w.1.2 k))) := by
    intro k
    have := ae_random μ (e := fun e => (e.1, e.2 k))
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) (S := Prod.snd ⁻¹' N)
      (measurable_snd (measurableSet_toMeasurable _ _))
      fun ω => measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with w hw
    by_contra hn
    exact hw (subset_toMeasurable _ _ hn)
  have h2 : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), DenseList w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hd
  filter_upwards [ae_all_iff.2 h1, h2] with w h1 h2 i
  have hE := h2.1.ends i
  unfold fan0
  rw [branch_eq hE]
  exact free_image hE (h1 i).1 (h1 i).2.1 (h1 i).2.2.1 (h1 i).2.2.2

/-- A path which meets a crosscut of the fan runs through it (p. 102). -/
theorem runs_through {U : Window} {p : ℕ → Curve} (hO : IsOpen (onSphere U))
    (hc : S10.FanCrosscuts U p)
    (hp : ∀ i, (p i).Simple ∧ (p i).start ∈ frontier (onSphere U) ∧
      (p i).finish ∈ frontier (onSphere U) ∧ (p i).trace ⊆ closure (onSphere U))
    (hm : ∀ i j, S10.MeetsOnlyOnCommonPrefix (p i) (p j)) (i : ℕ) {a : Curve}
    (ha : a ∈ S10.fanExcursions U p) (hne : ((p i).trace ∩ a.openTrace).Nonempty) :
    ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ (p i).part s t = a := by
  obtain ⟨_, ⟨r, hr, rfl⟩, hra⟩ := hne
  have hrU := (hc.1 a ha).2.1 hra
  obtain ⟨b, hb, hrb⟩ := P222.exists_excursion hO (hp i).1 (hp i).2.1 (hp i).2.2.1 (hp i).2.2.2 hr hrU
  have hbf : b ∈ S10.fanExcursions U p := ⟨i, hb⟩
  have htr : b.trace = a.trace := (hc.2.1 b hbf a ha).resolve_right fun hd =>
    Set.disjoint_left.1 hd hrb hra
  obtain ⟨s, t, hs, hst, ht, eb, b0, b1, bo⟩ := hb
  obtain ⟨j, u, v, hu, huv, hv, ea, a0, a1, ao⟩ := ha
  have hrst : r ∈ Ioo s t := by
    rw [eb, P222.openTrace_part (hp i).1 hs hst ht] at hrb
    obtain ⟨r', hr', e⟩ := hrb
    rwa [← (hp i).1 ⟨hs.trans hr'.1.le, hr'.2.le.trans ht⟩ hr e]
  obtain ⟨q, hq, hqe⟩ : ∃ q ∈ Ioo u v, (p j).run q = (p i).run r := by
    rw [ea, P222.openTrace_part (hp j).1 hu huv hv] at hra; exact hra
  have hqI : q ∈ unitInterval := ⟨hu.trans hq.1.le, hq.2.le.trans hv⟩
  have hpre := P222.common_prefix_eq (hp i).1 (hp j).1 (hm i j) hr hqI hqe.symm
  have hst0 : b.start = a.start := by
    have h1 : a.start ∈ ((p i).part 0 r).trace := by
      rw [hpre, N15_1.trace_part _ le_rfl hqI.1 hqI.2, ea, N31_6.start_part]
      exact mem_image_of_mem _ ⟨hu, hq.1.le⟩
    rw [N15_1.trace_part _ le_rfl hr.1 hr.2] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    have h2 : a.start ∈ b.trace := htr ▸ mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩
    rw [eb, N15_1.trace_part _ hs hst.le ht] at h2
    obtain ⟨w', hw', hwe'⟩ := h2
    have hww : w = w' := (hp i).1 ⟨hw.1, hw.2.trans hr.2⟩ ⟨hs.trans hw'.1, hw'.2.trans ht⟩
      (hwe.trans hwe'.symm)
    subst hww
    have hws : w = s := by
      by_contra hne
      have hin : (p i).run w ∈ onSphere U := bo (by
        rw [eb, P222.openTrace_part (hp i).1 hs hst ht]
        exact mem_image_of_mem _ ⟨lt_of_le_of_ne hw'.1 (Ne.symm hne), hw.2.trans_lt hrst.2⟩)
      rw [hwe] at hin
      rw [hO.frontier_eq] at a0
      exact a0.2 hin
    rw [eb, N31_6.start_part, ← hws]; exact hwe
  have hbs : b.Simple := eb ▸ N4_5B.simple_part (hp i).1 hs hst ht
  have has : a.Simple := ea ▸ N4_5B.simple_part (hp j).1 hu huv hv
  exact ⟨s, t, hs, hst, ht, eb ▸ N44_1Fin.BacAux.simple_same hbs has htr hst0⟩

/-- **The sampled fan is a geometric fan.** -/
theorem fresh_geometric (h65 : S10.L6_5_crosscuts) :
    FreshFact fun e h => GeometricFan dWin (pt e.1) (fan0 e h) := by
  intro μ hμ hd
  filter_upwards [fan_all h65 μ hd, fresh_free μ hμ hd,
    Measure.quasiMeasurePreserving_fst.ae hd] with w h1 h2 h3
  obtain ⟨H, hcr, hdn⟩ := h1
  have hK := H.disk
  have hO : IsOpen (onSphere dWin) := by rw [S10.onSphere_dWin]; exact SphereRiemann.isRegion_disc.1
  have hord := ordinary_of_good h3.1 h3.2
  have hb : ∀ i, (fan0 w.1 w.2 i).Simple ∧ (fan0 w.1 w.2 i).start = pt w.1.1 ∧
      (fan0 w.1 w.2 i).finish ∈ frontier (onSphere dWin) ∧
      (fan0 w.1 w.2 i).trace ⊆ closure (onSphere dWin) := fun i =>
    ⟨hK.facts.simple i, hK.start i, hK.finish i ▸ (hord.2.2.1 i).1, by
      rw [S10.onSphere_dWin]; exact hK.inside i⟩
  refine ⟨hord.1, S10.round_isJordanWindow, hcr, hdn, hb, hK.facts.meets,
    fun i a ha hne => runs_through hO hcr
      (fun i => ⟨(hb i).1, (hb i).2.1 ▸ hord.1, (hb i).2.2⟩) hK.facts.meets i ha hne, ?_⟩
  intro i s t hs hst ht
  rw [S10.onSphere_dWin]; exact h2 i s t hs hst ht

end CriticalFK.P227
#print axioms CriticalFK.P227.fresh_geometric
