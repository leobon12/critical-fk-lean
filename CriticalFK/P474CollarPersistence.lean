import CriticalFK.P474ListClocks
import CriticalFK.P104Geo

/-! An untouched target collar persists beyond the present raw time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem targetCollar_later {d : S05.MarkedD} {g : S05.Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) {s : ℝ≥0} {y : ℂ}
    (hy : ‖y‖ = 1)
    (ha : y ∉ S05.parentTrace d g '' Icc 0 s)
    (hc : S05.targetCollar (S05.targetComponent d g s) y) :
    ∃ r > s, S05.targetCollar (S05.targetComponent d g r) y := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((P104.trace_closed hg s).isOpen_compl.mem_nhds ha)
  have hdis : Disjoint (Metric.closedBall y ε) (S05.parentTrace d g '' Icc 0 s) :=
    disjoint_left.2 fun z hz ht => hball hz ht
  have hcap : P104.cap y ε ⊆ S05.complementAt d g s :=
    P104.disj_compl P104.cap_sub_disk
      (inter_subset_right.trans Metric.ball_subset_closedBall) hdis
  have htarget := P112.target_spec hd hg s
  have hcapU : P104.cap y ε ⊆ S05.targetComponent d g s := by
    apply P104.comp_sub htarget.1 (P104.cap_convex _ _).isPreconnected hcap
    obtain ⟨δ, hδ, hδc⟩ := hc
    obtain ⟨a, ha, ha1⟩ := exists_between
      (max_lt (max_lt one_pos (by linarith : 1 - ε < 1))
        (max_lt one_pos (by linarith : 1 - δ < 1)))
    have he : max 0 (1 - ε) < a := (le_max_left _ _).trans_lt ha
    have hd' : max 0 (1 - δ) < a := (le_max_right _ _).trans_lt ha
    exact ⟨(a : ℂ) * y,
      P104.radial_cap hy hε ((le_max_left _ _).trans he.le) ha1
        ((le_max_right _ _).trans_lt he), hδc a ⟨hd', ha1⟩⟩
  let sn : ℕ → ℝ≥0 := fun n => s + 1 / ((n : ℝ≥0) + 1)
  have hsn : Tendsto sn atTop (𝓝 s) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto sn atTop (𝓝 (s + 0)))
  have hp : ((1 - min ε 1 / 2 : ℝ) : ℂ) * y ∈ P104.cap y ε := by
    have hmin := lt_min hε one_pos
    have hmin₁ := min_le_left ε 1
    have hmin₂ := min_le_right ε 1
    exact P104.radial_cap hy hε (by linarith) (by linarith) (by linarith)
  obtain ⟨V, hV, hfill⟩ := (P104.fill hg hd.1 hd.2.1 hd.2.2 hsn htarget
    (fun n => P112.target_spec hd hg (sn n))).2 _ (hcapU hp)
  have hlater := hsn.eventually (P104.trace_later hg Metric.isClosed_closedBall hdis)
  obtain ⟨n, hn, hn'⟩ := (hfill.and hlater).exists
  have hcapn : P104.cap y ε ⊆ S05.targetComponent d g (sn n) :=
    P104.comp_sub (P112.target_spec hd hg (sn n)).1
      (P104.cap_convex _ _).isPreconnected
      (P104.disj_compl P104.cap_sub_disk
        (inter_subset_right.trans Metric.ball_subset_closedBall) hn')
      ⟨_, hp, hn (mem_of_mem_nhds hV)⟩
  refine ⟨sn n, ?_, ε, hε, fun a ha => hcapn ?_⟩
  · dsimp [sn]
    exact lt_add_of_pos_right _ (by positivity)
  · exact P104.radial_cap hy hε ((le_max_left _ _).trans ha.1.le) ha.2
      ((le_max_right _ _).trans_lt ha.1)

theorem ClockPrefix.target_not_visited {d e : S05.MarkedD} {g h : S05.Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (P : ClockPrefix d e g h s φ) :
    e.2 ∉ S05.parentTrace d g '' Icc 0 s := by
  rintro ⟨r, hr, he⟩
  exact P112.trace_ne P.marks' P.tame' (φ r) ((P.trace r hr.2).trans he)

/-- An initial agreement supplies a longer collar; the inverse-clock infimum
then supplies a prefix whose clock strictly exceeds the requested level. -/
theorem clockPrefix_beyond {d e : S05.MarkedD} {g h : S05.Geometry}
    (H : ∀ s, S05.targetCollar (S05.targetComponent d g s) e.2 →
      ∃ φ, ClockPrefix d e g h s φ)
    {γ : ℝ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S05.duration γ d g)
    (hu : S05.targetCollar (S05.targetComponent d g (S05.completeAt γ d g t)) e.2) :
    ∃ s φ, (t : ℝ) < S05.quantumClock γ d g s ∧ ClockPrefix d e g h s φ := by
  obtain ⟨φ, P⟩ := H _ hu
  obtain ⟨r, hr, hrc⟩ := targetCollar_later P.marks P.tame P.marks'.2.1
    P.target_not_visited hu
  obtain ⟨v, hv⟩ := lt_iSup_iff.1 ht
  have hv' : (t : ℝ) < S05.quantumClock γ d g v := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hv
    exact Real.lt_toNNReal_iff_coe_lt.1 hv
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt
    (show {v | (t : ℝ) < S05.quantumClock γ d g v}.Nonempty from ⟨v, hv'⟩) hr
  obtain ⟨ψ, P'⟩ := H s (targetCollar_mono (P103.target_antitone d g hsr.le) hrc)
  exact ⟨s, ψ, hs, P'⟩

end CriticalFK.P474
