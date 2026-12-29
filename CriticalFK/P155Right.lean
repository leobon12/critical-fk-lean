import CriticalFK.P230Path
import CriticalFK.P104Post
import CriticalFK.P104Meas

/-! P155, part 18: the clock is monotone where it matters; the chart of the remaining disk is right continuous in the clock
time, hence measurable at a random time; readouts of charts from a branch. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S07 CriticalFK.P230

variable {d : MarkedD} {g : Geometry}

theorem clock_le (hk : Key d g) {s s' : ℝ≥0} (h : s ≤ s') (h0 : 0 < quantumClock 2 d g s') : quantumClock 2 d g s ≤ quantumClock 2 d g s' := by
  refine le_of_tendsto_of_tendsto (hk s) (hk s') ?_
  filter_upwards [(hk s').eventually (lt_mem_nhds h0), self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  have hf : {n | n ∈ born (posi d g) (rawT d g) s' ∧ size d g n ∈ Ioc ε (2 * ε)}.Finite := by
    by_contra k
    have : cnt (size d g) (born (posi d g) (rawT d g) s') ε = 0 := by unfold cnt; rw [Set.Infinite.ncard k, Nat.cast_zero]
    rw [this, mul_zero] at hε; exact lt_irrefl _ hε
  exact mul_le_mul_of_nonneg_left (cnt_le (born_mono h) hf) (by positivity)

/-- The raw time of a cut is not after the raw time of the clock value of the cut. -/
theorem raw_le_complete (hk : Key d g) {τ t : ℝ≥0} (h0 : 0 < quantumClock 2 d g τ) (ht : t = (quantumClock 2 d g τ).toNNReal)
    (hs : (t : ℝ≥0∞) < duration 2 d g) : τ ≤ completeAt 2 d g t := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 (show (t : ℝ≥0∞) < ⨆ s, ENNReal.ofReal (quantumClock 2 d g s) from hs)
  have hu' : (t : ℝ) < quantumClock 2 d g u := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu; exact Real.lt_toNNReal_iff_coe_lt.1 hu
  refine le_csInf ⟨u, hu'⟩ fun s hs => ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := clock_le hk hlt.le h0
  have h2 : (t : ℝ) < quantumClock 2 d g s := hs
  rw [ht, Real.coe_toNNReal _ h0.le] at h2
  exact absurd (h2.trans_le h1) (lt_irrefl _)

/-- **Right continuity of the chart of the remaining disk.** -/
theorem chart_right (hd : P112.Marks d) (hf : P100.Fair g) {t : ℝ≥0} {tn : ℕ → ℝ≥0} (ht : Tendsto tn atTop (𝓝 t)) (hle : ∀ n, t ≤ tn n)
    (hs : (t : ℝ≥0∞) < duration 2 d g) (hsn : ∀ n, (tn n : ℝ≥0∞) < duration 2 d g) {z : ℂ} (hz : z ∈ points dWin) :
    Tendsto (fun n => componentChart (targetComponent d g (completeAt 2 d g (tn n))) z) atTop
      (𝓝 (componentChart (targetComponent d g (completeAt 2 d g t)) z)) := by
  have hg := hf.1
  have hσ := P104.completeAt_tendsto ht hle hs hsn
  have T := fun s => P112.target_spec hd hg s
  have C : ∀ s, IsComponentChart (targetComponent d g s) (componentChart (targetComponent d g s)) := fun s => by
    have h := P112.comp_chart (P103.pathTo d hg s) (by
      show ‖parentTrace d g (0 * _)‖ = 1
      rw [zero_mul]; exact P112.trace_zero hd hg hf.2) (by rw [P103.range_pathTo]; exact (T s).1)
    exact ⟨h.diff, h.bij⟩
  have hfill := (P104.fill hg hd.1 hd.2.1 hd.2.2 hσ (T _) fun n => T _).2
  set U := targetComponent d g (completeAt 2 d g t) with hUdef
  set Un : ℕ → Set ℂ := fun n => targetComponent d g (completeAt 2 d g (tn n)) with hUndef
  have hsub : ∀ n, Un n ⊆ U := fun n => P103.target_antitone d g (P103.completeAt_mono 2 d g (hle n) (hsn n))
  obtain ⟨hUo, hUc, hUs⟩ := P104.target_open hg (T (completeAt 2 d g t)).1
  have hUD : U ⊆ Metric.ball 0 1 := fun z hz => P104.ball_eq ▸ (hUs hz).1
  have hpr := P112.exists_probe hUo hUc.nonempty
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, rationalPoint (firstProbe U) ∈ Un n := by
    obtain ⟨V, hV, hev⟩ := hfill _ (P104.probe_mem hpr)
    exact eventually_atTop.1 (hev.mono fun n hn => hn (mem_of_mem_nhds hV))
  have q1 := (P104.chart_normal (P103.good_target d hg _) (C (completeAt 2 d g t))).1
  have r1 : ∀ n, P104.NChart (componentChart (Un (n + N))) (inverseChart (componentChart (Un (n + N)))) (Un (n + N)) (rationalPoint (firstProbe U)) := fun n => by
    have h1 := (P104.chart_normal (P103.good_target d hg _) (C (completeAt 2 d g (tn (n + N))))).1
    rwa [P104.probe_eq (hsub (n + N)) hpr (hN _ (Nat.le_add_left N n))] at h1
  have c1 := P104.chart_tendsto q1 r1 hUD (fun n => hsub _) fun q hq => by
    obtain ⟨V, hV, hev⟩ := hfill q hq
    exact ⟨V, hV, (tendsto_add_atTop_nat N).eventually hev⟩
  exact (tendsto_add_atTop_iff_nat N).1 (c1.tendsto_at (by rwa [P104.ptsD] at hz))

/-! ## Readouts of a branch -/

/-- The chart of the `n`-th cut disk. -/
def chC (n : ℕ) (b : CriticalBranch) (z : ℂ) : ℂ := (b.exploration.offspring n).elim 0 fun c => c.chart z
/-- Its clock time. -/
def chT (n : ℕ) (b : CriticalBranch) : ℝ≥0 := (b.exploration.offspring n).elim 0 fun c => c.time
/-- The chart of the remaining disk. -/
def poC (t : ℝ≥0) (b : CriticalBranch) (z : ℂ) : ℂ := (b.exploration.remaining t).elim 0 fun c => c.chart z

theorem meas_expl : Measurable fun b : CriticalBranch => b.exploration := measurable_snd.comp (comap_measurable _)

theorem meas_offspring (n : ℕ) : Measurable fun b : CriticalBranch => b.exploration.offspring n :=
  (measurable_pi_apply n).comp ((measurable_snd.snd.snd.snd.comp (comap_measurable _)).comp meas_expl)

theorem meas_remaining (t : ℝ≥0) : Measurable fun b : CriticalBranch => b.exploration.remaining t :=
  (measurable_pi_apply t).comp ((measurable_snd.snd.snd.fst.comp (comap_measurable _)).comp meas_expl)

theorem meas_pchart (z : ℂ) : Measurable fun c : PinchDisk S05.D => c.chart z :=
  (measurable_pi_apply z).comp (measurable_snd.snd.snd.snd.snd.snd.fst.comp (comap_measurable _))
theorem meas_ptime : Measurable fun c : PinchDisk S05.D => c.time := measurable_snd.fst.comp (comap_measurable _)
theorem meas_cchart (z : ℂ) : Measurable fun c : Component S05.D => c.chart z :=
  (measurable_pi_apply z).comp (measurable_snd.fst.comp (comap_measurable _))

theorem meas_chC (n : ℕ) (z : ℂ) : Measurable fun b => chC n b z := (S06P1.measurable_elim _ (meas_pchart z)).comp (meas_offspring n)
theorem meas_chT (n : ℕ) : Measurable (chT n) := (S06P1.measurable_elim _ meas_ptime).comp (meas_offspring n)
theorem meas_poC (t : ℝ≥0) (z : ℂ) : Measurable fun b => poC t b z := (S06P1.measurable_elim _ (meas_cchart z)).comp (meas_remaining t)

/-- Dyadic times from above. -/
def up (k : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊(k : ℝ≥0) * t⌋₊ : ℝ≥0) + 1) / k

theorem lt_up {k : ℕ} (hk : 0 < k) (t : ℝ≥0) : t < up k t := by
  have h : (0 : ℝ≥0) < k := by exact_mod_cast hk
  unfold up; rw [lt_div_iff₀ h, mul_comm]; exact Nat.lt_floor_add_one _

theorem up_le {k : ℕ} (hk : 0 < k) (t : ℝ≥0) : up k t ≤ t + 1 / k := by
  have h : (0 : ℝ≥0) < k := by exact_mod_cast hk
  unfold up
  rw [div_le_iff₀ h, add_mul, one_div, inv_mul_cancel₀ h.ne', mul_comm t]
  gcongr; exact Nat.floor_le zero_le

theorem up_tendsto (t : ℝ≥0) : Tendsto (fun k : ℕ => up (k + 1) t) atTop (𝓝 t) := by
  have h1 : Tendsto (fun k : ℕ => t + 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => (lt_up k.succ_pos t).le) fun k => by
    have := up_le k.succ_pos t; simpa using this

theorem meas_poC_up (k n : ℕ) (z : ℂ) : Measurable fun b => poC (up k (chT n b)) b z := by
  have hN : Measurable fun b : CriticalBranch => ⌊(k : ℝ≥0) * chT n b⌋₊ := Nat.measurable_floor.comp ((meas_chT n).const_mul _)
  have hj : Measurable fun p : ℕ × CriticalBranch => poC (((p.1 : ℝ≥0) + 1) / k) p.2 z :=
    measurable_from_prod_countable_right fun j => by exact meas_poC (((j : ℝ≥0) + 1) / k) z
  exact hj.comp (hN.prodMk measurable_id)

/-- The chart just after the cut is a limit of charts at countably many times. -/
theorem poC_right (hd : P112.Marks d) (hg : P100.Fair g) (t : ℝ≥0) {z : ℂ} (hz : z ∈ points dWin) :
    Tendsto (fun k : ℕ => poC (up (k + 1) t) (cutReadout 2 (d, g)) z) atTop (𝓝 (poC t (cutReadout 2 (d, g)) z)) := by
  classical
  have e : ∀ u, poC u (cutReadout 2 (d, g)) z =
      if (u : ℝ≥0∞) < duration 2 d g then componentChart (targetComponent d g (completeAt 2 d g u)) z else 0 := fun u => by
    unfold poC
    show Option.elim (if (u : ℝ≥0∞) < duration 2 d g then some (stateAt 2 d g (completeAt 2 d g u)) else none) 0 _ = _
    split_ifs <;> rfl
  simp only [e]
  by_cases h : (t : ℝ≥0∞) < duration 2 d g
  · rw [ite_eq_left h]
    have h1 : Tendsto (fun k : ℕ => ((up (k + 1) t : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) := (ENNReal.continuous_coe.tendsto t).comp (up_tendsto t)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds h))
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    refine (chart_right hd hg ((tendsto_add_atTop_iff_nat N).2 (up_tendsto t)) (fun n => (lt_up (n + N).succ_pos t).le) h
      (fun n => hN _ (Nat.le_add_left N n)) hz).congr fun n => ?_
    rw [ite_eq_left (hN _ (Nat.le_add_left N n))]
  · rw [ite_eq_right h]
    refine tendsto_const_nhds.congr fun k => ?_
    rw [ite_eq_right fun h' => h ((ENNReal.coe_lt_coe.2 (lt_up k.succ_pos t)).trans h')]

end CriticalFK.P155
