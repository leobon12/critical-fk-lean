import CriticalFK.S44StatementsMap
import CriticalFK.P202Measurable

/-! P462, 1: good samples, and the calculus of the slow time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

/-- What is used of almost every sample. -/
structure Ok (h : HField) : Prop where
  sc : Continuous (slow h)
  s0 : slow h 0 = 0
  im : ∀ r, 0 ≤ (slow h r).im
  far : Tendsto (fun r => pt (slow h r)) atTop (𝓝 pole)
  tc : Continuous (slowTrunk h)
  loop : ∀ n, Met h n → 0 < contact h n ∧ trunkAt h (contact h n) ∈ ring h n ∧
    loopRun h n 0 = trunkAt h (contact h n) ∧ loopRun h n 1 = loopRun h n 0 ∧ InjOn (loopRun h n) (Ico 0 1) ∧
    loopRun h n '' Icc 0 1 = ring h n ∧ ∀ z ∈ filling h n, Winds (fun q : ℝ≥0 => loopRun h n q) 0 1 z (turn h n)
  trunk : Continuous (trunkAt h)
  jordan : ∀ n, S10.CellIndex dWin (loopLayer h) n → S10.IsJordanWindow (S10.cell dWin (loopLayer h) n) ∧
    closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D
  sep : ∀ n m, S10.CellIndex dWin (loopLayer h) n → S10.CellIndex dWin (loopLayer h) m → n ≠ m →
    Disjoint (closure (points (S10.cell dWin (loopLayer h) n))) (closure (points (S10.cell dWin (loopLayer h) m)))

theorem ae_ok (h1 : Q13_trunk) (h2 : Q13_loops) (h4 : Q13_slow) : ∀ᵐ h ∂zeroLaw, Ok h := by
  filter_upwards [h1.2.2.2, h2.2, h4] with h a b d
  exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2, a.2.2.1, fun n hn => (b.2.1 n hn).2, b.2.2.1⟩

variable {h : HField}

theorem ne_one {w : ℂ} (hw : w ∈ IGBlueprint.D) : (1 : ℂ) - w ≠ 0 := by
  intro e
  have : w = 1 := (sub_eq_zero.1 e).symm
  subst this
  simp [IGBlueprint.D] at hw

theorem toHalf_cont : ContinuousOn toHalf IGBlueprint.D := by
  unfold toHalf
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ne_one hw

theorem toHalf_inj : InjOn toHalf IGBlueprint.D := by
  intro w hw w' hw' e
  unfold toHalf at e
  rw [div_eq_div_iff (ne_one hw) (ne_one hw')] at e
  have h2 : (4 * Complex.I) * (w - w') = 0 := by linear_combination e
  have h3 : (4 * Complex.I : ℂ) ≠ 0 := by simp
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)

/-- The closure of a filling is the image of the closure of the cell. -/
theorem clos_filling (H : Ok h) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    closure (filling h n) = toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) := by
  obtain ⟨hJ, hD⟩ := H.jordan n hn
  refine subset_antisymm ?_ ?_
  · refine closure_minimal (image_mono subset_closure) ?_
    exact ((hJ.2.isCompact_closure).image_of_continuousOn (toHalf_cont.mono hD)).isClosed
  · exact (toHalf_cont.mono hD).image_closure

theorem ring_sub (n : ℕ) : ring h n ⊆ closure (filling h n) := frontier_subset_closure

theorem Ok.same (H : Ok h) {n m : ℕ} (hn : Met h n) (hm : Met h m) {z : ℂ} (h1 : z ∈ ring h n) (h2 : z ∈ ring h m) :
    n = m := by
  by_contra hne
  have a1 := ring_sub n h1
  have a2 := ring_sub m h2
  rw [clos_filling H hn.1] at a1
  rw [clos_filling H hm.1] at a2
  obtain ⟨w, hw, e⟩ := a1
  obtain ⟨w', hw', e'⟩ := a2
  have : w = w' := toHalf_inj ((H.jordan n hn.1).2 hw) ((H.jordan m hm.1).2 hw') (e.trans e'.symm)
  exact disjoint_left.1 (H.sep n m hn.1 hm.1 hne) hw (this ▸ hw')

theorem Ok.contact_inj (H : Ok h) {n m : ℕ} (hn : Met h n) (hm : Met h m) (e : contact h n = contact h m) : n = m :=
  H.same hn hm (H.loop n hn).2.1 (e ▸ (H.loop m hm).2.1)

theorem index_mem {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    S10.rationalPoint n ∈ points (S10.cell dWin (loopLayer h) n) := by
  rw [P202.cell_of_index hn]
  have : S10.rationalPoint n ∈ points (P202.offL dWin (loopLayer h)) := by rw [P202.points_offL]; exact hn.1
  exact mem_connectedComponentIn this

theorem filling_ne {n : ℕ} (hn : Met h n) : (filling h n).Nonempty := ⟨_, mem_image_of_mem _ (index_mem hn.1)⟩

/-! ## Slow time -/

theorem summable_pause : Summable pauseLen := by
  have := (summable_geometric_two).mul_left (1 / 2 : ℝ)
  refine this.congr fun n => ?_
  simp [pauseLen, pow_succ']

theorem summable_ite (p : ℕ → Prop) [DecidablePred p] : Summable fun n => if p n then pauseLen n else 0 :=
  Summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [(pauseLen_pos n).le])
    (fun n => by split_ifs <;> simp [(pauseLen_pos n).le]) summable_pause

theorem tsum_le {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ n, p n → q n) :
    (∑' n, if p n then pauseLen n else 0) ≤ ∑' n, if q n then pauseLen n else 0 :=
  (summable_ite p).tsum_le_tsum (fun n => by
    by_cases h : p n
    · simp [h, hpq n h]
    · simp only [h, ite_false]; split_ifs <;> simp [(pauseLen_pos n).le]) (summable_ite q)

theorem tsum_nn (p : ℕ → Prop) [DecidablePred p] : 0 ≤ ∑' n, if p n then pauseLen n else 0 :=
  tsum_nonneg fun n => by split_ifs <;> simp [(pauseLen_pos n).le]

theorem tsum_one (p : ℕ → Prop) [DecidablePred p] : (∑' n, if p n then pauseLen n else 0) ≤ 1 := by
  have h1 : ∑' n, pauseLen n = 1 := by
    refine Eq.trans (tsum_congr fun n => ?_) (tsum_geometric_two' (1 : ℝ))
    simp [pauseLen, pow_succ', div_eq_mul_inv]
  have h2 := tsum_le (p := p) (q := fun _ => True) fun _ _ => trivial
  simpa [h1] using h2

theorem before_le (h : HField) (u : ℝ≥0) : slowBefore h u ≤ slowAfter h u :=
  add_le_add le_rfl (tsum_le fun _ hn => ⟨hn.1, hn.2.le⟩)

theorem after_lt_before {u v : ℝ≥0} (huv : u < v) : slowAfter h u < slowBefore h v :=
  add_lt_add_of_lt_of_le (NNReal.coe_lt_coe.2 huv) (tsum_le fun _ hn => ⟨hn.1, hn.2.trans_lt huv⟩)

theorem after_mono : StrictMono (slowAfter h) := fun _ v huv => (after_lt_before huv).trans_le (before_le h v)

theorem le_before (h : HField) (u : ℝ≥0) : (u : ℝ) ≤ slowBefore h u := le_add_of_nonneg_right (tsum_nn _)
theorem le_after (h : HField) (u : ℝ≥0) : (u : ℝ) ≤ slowAfter h u := le_add_of_nonneg_right (tsum_nn _)
theorem after_le (h : HField) (u : ℝ≥0) : slowAfter h u ≤ u + 1 := add_le_add le_rfl (tsum_one _)
theorem before_nn (h : HField) (u : ℝ≥0) : 0 ≤ slowBefore h u := u.2.trans (le_before h u)
theorem after_nn (h : HField) (u : ℝ≥0) : 0 ≤ slowAfter h u := u.2.trans (le_after h u)

theorem before_zero (h : HField) : slowBefore h 0 = 0 := by simp [slowBefore]

theorem after_right (h : HField) (u : ℝ≥0) : Tendsto (slowAfter h) (𝓝[>] u) (𝓝 (slowAfter h u)) := by
  unfold slowAfter
  refine ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds).add ?_
  refine tendsto_tsum_of_dominated_convergence (bound := pauseLen) summable_pause (fun n => ?_)
    (Eventually.of_forall fun v n => ?_)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hc : contact h n ≤ u
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simp [hc, hc.trans (le_of_lt hv)]
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hc))] with v hv
      simp [hc, not_le.2 (mem_Iio.1 hv)]
  · split_ifs <;> simp [abs_of_pos (pauseLen_pos n), (pauseLen_pos n).le]

theorem before_left (h : HField) (u : ℝ≥0) : Tendsto (slowAfter h) (𝓝[<] u) (𝓝 (slowBefore h u)) := by
  unfold slowAfter slowBefore
  refine ((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds).add ?_
  refine tendsto_tsum_of_dominated_convergence (bound := pauseLen) summable_pause (fun n => ?_)
    (Eventually.of_forall fun v n => ?_)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hc : contact h n < u
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with v hv
      simp [hc, (mem_Ioi.1 hv).le]
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simp [hc, not_le.2 (lt_of_lt_of_le hv (not_lt.1 hc))]
  · split_ifs <;> simp [abs_of_pos (pauseLen_pos n), (pauseLen_pos n).le]

theorem st_ne (h : HField) (r : ℝ≥0) : {u : ℝ≥0 | (r : ℝ) ≤ slowAfter h u}.Nonempty := ⟨r, le_after h r⟩

theorem le_after_st (h : HField) (r : ℝ≥0) : (r : ℝ) ≤ slowAfter h (slowTrunk h r) := by
  refine ge_of_tendsto (after_right h (slowTrunk h r)) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  obtain ⟨w, hw, hwv⟩ := exists_lt_of_csInf_lt (st_ne h r) hv
  exact le_trans hw (after_mono.monotone hwv.le)

theorem st_le {r v : ℝ≥0} : slowTrunk h r ≤ v ↔ (r : ℝ) ≤ slowAfter h v :=
  ⟨fun H => (le_after_st h r).trans (after_mono.monotone H), fun H => csInf_le (OrderBot.bddBelow _) H⟩

theorem before_st_le (h : HField) (r : ℝ≥0) : slowBefore h (slowTrunk h r) ≤ r := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ slowTrunk h r) with e | e
  · rw [← e, show slowBefore h ⊥ = 0 from before_zero h]; exact r.2
  · have : (𝓝[<] (slowTrunk h r)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, e⟩
    refine le_of_tendsto (before_left h (slowTrunk h r)) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (not_le.1 fun k => absurd (st_le.2 k) (not_le.2 hv)).le

theorem st_eq {r u : ℝ≥0} (h1 : slowBefore h u ≤ r) (h2 : (r : ℝ) ≤ slowAfter h u) : slowTrunk h r = u := by
  refine le_antisymm (st_le.2 h2) (not_lt.1 fun k => ?_)
  exact absurd ((le_after_st h r).trans_lt (after_lt_before k)) (not_lt.2 h1)

theorem st_mono (h : HField) : Monotone (slowTrunk h) := fun _ s hrs =>
  st_le.2 ((NNReal.coe_le_coe.2 hrs).trans (le_after_st h s))

theorem st_zero (h : HField) : slowTrunk h 0 = 0 := st_eq (by rw [before_zero]; simp) (after_nn h 0)

theorem st_tendsto (h : HField) : Tendsto (slowTrunk h) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b + 1)] with r hr
  have h1 := (le_after_st h r).trans (after_le h _)
  have h2 : (b : ℝ) + 1 ≤ r := by exact_mod_cast hr
  exact NNReal.coe_le_coe.1 (by linarith)

/-- A loop spends its own time. -/
theorem Ok.after_eq (H : Ok h) {n : ℕ} (hn : Met h n) :
    slowAfter h (contact h n) = slowBefore h (contact h n) + pauseLen n := by
  unfold slowAfter slowBefore
  rw [add_assoc]
  congr 1
  have e : ∀ m, (if Met h m ∧ contact h m ≤ contact h n then pauseLen m else 0) =
      (if Met h m ∧ contact h m < contact h n then pauseLen m else 0) + if m = n then pauseLen n else 0 := by
    intro m
    by_cases hm : m = n
    · subst hm; simp [hn]
    · by_cases hM : Met h m
      · have : contact h m ≠ contact h n := fun e => hm (H.contact_inj hM hn e)
        simp [hm, hM, le_iff_lt_or_eq, this]
      · simp [hm, hM]
  rw [tsum_congr e, Summable.tsum_add (summable_ite _) (hasSum_ite_eq n _).summable, tsum_ite_eq]

theorem after_eq_of_not {u : ℝ≥0} (hu : ¬ ∃ n, Met h n ∧ contact h n = u) : slowAfter h u = slowBefore h u := by
  unfold slowAfter slowBefore
  congr 1
  refine tsum_congr fun m => ?_
  by_cases hM : Met h m
  · have : contact h m ≠ u := fun e => hu ⟨m, hM, e⟩
    simp [hM, le_iff_lt_or_eq, this]
  · simp [hM]

theorem Ok.slow_loop (H : Ok h) {n : ℕ} (hn : Met h n) {r : ℝ≥0} (hr : slowTrunk h r = contact h n) :
    slow h r = loopRun h n ((r - slowBefore h (contact h n)) / pauseLen n) := by
  have hex : ∃ m, Met h m ∧ contact h m = slowTrunk h r := ⟨n, hn, hr.symm⟩
  have e : Nat.find hex = n := H.contact_inj (Nat.find_spec hex).1 hn ((Nat.find_spec hex).2.trans hr)
  unfold slow
  simp only
  rw [dite_eq_left hex, e, hr]

theorem slow_trunk {r : ℝ≥0} (hr : ¬ ∃ n, Met h n ∧ contact h n = slowTrunk h r) :
    slow h r = trunkAt h (slowTrunk h r) := by
  unfold slow
  simp only
  rw [dite_eq_right hr]

/-- At the ends of the pauses the path is on the trunk. -/
theorem Ok.slow_end (H : Ok h) {r u : ℝ≥0} (hr : (r : ℝ) = slowBefore h u ∨ (r : ℝ) = slowAfter h u) :
    slow h r = trunkAt h u := by
  have hu : slowTrunk h r = u := by
    rcases hr with e | e
    · exact st_eq e.ge (e.le.trans (before_le h u))
    · exact st_eq ((before_le h u).trans e.ge) e.le
  by_cases hex : ∃ n, Met h n ∧ contact h n = u
  · obtain ⟨n, hn, rfl⟩ := hex
    rw [H.slow_loop hn hu]
    obtain ⟨-, -, h0, h1, -⟩ := H.loop n hn
    rcases hr with e | e
    · rw [e, sub_self, zero_div, h0]
    · rw [e, H.after_eq hn, add_sub_cancel_left, div_self (pauseLen_pos n).ne', h1, h0]
  · rw [slow_trunk (by rwa [hu]), hu]

end CriticalFK.P462
