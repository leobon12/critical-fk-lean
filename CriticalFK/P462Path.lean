import CriticalFK.P462Read

/-! P462, 9: the boundary charts of the loops and the path in slow time are measurable, on a space of good samples. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {Ω : Type} [MeasurableSpace Ω] {H : Ω → HField}

theorem Rd.base (R : Rd H) (n : ℕ) : Measurable fun ω => base (H ω) n := by
  refine meas_cases (E := fun m => {ω | S05.rationalPoint m ∈ filling (H ω) n} ∩
      ⋂ k : ℕ, {ω | k < m → S05.rationalPoint k ∉ filling (H ω) n})
    (F := fun m _ => S05.rationalPoint m) (g := fun _ => S05.rationalPoint 0) (fun m => ?_) (fun _ => measurable_const)
    measurable_const (fun m ω hm => ?_) fun ω hm => ?_
  · refine (R.mem n _).inter (MeasurableSet.iInter fun k => ?_)
    by_cases hk : k < m
    · simp only [hk, true_imp_iff]; exact (R.mem n _).compl
    · simp only [hk, false_imp_iff]; exact MeasurableSet.univ
  · have h2 : ∀ k < m, S05.rationalPoint k ∉ filling (H ω) n := fun k => mem_iInter.1 hm.2 k
    have hx : ∃ k, S05.rationalPoint k ∈ filling (H ω) n := ⟨m, hm.1⟩
    show S05.rationalPoint (S05.firstProbe _) = _
    unfold S05.firstProbe
    rw [dite_eq_left hx, (Nat.find_eq_iff hx).2 ⟨hm.1, h2⟩]
  · have hx : ¬ ∃ k, S05.rationalPoint k ∈ filling (H ω) n := fun hx =>
      hm (Nat.find hx) ⟨Nat.find_spec hx, mem_iInter.2 fun k hk => Nat.find_min hx hk⟩
    show S05.rationalPoint (S05.firstProbe _) = _
    unfold S05.firstProbe
    rw [dite_eq_right hx]

theorem circ_norm (a : ℝ) : ‖S04.circleFrom 1 a‖ = 1 := by
  unfold S04.circleFrom
  rw [one_mul, Complex.norm_exp_ofReal_mul_I]

theorem circ_cont : Continuous (S04.circleFrom 1) := by unfold S04.circleFrom; fun_prop

theorem circ_add (a b : ℝ) : S04.circleFrom (S04.circleFrom 1 a) b = S04.circleFrom 1 (a + b) := by
  unfold S04.circleFrom
  rw [one_mul, one_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The boundary values of the chart of a loop. -/
def rim (h : HField) (n : ℕ) (a : ℝ) : ℂ := if Met h n then loopChart h n (S04.circleFrom 1 a) else 0

theorem rim_cont {h : HField} (O : Ok h) (n : ℕ) : Continuous (rim h n) := by
  unfold rim
  by_cases hn : Met h n
  · simp only [hn, ite_true]
    exact (chart_spec O hn.1).1.comp_continuous circ_cont fun a => by simp [circ_norm]
  · simp only [hn, ite_false]; exact continuous_const

theorem Rd.rim (R : Rd H) (n : ℕ) (a : ℝ) : Measurable fun ω => rim (H ω) n a := by
  let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1 + 1)
  have hr : ∀ k, 0 ≤ r k ∧ r k < 1 := fun k => by
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1 + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 1 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact ⟨by show 0 ≤ 1 - _; linarith, by show 1 - _ < 1; linarith⟩
  have hr1 : Tendsto r atTop (𝓝 1) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    simp [r]
  refine measurable_of_tendsto_metrizable (f := fun k ω => if Met (H ω) n then
    MoT.S05M2.rmap (win (filling (H ω) n)) (P462.base (H ω) n) ((r k : ℂ) * S04.circleFrom 1 a) else 0) (fun k => ?_) ?_
  · refine Measurable.ite (R.met n) ?_ measurable_const
    have h1 : Measurable fun ω => ((win (filling (H ω) n), P462.base (H ω) n, (r k : ℂ) * S04.circleFrom 1 a) :
        Window × ℂ × ℂ) := (R.window n).prodMk ((R.base n).prodMk measurable_const)
    exact Measurable.comp (g := fun p : Window × ℂ × ℂ => MoT.S05M2.rmap p.1 p.2.1 p.2.2) MoT.S05M2.measurable_rmap h1
  · refine tendsto_pi_nhds.2 fun ω => ?_
    unfold P462.rim
    by_cases hn : Met (H ω) n
    · simp only [hn, ite_true]
      obtain ⟨h1, h2⟩ := chart_spec (R.ok ω) hn.1
      have hb : ∀ k, (r k : ℂ) * S04.circleFrom 1 a ∈ Metric.ball (0 : ℂ) 1 := fun k => by
        rw [mem_ball_zero_iff, norm_mul, circ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr k).1]
        exact (hr k).2
      have h3 : Tendsto (fun k => (r k : ℂ) * S04.circleFrom 1 a) atTop (𝓝[Metric.closedBall 0 1] (S04.circleFrom 1 a)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => Metric.ball_subset_closedBall (hb k)⟩
        have h4 := ((Complex.continuous_ofReal.tendsto 1).comp hr1).mul_const (S04.circleFrom 1 a)
        rw [Complex.ofReal_one, one_mul] at h4
        exact h4
      have h5 := (h1 (S04.circleFrom 1 a) (by simp [circ_norm])).tendsto.comp h3
      exact h5.congr fun k => h2 (hb k)
    · simp only [hn, ite_false]; exact tendsto_const_nhds

/-- The first contact, in the parameter of the circle. -/
def prim (h : HField) (n : ℕ) : ℝ :=
  sInf {a : ℝ | a ∈ Icc 0 1 ∧ loopChart h n (S04.circleFrom 1 a) = trunkAt h (contact h n)}

theorem prim_le {h : HField} {n : ℕ} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (e : loopChart h n (S04.circleFrom 1 a) = trunkAt h (contact h n)) : prim h n ≤ a := by
  unfold prim
  refine csInf_le ⟨0, ?_⟩ ⟨ha, e⟩
  rintro b ⟨hb, -⟩
  exact hb.1

theorem prim_spec {h : HField} (O : Ok h) {n : ℕ} (hn : Met h n) :
    prim h n ∈ Icc (0 : ℝ) 1 ∧ loopChart h n (S04.circleFrom 1 (prim h n)) = trunkAt h (contact h n) := by
  have hr : (fun a => loopChart h n (S04.circleFrom 1 a)) = rim h n := by funext a; unfold rim; rw [ite_eq_left hn]
  have hcl : IsClosed {a : ℝ | a ∈ Icc 0 1 ∧ loopChart h n (S04.circleFrom 1 a) = trunkAt h (contact h n)} := by
    refine isClosed_Icc.inter (isClosed_eq ?_ continuous_const)
    rw [hr]; exact rim_cont O n
  have h0 : loopChart h n (S04.circleFrom 1 (prim h n)) = trunkAt h (contact h n) := by
    have := (O.loop n hn).2.2.1
    unfold loopRun at this
    rw [mul_zero, show S04.circleFrom (S05.primePreimage (loopChart h n) (trunkAt h (contact h n))) 0 =
      S05.primePreimage (loopChart h n) (trunkAt h (contact h n)) by simp [S04.circleFrom]] at this
    exact this
  have hne : {a : ℝ | a ∈ Icc 0 1 ∧ loopChart h n (S04.circleFrom 1 a) = trunkAt h (contact h n)}.Nonempty := by
    by_contra hc
    have he := not_nonempty_iff_eq_empty.1 hc
    have : prim h n = 0 := by unfold prim; rw [he, Real.sInf_empty]
    rw [this] at h0
    exact hc ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  exact hcl.csInf_mem hne ⟨0, fun a ha => ha.1.1⟩

theorem Rd.prim (R : Rd H) (n : ℕ) : Measurable fun ω => if Met (H ω) n then prim (H ω) n else 0 := by
  refine measurable_of_Iic fun t => ?_
  by_cases ht : 0 ≤ t
  · let X : Ω → ℝ≥0 → ℝ := fun ω u => ‖P462.rim (H ω) n u - trunkAt (H ω) (S44.contact (H ω) n)‖
    have hX := meas_zero (X := X) (fun ω => ((((rim_cont (R.ok ω) n).comp NNReal.continuous_coe).sub continuous_const).norm))
      (fun ω u => norm_nonneg _) (fun u => ((R.rim n u).sub (R.trunk_at (R.contact n))).norm) (min ⟨t, ht⟩ 1)
    refine (congrArg MeasurableSet ?_).mp ((R.met n).compl.union ((R.met n).inter hX))
    ext ω
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic]
    by_cases hn : Met (H ω) n
    · simp only [hn, not_true, false_or, true_and, ite_true]
      have hz : ∀ u : ℝ≥0, X ω u = 0 ↔ loopChart (H ω) n (S04.circleFrom 1 u) = trunkAt (H ω) (S44.contact (H ω) n) := by
        intro u
        show ‖P462.rim (H ω) n u - _‖ = 0 ↔ _
        rw [norm_eq_zero, sub_eq_zero]; unfold P462.rim; rw [ite_eq_left hn]
      constructor
      · rintro ⟨u, hu, k⟩
        have h1 : (u : ℝ) ≤ t := (hu.trans (min_le_left _ _) : u ≤ ⟨t, ht⟩)
        have h2 : (u : ℝ) ≤ 1 := by exact_mod_cast hu.trans (min_le_right _ _)
        exact (prim_le ⟨u.2, h2⟩ ((hz u).1 k)).trans h1
      · intro k
        obtain ⟨h1, h2⟩ := prim_spec (R.ok ω) hn
        refine ⟨⟨P462.prim (H ω) n, h1.1⟩, le_min k (NNReal.coe_le_coe.1 h1.2), (hz _).2 h2⟩
    · simp [hn, ht]
  · refine (congrArg MeasurableSet ?_).mp MeasurableSet.empty
    ext ω
    simp only [mem_empty_iff_false, mem_preimage, mem_Iic, false_iff]
    split_ifs with hn
    · exact fun k => ht ((prim_spec (R.ok ω) hn).1.1.trans k)
    · exact ht

theorem Rd.turn (R : Rd H) (n : ℕ) : Measurable fun ω => (S44.turn (H ω) n : ℝ) := by
  have h1 : Measurable fun ω => S44.turn (H ω) n := by
    unfold S44.turn
    exact Measurable.ite (measurableSet_lt measurable_const ((P202.measurable_label_apply n).comp R.layer))
      measurable_const measurable_const
  exact (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp h1

theorem run_eq {h : HField} {n : ℕ} (hn : Met h n) (q : ℝ) : loopRun h n q = rim h n (prim h n + turn h n * q) := by
  unfold rim
  rw [ite_eq_left hn, ← circ_add]
  rfl

theorem Rd.run (R : Rd H) (n : ℕ) {q : Ω → ℝ} (hq : Measurable q) :
    Measurable fun ω => if Met (H ω) n then loopRun (H ω) n (q ω) else 0 := by
  have h := meas_at (X := fun ω a => P462.rim (H ω) n a) (fun ω => rim_cont (R.ok ω) n) (R.rim n)
    ((R.prim n).add ((R.turn n).mul hq))
  refine (congrArg Measurable ?_).mp h
  funext ω
  by_cases hn : Met (H ω) n
  · simp only [hn, ite_true, Pi.add_apply, Pi.mul_apply]; exact (run_eq hn _).symm
  · simp only [hn, ite_false]; unfold P462.rim; rw [ite_eq_right hn]

/-- **The path in slow time is measurable.** -/
theorem Rd.slow (R : Rd H) {r : Ω → ℝ≥0} (hr : Measurable r) : Measurable fun ω => slow (H ω) (r ω) := by
  refine meas_cases (E := fun n => {ω | Met (H ω) n} ∩ {ω | S44.contact (H ω) n = slowTrunk (H ω) (r ω)})
    (F := fun n ω => if Met (H ω) n then loopRun (H ω) n (((r ω : ℝ) - slowBefore (H ω) (S44.contact (H ω) n)) / pauseLen n) else 0)
    (g := fun ω => trunkAt (H ω) (slowTrunk (H ω) (r ω))) (fun n => ?_) (fun n => ?_) (R.trunk_at (R.st hr)) (fun n ω hn => ?_)
    fun ω hn => ?_
  · exact (R.met n).inter (measurableSet_eq_fun (R.contact n) (R.st hr))
  · exact R.run n (((measurable_coe_nnreal_real.comp hr).sub (R.before (R.contact n))).div_const _)
  · have h1 : Met (H ω) n := hn.1
    rw [ite_eq_left h1]
    exact (R.ok ω).slow_loop h1 (show S44.contact (H ω) n = _ from hn.2).symm
  · exact slow_trunk fun ⟨n, h1, h2⟩ => hn n ⟨h1, h2⟩

end CriticalFK.P462
