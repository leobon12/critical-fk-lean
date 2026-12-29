import CriticalFK.P114Horizontal
import CriticalFK.P114Thresholds
import CriticalFK.S05Statements5

/-! P114: **U4.5-horizontal from L4.8b**. The horizontal clause is the aperture clause at
the state right after the positive jump, so every positive jump time must be one of the
states of one admissible countable family. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

/-- `q`, then `N, N + 1/2, N + 2/3, ...` -/
def pieces (q : ℝ≥0) (N : ℕ) : ℕ → ℝ≥0
  | 0 => q
  | k + 1 => N + k / (k + 1)

theorem pieces_lt (q : ℝ≥0) (N k : ℕ) (hq : q < N) : pieces q N k < pieces q N (k + 1) := by
  rcases k with _ | k
  · simpa [pieces] using hq
  · simp only [pieces, add_lt_add_iff_left]
    rw [div_lt_div_iff₀ (by positivity) (by positivity), ← NNReal.coe_lt_coe]
    push_cast
    nlinarith

theorem pieces_lt_end (q : ℝ≥0) (N k : ℕ) (hq : q < N) : pieces q N k < N + 1 := by
  rcases k with _ | k
  · exact hq.trans (lt_add_one _)
  · simp only [pieces, add_lt_add_iff_left]
    rw [div_lt_one (by positivity)]
    exact lt_add_one _

theorem le_pieces (q : ℝ≥0) (N k : ℕ) : (N : ℝ≥0) ≤ pieces q N (k + 1) := le_self_add

/-- One admissible state which stops at a given jump: the first jump above `ε` after `q`. -/
theorem exists_state {μ : Measure E} [IsFiniteMeasure μ]
    (hact : ∀ L a b : ℝ≥0, a < b → b ≤ L → ∀ᵐ e ∂μ, Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0)
    (hsel : ∀ T : E → ℝ≥0, Measurable T →
      (∀ᵐ e ∂μ, Survives e (T e) → ∃ i, sideValue (jump e.lengths (T e)) i ≠ 0) →
      ∀ᵐ e ∂μ, Survives e (T e) → SelectedJump e (T e))
    (q : ℝ≥0) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : E → ℝ≥0, ((∃ t, T = fun _ => t) ∨ (IsCompletedLengthStop μ T ∧
      ∀ᵐ e ∂μ, Survives e (T e) → SelectedJump e (T e))) ∧
      (q < N → ((∃ T0 : LengthPath → ℝ≥0, (∀ t, MeasurableSet[prefixSigma t] {z | T0 z ≤ t}) ∧
        T = fun e => T0 e.lengths) ∧ IsCompletedLengthStop μ T ∧
        ∀ᵐ e ∂μ, Survives e (T e) → SelectedJump e (T e)) ∧ ∀ (e : E) (s : ℝ≥0) (i : Bool), s ∈ Ioc q N →
        ε < |sideValue (jump e.lengths s) i| →
        (∀ u ∈ Ioc q (N : ℝ≥0), ∀ j, ε < |sideValue (jump e.lengths u) j| → s ≤ u) → T e = s) := by
  by_cases hq : q < N
  swap
  · exact ⟨fun _ => 0, Or.inl ⟨0, rfl⟩, fun h => absurd h hq⟩
  set c := pieces q N
  have hmono : Monotone c := monotone_nat_of_le_succ fun k => (pieces_lt q N k hq).le
  have hL : ∀ k, c k < N + 1 := fun k => pieces_lt_end q N k hq
  obtain ⟨δ, h0, hδ, hhit⟩ := exists_thresholds μ c (N + 1)
    (fun k => hact (N + 1) (c k) (c (k + 1)) (pieces_lt q N k hq) (hL _).le) hε
  have hstop := measurableSet_firstHit hmono hδ hL
  have hT : Measurable fun e : E => firstHit c δ (N + 1) e.lengths :=
    measurable_of_Iic fun t => measurable_lengths (prefix_le t _ (hstop t))
  have hjump : ∀ᵐ e ∂μ, Survives e (firstHit c δ (N + 1) e.lengths) →
      SelectedJump e (firstHit c δ (N + 1) e.lengths) := by
    refine hsel _ hT ?_
    filter_upwards [hhit] with e h1 hs
    by_cases hne : (hits c δ e.lengths).Nonempty
    · have h3 : firstHit c δ (N + 1) e.lengths = sInf (hits c δ e.lengths) := ite_eq_left hne
      obtain ⟨k, -, i, hi⟩ := sInf_mem_hits hmono hδ e.lengths hne
      rw [h3]
      exact ⟨i, abs_pos.1 ((hδ k).trans hi)⟩
    · have h3 : firstHit c δ (N + 1) e.lengths = N + 1 := ite_eq_right hne
      rw [h3] at hs
      exact absurd (h1 hs) hne
  refine ⟨fun e => firstHit c δ (N + 1) e.lengths, Or.inr ⟨stop_of_prefix μ hstop, hjump⟩,
    fun _ => ⟨⟨⟨firstHit c δ (N + 1), hstop, rfl⟩, stop_of_prefix μ hstop, hjump⟩, ?_⟩⟩
  · intro e s i hs hi hmin
    have hmem : s ∈ hits c δ e.lengths := by
      refine ⟨0, ?_, i, by rw [h0]; exact hi⟩
      simpa [c, pieces] using hs
    have hne : (hits c δ e.lengths).Nonempty := ⟨s, hmem⟩
    have h3 : firstHit c δ (N + 1) e.lengths = sInf (hits c δ e.lengths) := ite_eq_left hne
    dsimp only
    rw [h3]
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) hmem) (le_csInf hne ?_)
    rintro u ⟨k, hk, j, hj⟩
    rcases k with _ | k
    · rw [h0] at hj
      exact hmin u (by simpa [c, pieces] using hk) j hj
    · exact hs.2.trans ((le_pieces q N k).trans hk.1.le)

/-- A jump of a path above `ε` is the first one after a rational time. -/
theorem exists_rat_before (z : LengthPath) {s : ℝ≥0} (hs : 0 < s) (N : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (q : ℝ).toNNReal < s ∧
      ∀ u ∈ Ioc (q : ℝ).toNNReal N, ∀ j, ε < |sideValue (jump z u) j| → s ≤ u := by
  set F : Set ℝ≥0 := Prod.fst '' jumpWindow z N ε ∩ Iio s
  have hF : F.Finite := ((P101.window_finite z N hε).image _).inter_of_left _
  obtain ⟨m, hm, hmF⟩ : ∃ m < s, ∀ u ∈ F, u ≤ m := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨0, hs, by simp [h]⟩
    · obtain ⟨m, hm, hmax⟩ := hF.exists_maximal h
      refine ⟨m, hm.2, fun u hu => ?_⟩
      rcases le_total u m with h1 | h1
      · exact h1
      · exact hmax hu h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hm)
  refine ⟨q, ?_, fun u hu j hj => ?_⟩
  · rw [Real.toNNReal_lt_iff_lt_coe (m.2.trans hq1.le)]; exact hq2
  · by_contra h
    have h1 : u ≤ m := hmF u ⟨⟨(u, j), ⟨⟨(zero_le).trans_lt hu.1, hu.2⟩, hj⟩, rfl⟩, not_le.1 h⟩
    have h2 : m < (q : ℝ).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hq1
    exact absurd (h2.trans hu.1) (not_lt.2 h1)

theorem jump_at_zero (z : LengthPath) (i : Bool) : sideValue (jump z 0) i = 0 := by
  have h : pre z 0 = z.val 0 := by
    unfold pre
    refine leftLim_eq_of_eq_bot _ ?_
    exact nhdsLT_eq_bot_iff.2 (Or.inl isBot_bot)
  unfold jump
  rw [h, sub_self]
  cases i <;> rfl

/-- A stopping time of the lengths alone which stops at a cut when it survives. -/
def JumpStop (μ : Measure E) (T : E → ℝ≥0) : Prop :=
  (∃ T0 : LengthPath → ℝ≥0, (∀ t, MeasurableSet[prefixSigma t] {z | T0 z ≤ t}) ∧
    T = fun e => T0 e.lengths) ∧ IsCompletedLengthStop μ T ∧
    ∀ᵐ e ∂μ, Survives e (T e) → SelectedJump e (T e)

/-- **One admissible family contains every time of a cut before death.** -/
theorem jump_states (h2 : CriticalFK.S05.ExplorationRegularity) (h3 : CriticalFK.S05.U4_4_clock)
    {γ : ℝ} (hγ : Subcritical γ) : ∀ᵐ z ∂volume.restrict positiveSplits,
      ∃ S : ℕ → E → ℝ≥0, AdmissibleStates (pinchExplorationLaw γ z) S ∧
        ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ k a,
          (pinchRun γ p.1 p.2).offspring k = some a → Survives (pinchRun γ p.1 p.2) a.time →
          0 < a.perimeter → ∃ n, JumpStop (pinchExplorationLaw γ z) (S n) ∧
            S n (pinchRun γ p.1 p.2) = a.time := by
  have hidx : 0 < index γ := by
    have : 0 < γ := hγ.1
    unfold index kappa; positivity
  have hsum : Summable fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ index γ := by
    have hr : ((1 / 2 : ℝ) ^ index γ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hidx
    refine (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  have hclock := ((h3 γ hγ).1 (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity)
    (pow_right_anti₀ (by norm_num) (by norm_num))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hsum).2
  have hms : MeasurableSet positiveSplits :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  filter_upwards [hclock, h2 γ hγ, ae_restrict_mem hms] with z hc h2z hz
  obtain ⟨hm, hprob, hreg⟩ := h2z
  have hc' := ae_of_ae_map hm hc
  have hact : ∀ L a b : ℝ≥0, a < b → b ≤ L → ∀ᵐ e ∂pinchExplorationLaw γ z, Survives e L →
      ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0 := by
    intro L a b hab hbL
    have hset : MeasurableSet {e : E | Survives e L →
        ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} := by
      have : {e : E | Survives e L → ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} =
          (⋂ n : ℕ, quiet L a b (1 / ((n : ℝ) + 1)))ᶜ := by
        ext e
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter]
        constructor
        · intro h hq
          obtain ⟨i, u, hu, hne⟩ := h (hq 0).1
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
          exact (hq n).2 ⟨i, u, hu, hn⟩
        · intro h hs
          by_contra hno
          refine h fun n => ⟨hs, fun ⟨i, u, hu, hi⟩ => hno ⟨i, u, hu, ?_⟩⟩
          exact abs_pos.1 ((Nat.one_div_pos_of_nat (α := ℝ)).trans hi)
      rw [this]
      exact (MeasurableSet.iInter fun n =>
        measurableSet_quiet L a b Nat.one_div_pos_of_nat).compl
    refine (ae_map_iff hm hset).2 ?_
    filter_upwards [hc', hreg] with p hcp hrp hs
    obtain ⟨-, -, -, -, -, -, -, -, hoff⟩ := hrp
    have hsb : Survives (pinchRun γ p.1 p.2) b := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbL) hs
    have hlim := hcp a b hab.le hsb
    have hpos : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 (NNReal.coe_lt_coe.2 hab)
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
    have hne : positiveCount (pinchRun γ p.1 p.2).offspring a b ((1 / 2 : ℝ) ^ n) ≠ 0 := by
      intro h0; rw [h0, zero_div] at hn; exact lt_irrefl _ hn
    have hne' : {k | ∃ d, (pinchRun γ p.1 p.2).offspring k = some d ∧ d.positive = true ∧
        InWindow a b ((1 / 2 : ℝ) ^ n) (2 * (1 / 2 : ℝ) ^ n) d}.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hne (by unfold positiveCount; rw [h]; simp)
    obtain ⟨k, d, hd, -, ht, hl⟩ := hne'
    refine ⟨d.side, d.time, ht, fun h0 => ?_⟩
    have h4 := (hoff k d hd).1
    rw [h0, abs_zero] at h4
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    linarith [hl.1]
  have hsel : ∀ T : E → ℝ≥0, Measurable T →
      (∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (T e) →
        ∃ i, sideValue (jump e.lengths (T e)) i ≠ 0) →
      ∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (T e) → SelectedJump e (T e) := by
    intro T hT hj
    have hs1 : MeasurableSet {e : E | Survives e (T e)} :=
      measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT) measurable_lifetime
    have hset : MeasurableSet {e : E | Survives e (T e) → SelectedJump e (T e)} := by
      have : {e : E | Survives e (T e) → SelectedJump e (T e)} =
          {e : E | Survives e (T e)}ᶜ ∪ {e | SelectedJump e (T e)} := by
        ext e; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [this]
      exact hs1.compl.union (measurableSet_selected hT)
    refine (ae_map_iff hm hset).2 ?_
    filter_upwards [ae_of_ae_map hm hj, hreg] with p hjp hrp hs
    obtain ⟨-, -, -, -, -, -, -, hon, -⟩ := hrp
    obtain ⟨i, hi⟩ := hjp hs
    obtain ⟨d, ⟨⟨n, hn⟩, ht, -⟩, -⟩ := hon _ i hs hi
    exact ⟨n, d, hn, ht⟩
  have hstates := fun j : ℚ × ℕ × ℕ => exists_state hact hsel (j.1 : ℝ).toNNReal j.2.1
    (Nat.one_div_pos_of_nat (α := ℝ) (n := j.2.2))
  choose T hadm hfirst using hstates
  set S : ℕ → E → ℝ≥0 := fun n => T ((Encodable.decode (α := ℚ × ℕ × ℕ) n).getD (0, 0, 0)) with hS
  refine ⟨S, fun n => hadm _, ?_⟩
  filter_upwards [hreg] with p hrp k a ha hs hper
  obtain ⟨-, -, -, -, hpos, hrem, -, -, hoff⟩ := hrp
  have hj := (hoff k a ha).1
  obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hper
  have ht0 : 0 < a.time := by
    rcases eq_or_ne a.time 0 with h | h
    · rw [h, jump_at_zero, abs_zero] at hj
      exact absurd hj hper.ne'
    · exact pos_iff_ne_zero.2 h
  obtain ⟨N, hN⟩ := exists_nat_ge a.time
  obtain ⟨q, hq, hmin⟩ := exists_rat_before (pinchRun γ p.1 p.2).lengths ht0 N
    (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
  have hf := hfirst (q, N, m) (hq.trans_le hN)
  refine ⟨Encodable.encode ((q, N, m) : ℚ × ℕ × ℕ), ?_⟩
  simp only [hS, Encodable.encodek, Option.getD_some]
  refine ⟨hf.1, hf.2 _ a.time a.side ⟨hq, hN⟩ ?_ hmin⟩
  rw [← hj]; exact hm'

/-- Left limits before death are nonnegative. -/
theorem pre_nonneg {e : E} (hpos : ∀ t, Survives e t → e.lengths.val t ∈ positiveSplits)
    (t : ℝ≥0) (i : Bool) (hs : Survives e t) : 0 ≤ sideValue (pre e.lengths t) i := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    have h0 := hpos 0 hs
    have h5 := jump_at_zero e.lengths i
    have h6 : sideValue (pre e.lengths 0) i =
        sideValue (e.lengths.val 0) i := by
      have : sideValue (jump e.lengths 0) i =
          sideValue (e.lengths.val 0) i -
            sideValue (pre e.lengths 0) i := by
        cases i <;> simp [jump, sideValue]
      linarith
    rw [h6]
    cases i
    · exact h0.1.le
    · exact h0.2.le
  · have hne := P101.lt_neBot (pos_iff_ne_zero.2 h)
    have hcont : Continuous fun x : Split => sideValue x i := by
      cases i
      · exact continuous_fst
      · exact continuous_snd
    refine ge_of_tendsto ((hcont.tendsto _).comp
      (P101.tendsto_pre e.lengths t)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h0 := hpos u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (le_of_lt hu)) hs)
    cases i
    · exact h0.1.le
    · exact h0.2.le

/-- **U4.5-horizontal**, pp. 44-47. From the aperture clause L4.8b, the matching of jumps and cut
disks (`ExplorationRegularity`) and the presence of small jumps in every interval (`U4_4_clock`). -/
theorem U4_5_horizontal_of (h1 : CriticalFK.S05.L4_8b)
    (h2 : CriticalFK.S05.ExplorationRegularity) (h3 : CriticalFK.S05.U4_4_clock) :
    CriticalFK.S05.U4_5_horizontal := by
  intro γ hγ
  filter_upwards [h1 γ hγ, jump_states h2 h3 hγ, h2 γ hγ] with z hb hS h2z
  intro S0 _
  obtain ⟨S, hadm, hS⟩ := hS
  filter_upwards [hb S hadm, hS, h2z.2.2] with p hap hSp hrp
  obtain ⟨-, -, -, -, hpos, hrem, -, -, -⟩ := hrp
  refine horizontal_of_states hap (fun k a ha _ hs => ?_) (pre_nonneg hpos) hrem
  obtain ⟨n, -, hn⟩ := hSp k a ha hs (hap k a ha hs).1
  exact ⟨n, hn⟩

end CriticalFK.P114
