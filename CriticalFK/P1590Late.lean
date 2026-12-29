import CriticalFK.P1727Late
import CriticalFK.P907Tail
import CriticalFK.P1062Clock

/-! P1590: the coupling of P1727 at converging FIXED splits, with small late side sums and with the lifetimes (`S48.PathNearLate`).
The estimates are those of P907Tail, where they are stated for laws dominated by the uniform split. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1590
open F14 hiding Word
open S08
open P488 hiding stopWord_get measurable_stopWord sequence_spec sequences thicks_tendsto lateThick_tendsto lates_tendsto
open P1727 (law law_apply Coupled)
open P907 (Lasts Long long_of long_sum length_mass Low Sums Lifes low_eventually small_right clock_small)

theorem lasts_law {C : ℝ} (hC : 0 < C) (H : ∀ b : SideLengths, (∫⁻ s, ((S48.stopWord s).length : ℝ≥0∞) ∂peelingSequenceLaw b) ≤
      ENNReal.ofReal (C * F05.peelingTime b.perimeter)) {m t : ℝ} {R : ℕ} (hR : 0 < R)
    (ht : ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ m → F05.peelingTime p ≤ t) (J : ℕ) (b : SideLengths) :
    law b {q | Lasts m J R q} ≤ ENNReal.ofReal (C * t / R) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  rw [law_apply]
  refine le_trans (measure_mono ?_) ((P483.prefix_le b (Long m J R b)).trans (long_sum (fun c hc => ?_) J b))
  · rintro s ⟨c, h1, h2, h3⟩
    refine ⟨(S48.stopWord s).take (J + R), long_of J b c _ h1 h2 h3, fun i a hi => P488.stopWord_get ?_⟩
    rw [List.getElem?_take] at hi
    split_ifs at hi with h
    exact hi
  · refine (length_mass c R).trans ?_
    have h1 : Measurable fun s : PeelingSequence => ((S48.stopWord s).length : ℝ≥0∞) := by
      have := P163.countable_step
      exact (Measurable.of_discrete (f := fun w : List Step => (w.length : ℝ≥0∞))).comp P488.measurable_stopWord
    have h2 := mul_meas_ge_le_lintegral₀ (μ := peelingSequenceLaw c) h1.aemeasurable (R : ℝ≥0∞)
    have e : {s : PeelingSequence | (R : ℝ≥0∞) ≤ ((S48.stopWord s).length : ℝ≥0∞)} = {s | R ≤ (S48.stopWord s).length} := by
      ext s; simp
    rw [e] at h2
    have h3 : (2 : ℕ) ≤ c.perimeter := by simp only [SideLengths.perimeter]; omega
    have h4 := (h2.trans (H c)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ht _ h3 hc) hC.le))
    rw [ENNReal.ofReal_div_of_pos hR', ENNReal.ofReal_natCast]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp; omega)) (Or.inl (by simp))).2 ?_
    rw [mul_comm]; exact h4

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ → ℕ} {b : ℕ → SideLengths} {q : ℕ → X → Word}
  {v : X → S07.CornerPath}

theorem sums_tendsto (hk : Tendsto k atTop atTop) (hq : ∀ n, Measurable (q n)) (hvm : Measurable v)
    (hQ : ∀ n (S : Set Word), μ {x | q n x ∈ S} = law (b n) S)
    (ha : ∀ᵐ x ∂μ, Ends (v x) ∧ (∀ n, (runLengths (q n x).1 (q n x).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (q n x).1 (S48.asSequence (q n x).2)) (v x)) (l a c : ℕ) :
    Tendsto (fun n => μ {x | Quiet l a c (v x) ∧ Sums l a c (k n) (q n x)}) atTop (𝓝 0) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, -, hC⟩ := P1727.rebound
  have hl := ep_pos l
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, hδ2, hδ1⟩ := small_right (D := 1) (f := fun δ => C * (δ / ep l) ^ 2) (by fun_prop) (by simp) ENNReal.one_ne_top hη2 hl
  rw [one_mul] at hδ1
  let F1 : ℕ → Set X := fun n => {x | Quiet l a c (v x) ∧ ¬ Dips (k n) (tm (a + 1) c) δ (ep l) (q n x)}
  have hF1 : ∀ n, MeasurableSet (F1 n) := fun n =>
    (hvm (measurableSet_quiet l a c)).inter ((hq n) (MeasurableSet.of_discrete (s := {q : Word | ¬ Dips (k n) (tm (a + 1) c) δ (ep l) q})))
  have h4 : Tendsto (fun n => μ (F1 n)) atTop (𝓝 0) := by
    refine measure_tendsto_zero hF1 ?_
    filter_upwards [ha] with x ⟨g1, g2, g3⟩
    by_cases hz : Quiet l a c (v x)
    · exact (dips_eventually hk g2 g1 g3 (tm_lt a c) hz.1 hl hδ
        fun t ht ht' => (le_abs_self _).trans (hz.2.all ht ht')).mono fun n h h' => h'.2 h
    · exact .of_forall fun n h => hz h.1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h4 _ hη2, hk.eventually_gt_atTop 1] with n g1 g2
  have g2' : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  have key : μ {x | Quiet l a c (v x) ∧ Sums l a c (k n) (q n x)} ≤
      μ (F1 n ∪ {x | q n x ∈ {q | Rebound (δ * k n) (ep l * k n) q}}) := by
    refine measure_mono ?_
    rintro x ⟨g6, i, d, g7, g8, g9⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨c1, c4⟩ := hc
    have c1' : Dips (k n) (tm (a + 1) c) δ (ep l) (q n x) := by
      by_contra h; exact c1 ⟨g6, h⟩
    obtain ⟨i₀, -, -, ⟨c₀, h5, h6⟩, h7⟩ := c1'
    rcases le_total i i₀ with h8 | h8
    · exact absurd (h7 i h8 g7 d g8) (not_lt.2 g9)
    · exact c4 ⟨i₀, i, c₀, d, h8, h5, g8, h6, g9⟩
  have h6 : μ {x | q n x ∈ {q | Rebound (δ * k n) (ep l * k n) q}} ≤ η / 2 := by
    rw [hQ]
    refine (hC _ _ (by positivity) (by positivity) _).trans (le_trans (le_of_eq ?_) hδ1)
    congr 3; field_simp
  calc _ ≤ η / 2 + η / 2 := (key.trans (measure_union_le _ _)).trans (add_le_add g1 h6)
    _ = η := ENNReal.add_halves η

theorem life_tendsto (hk : Tendsto k atTop atTop) (hq : ∀ n, Measurable (q n)) (hvm : Measurable v)
    (hQ : ∀ n (S : Set Word), μ {x | q n x ∈ S} = law (b n) S)
    (ha : ∀ᵐ x ∂μ, Ends (v x) ∧ (∀ n, (runLengths (q n x).1 (q n x).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (q n x).1 (S48.asSequence (q n x).2)) (v x)) (l a c : ℕ) :
    Tendsto (fun n => μ {x | (v x).1.toReal < tm a c ∧ Lifes l a c (k n) (q n x)}) atTop (𝓝 0) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, -, hC⟩ := P1727.rebound
  obtain ⟨C', hC', hL⟩ := P1062.Gap9_of
  have hl := ep_pos l
  set ρ := ep l
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  obtain ⟨δ', hδ', -, hδ1'⟩ := small_right (D := 1) (f := fun δ => C' * (8 * δ / ρ)) (by fun_prop) (by simp) ENNReal.one_ne_top hη4 one_pos
  obtain ⟨δ, hδ, hδ2, hδ1⟩ := small_right (D := 1) (f := fun δ => C * (δ / δ') ^ 2) (by fun_prop) (by simp) ENNReal.one_ne_top hη4 hδ'
  rw [one_mul] at hδ1 hδ1'
  let F1 : ℕ → Set X := fun n => {x | (v x).1.toReal < tm a c ∧ ¬ Low (tm a c + ρ / 4) δ (k n) (q n x)}
  have hF1 : ∀ n, MeasurableSet (F1 n) := fun n =>
    (measurableSet_lt (measurable_fst.comp hvm).ennreal_toReal measurable_const).inter
      ((hq n) (MeasurableSet.of_discrete (s := {q : Word | ¬ Low (tm a c + ρ / 4) δ (k n) q})))
  have h4 : Tendsto (fun n => μ (F1 n)) atTop (𝓝 0) := by
    refine measure_tendsto_zero hF1 ?_
    filter_upwards [ha] with x ⟨g1, g2, g3⟩
    by_cases hz : (v x).1.toReal < tm a c
    · exact (low_eventually (q := fun n => q n x) hk g2 g1 g3 hz.le (η := ρ / 4) (by positivity) hδ).mono fun n h h' => h'.2 h
    · exact .of_forall fun n h => hz h.1
  have hpt : ∀ᶠ n in atTop, 4 / ρ ≤ F05.peelingTime (k n) :=
    (P33.tendsto_peelingTime.comp (tendsto_natCast_atTop_atTop.comp hk)).eventually_ge_atTop _
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h4 _ hη2, hk.eventually_gt_atTop 1, hpt, hk.eventually (clock_small hδ')] with n g1 g2 g3 g4
  have g2' : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  set P := F05.peelingTime (k n)
  have hP : 0 < P := P163.clock_pos (by exact_mod_cast g2)
  have hρP : 4 ≤ ρ * P := by rwa [div_le_iff₀ hl, mul_comm] at g3
  set J := ⌈((tm a c : ℝ) + ρ / 4) * P⌉₊
  set R := ⌊ρ / 2 * P⌋₊
  have hR1 : ρ / 4 * P ≤ R := by have := Nat.lt_floor_add_one (ρ / 2 * P); linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hJR : ((J + R : ℕ) : ℝ) ≤ ((tm a c : ℝ) + ρ) * P := by
    have e1 := (Nat.ceil_lt_add_one (a := ((tm a c : ℝ) + ρ / 4) * P) (by positivity)).le
    have e2 := Nat.floor_le (a := ρ / 2 * P) (by positivity)
    push_cast
    nlinarith
  have key : μ {x | (v x).1.toReal < tm a c ∧ Lifes l a c (k n) (q n x)} ≤
      μ ((F1 n ∪ {x | q n x ∈ {q | Rebound (δ * k n) (δ' * k n) q}}) ∪ {x | q n x ∈ {q | Lasts (δ' * k n) J R q}}) := by
    refine measure_mono_ae ?_
    filter_upwards [ha] with x ⟨_, g5, _⟩ ⟨g6, g7⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have c1' : Low (tm a c + ρ / 4) δ (k n) (q n x) := by
      by_contra h; exact c1 ⟨g6, h⟩
    obtain ⟨i, e1, c, e2, e3⟩ := c1'
    obtain ⟨d, hd⟩ := take_some (g5 n) J
    have hi : i ≤ J := by exact_mod_cast e1.trans (Nat.le_ceil _)
    refine c3 ⟨d, hd, ?_, by exact_mod_cast hJR.trans g7⟩
    by_contra hcon
    exact c2 ⟨i, J, c, d, hi, e2, hd, e3, (not_le.1 hcon).le⟩
  have h6 : μ {x | q n x ∈ {q | Rebound (δ * k n) (δ' * k n) q}} ≤ η / 2 / 2 := by
    rw [hQ]
    refine (hC _ _ (by positivity) (by positivity) _).trans (le_trans (le_of_eq ?_) hδ1)
    congr 3; field_simp
  have h7 : μ {x | q n x ∈ {q | Lasts (δ' * k n) J R q}} ≤ η / 2 / 2 := by
    rw [hQ]
    refine ((lasts_law hC' hL (by exact_mod_cast hR0) g4 J (b n)).trans (ENNReal.ofReal_le_ofReal ?_)).trans hδ1'
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    rw [div_le_div_iff₀ hR0 hl]
    nlinarith
  refine key.trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add g1 h6)) h7).trans ?_))
  rw [add_assoc, ENNReal.add_halves, ENNReal.add_halves]

theorem near_sub {q : ℕ → Word} {v : S07.CornerPath} {st : ℕ → ℕ → ℕ} (h : P1230.Near k q v st) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    P1230.Near (fun n => k (r n)) (fun n => q (r n)) v fun j n => st j (r n) :=
  ⟨h.size.comp hr, hr.eventually h.runs, fun T hT ε hε => hr.eventually (h.path T hT ε hε),
    fun i t a hj ε hε => hr.eventually (h.jump i t a hj ε hε), fun ε hε => hr.eventually (h.late ε hε)⟩

theorem coupled_sub {q : ℕ → Word} {v : S07.CornerPath} (h : Coupled k b q v) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Coupled (fun n => k (r n)) (fun n => b (r n)) (fun n => q (r n)) v := by
  obtain ⟨h1, ⟨st, h2⟩, h3⟩ := h
  exact ⟨fun n => h1 _, ⟨_, near_sub h2 hr⟩, fun ε hε => hr.eventually (h3 ε hε)⟩

/-- **Words and limit path at converging fixed splits**, with the end of the path. -/
theorem coupled_late {b : ℕ → SideLengths} {z : ℝ × ℝ} (hk : Tendsto (fun n => (b n).perimeter) atTop atTop) (h1 : 0 < z.1) (h2 : 0 < z.2)
    (hl : Tendsto (fun n => ((b n).left : ℝ) / (b n).perimeter) atTop (𝓝 z.1))
    (hr : Tendsto (fun n => ((b n).right : ℝ) / (b n).perimeter) atTop (𝓝 z.2)) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ (μ : Measure ((ℕ → PeelingSequence) × S07.CornerPath))
      (q : ℕ → (ℕ → PeelingSequence) × S07.CornerPath → Word), IsProbabilityMeasure μ ∧ (∀ n, Measurable (q n)) ∧
      (∀ n (S : Set Word), μ {x | q n x ∈ S} = law (b (ι n)) S) ∧ μ.map Prod.snd = S07.cornerLaw z ∧
      ∀ᵐ x ∂μ, Coupled (fun n => (b (ι n)).perimeter) (fun n => b (ι n)) (fun n => q n x) x.2 ∧
        ∀ ε > 0, ∀ᶠ n in atTop, S48.PathNearLate ε (b (ι n)).perimeter (q n x).1 (q n x).2 x.2 := by
  obtain ⟨ι, hι, μ, q, hμ, hqm, hQ, hv, hc⟩ := P1727.coupled hk h1 h2 hl hr
  have hz : z ∈ F04.positiveQuadrant := ⟨h1, h2⟩
  have hk' : Tendsto (fun n => (b (ι n)).perimeter) atTop atTop := hk.comp hι.tendsto_atTop
  have hreg : ∀ᵐ x ∂μ, S07.CornerRegular x.2 := by
    have h := (P149.L5_1_of.2 _ hz).2.1
    rw [← hv] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have ha : ∀ᵐ x ∂μ, Ends x.2 ∧ (∀ n, (runLengths (q n x).1 (q n x).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (b (ι n)).perimeter (q n x).1 (S48.asSequence (q n x).2)) x.2 := by
    filter_upwards [hc, hreg] with x ⟨g1, ⟨st, g2⟩, _⟩ g3
    exact ⟨⟨g3.1, g3.2.1, g3.2.2.1⟩, fun n => (g1 n).2, g2.path⟩
  let φ : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → ℕ → Set ((ℕ → PeelingSequence) × S07.CornerPath) := fun y n => match y with
    | .inl y => {x | Quiet y.1 y.2.1 y.2.2 x.2 ∧ Sums y.1 y.2.1 y.2.2 (b (ι n)).perimeter (q n x)}
    | .inr y => {x | x.2.1.toReal < tm y.2.1 y.2.2 ∧ Lifes y.1 y.2.1 y.2.2 (b (ι n)).perimeter (q n x)}
  have hφ0 : ∀ y, Tendsto (fun n => μ (φ y n)) atTop (𝓝 0) := by
    rintro (y | y)
    · exact sums_tendsto hk' hqm measurable_snd hQ ha _ _ _
    · exact life_tendsto hk' hqm measurable_snd hQ ha _ _ _
  let c : ℕ ≃ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) := (Denumerable.eqv _).symm
  obtain ⟨s, hs, hsum⟩ := exists_summable_subseq (φ := fun i n => μ (φ (c i) n)) (fun i n => prob_le_one) fun i => hφ0 (c i)
  have key : ∀ y, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ φ y (s n) := fun y => by
    have h := hsum (c.symm y)
    rw [c.apply_symm_apply] at h
    exact ae_eventually_notMem h
  have hst := hs.tendsto_atTop
  refine ⟨fun n => ι (s n), hι.comp hs, μ, fun n => q (s n), hμ, fun n => hqm _, fun n S => hQ _ S, hv, ?_⟩
  filter_upwards [ae_all_iff.2 fun y => key (.inl y), ae_all_iff.2 fun y => key (.inr y), hc, hreg, ha] with x g1 g2 g3 g4 ⟨g5, g6, g7⟩
  refine ⟨coupled_sub g3 hst, fun ε hε => ?_⟩
  refine P907.late_near (k := fun n => (b (ι (s n))).perimeter) (q := fun n => q (s n) x) (hk'.comp hst) g5 (fun t ht => ?_) (fun n => g6 _)
    (fun T hT ε hε => hst.eventually (g7 T hT ε hε)) (fun l a c hQ => (g1 (l, a, c)).mono fun n hn hS => hn ⟨hQ, hS⟩)
    (fun l a c hL => (g2 (l, a, c)).mono fun n hn hS => hn ⟨hL, hS⟩) hε
  have := g4.2.2.2.1 t ht
  exact add_pos this.1 this.2

end CriticalFK.P1590
