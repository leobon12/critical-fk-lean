import CriticalFK.P907End
import CriticalFK.P907Life
import CriticalFK.P488Coupling
import CriticalFK.P658Contracts

/-! P907: the late quantities are small in probability for every law of words dominated by a multiple of the unconditioned word law. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P907
open F14 hiding Word
open S08 P488

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ → ℕ} {q : ℕ → X → Word} {v : X → S07.CornerPath} {D : ℝ≥0∞}

/-- The words are dominated by the unconditioned word law. -/
def Dominated (μ : Measure X) (k : ℕ → ℕ) (q : ℕ → X → Word) (D : ℝ≥0∞) : Prop := ∀ n (S : Set Word), μ {x | q n x ∈ S} ≤ D * S48.wordLaw (k n) S

theorem dom_tendsto (hD : D ≠ ⊤) (h : Dominated μ k q D) {S : ℕ → Set Word} (hS : Tendsto (fun n => S48.wordLaw (k n) (S n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ {x | q n x ∈ S n}) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul hS (Or.inr hD)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le) fun n => h n _

lemma small_right {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) (hD : D ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) {M : ℝ} (hM : 0 < M) :
    ∃ δ, 0 < δ ∧ δ < M ∧ D * ENNReal.ofReal (f δ) ≤ η := by
  have h3 : Tendsto (fun δ : ℝ => D * ENNReal.ofReal (f δ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (f δ)) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.comp hf).tendsto 0
      simpa [h0, Function.comp_def] using this
    simpa using (ENNReal.Tendsto.const_mul h1 (Or.inr hD)).mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < M := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hM)
  obtain ⟨δ, h5, h6, h7⟩ := ((ENNReal.tendsto_nhds_zero.1 h3 _ hη).and (h4.and self_mem_nhdsWithin)).exists
  exact ⟨δ, h7, h6, h5⟩

theorem late_tendsto (h2 : S48.TailSmall) (hk : Tendsto k atTop atTop) (hq : ∀ n, Measurable (q n)) (hvm : Measurable v) (hD : D ≠ ⊤) (h : Dominated μ k q D)
    (ha : ∀ᵐ x ∂μ, Ends (v x) ∧ (∀ n, (runLengths (q n x).1 (q n x).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (q n x).1 (S48.asSequence (q n x).2)) (v x)) (l a b : ℕ) :
    Tendsto (fun n => μ {x | Quiet l a b (v x) ∧ (Lates l a b (k n) (q n x) ∨ Sums l a b (k n) (q n x))}) atTop (𝓝 0) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, hC⟩ := h2
  have hl := ep_pos l
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, hδ2, hδ1⟩ := small_right (f := fun δ => C * (δ / ep l) ^ 2) (by fun_prop) (by simp) hD hη2 hl
  let F1 : ℕ → Set X := fun n => {x | Quiet l a b (v x) ∧ ¬ Dips (k n) (tm (a + 1) b) δ (ep l) (q n x)}
  have hF1 : ∀ n, MeasurableSet (F1 n) := fun n =>
    (hvm (measurableSet_quiet l a b)).inter ((hq n) (MeasurableSet.of_discrete (s := {q : Word | ¬ Dips (k n) (tm (a + 1) b) δ (ep l) q})))
  have h4 : Tendsto (fun n => μ (F1 n)) atTop (𝓝 0) := by
    refine measure_tendsto_zero hF1 ?_
    filter_upwards [ha] with x ⟨g1, g2, g3⟩
    by_cases hz : Quiet l a b (v x)
    · exact (dips_eventually hk g2 g1 g3 (tm_lt a b) hz.1 hl hδ
        fun t ht ht' => (le_abs_self _).trans (hz.2.all ht ht')).mono fun n h h' => h'.2 h
    · exact .of_forall fun n h => hz h.1
  have h5 := (h4.add (dom_tendsto hD h (thicks_tendsto hk l))).add (dom_tendsto hD h (lateThick_tendsto hk l fun n => δ * k n))
  simp only [add_zero] at h5
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h5 _ hη2, hk.eventually_gt_atTop 1, large_scale hk hl 1] with n g1 g2 g3
  have key : μ {x | Quiet l a b (v x) ∧ (Lates l a b (k n) (q n x) ∨ Sums l a b (k n) (q n x))} ≤
      μ (((F1 n ∪ {x | q n x ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}}) ∪
        {x | q n x ∈ {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (δ * k n) q ∧
          ¬ Rebound (δ * k n) (ep l * k n) q}}) ∪ {x | q n x ∈ {q | Rebound (δ * k n) (ep l * k n) q}}) := by
    refine measure_mono_ae ?_
    filter_upwards [ha] with x ⟨_, g5, _⟩ ⟨g6, g7⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have c1' : Dips (k n) (tm (a + 1) b) δ (ep l) (q n x) := by
      by_contra h; exact c1 ⟨g6, h⟩
    rcases g7 with ⟨i, p, g7, g8, g9⟩ | ⟨i, c, g7, g8, g9⟩
    · have c3' : ¬ LateThick ⌈ep l * k n⌉₊ (δ * k n) (q n x) := fun h => c3 ⟨g5 n, h, c4⟩
      have hK : (⌈ep l * k n⌉₊ : ℝ) ≤ 2 * (ep l * k n) := by
        have := (Nat.ceil_lt_add_one (a := ep l * k n) (by linarith)).le
        linarith
      exact absurd (late_small (g5 n) g2 c1' hK c4 c2 c3' i p g7 g8) (not_lt.2 g9)
    · obtain ⟨i₀, -, -, ⟨c₀, h5, h6⟩, h7⟩ := c1'
      rcases le_total i i₀ with h8 | h8
      · exact absurd (h7 i h8 g7 c g8) (not_lt.2 g9)
      · exact c4 ⟨i₀, i, c₀, c, h8, h5, g8, h6, g9⟩
  refine key.trans ((measure_union_le _ _).trans ?_)
  have h6 : μ {x | q n x ∈ {q | Rebound (δ * k n) (ep l * k n) q}} ≤ η / 2 :=
    ((h n _).trans (mul_le_mul_right (hC δ (ep l) hδ hδ2 (k n) g2) D)).trans hδ1
  have h7 := (measure_union_le (μ := μ) (F1 n ∪ {x | q n x ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}})
    {x | q n x ∈ {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (δ * k n) q ∧
      ¬ Rebound (δ * k n) (ep l * k n) q}}).trans (add_le_add (measure_union_le _ _) le_rfl)
  calc _ ≤ η / 2 + η / 2 := add_le_add (h7.trans g1) h6
    _ = η := ENNReal.add_halves η

/-- A small side sum before the time `T`. -/
def Low (T δ : ℝ) (k : ℕ) (q : Word) : Prop :=
  ∃ i : ℕ, (i : ℝ) ≤ T * F05.peelingTime k ∧ ∃ c, runLengths q.1 (q.2.take i) = some c ∧ (c.perimeter : ℝ) ≤ δ * k

theorem life_tendsto (h2 : S48.TailSmall) (h3 : P658.FiniteLifetime) (hk : Tendsto k atTop atTop) (hq : ∀ n, Measurable (q n)) (hvm : Measurable v)
    (hD : D ≠ ⊤) (h : Dominated μ k q D)
    (ha : ∀ᵐ x ∂μ, Ends (v x) ∧ (∀ n, (runLengths (q n x).1 (q n x).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (q n x).1 (S48.asSequence (q n x).2)) (v x)) (l a b : ℕ) :
    Tendsto (fun n => μ {x | (v x).1.toReal < tm a b ∧ Lifes l a b (k n) (q n x)}) atTop (𝓝 0) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, hC⟩ := h2
  obtain ⟨C', hC', hL⟩ := h3
  have hl := ep_pos l
  set ρ := ep l
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  obtain ⟨δ', hδ', -, hδ1'⟩ := small_right (f := fun δ => C' * (8 * δ / ρ)) (by fun_prop) (by simp) hD hη4 one_pos
  obtain ⟨δ, hδ, hδ2, hδ1⟩ := small_right (f := fun δ => C * (δ / δ') ^ 2) (by fun_prop) (by simp) hD hη4 hδ'
  let F1 : ℕ → Set X := fun n => {x | (v x).1.toReal < tm a b ∧ ¬ Low (tm a b + ρ / 4) δ (k n) (q n x)}
  have hF1 : ∀ n, MeasurableSet (F1 n) := fun n =>
    (measurableSet_lt (measurable_fst.comp hvm).ennreal_toReal measurable_const).inter
      ((hq n) (MeasurableSet.of_discrete (s := {q : Word | ¬ Low (tm a b + ρ / 4) δ (k n) q})))
  have h4 : Tendsto (fun n => μ (F1 n)) atTop (𝓝 0) := by
    refine measure_tendsto_zero hF1 ?_
    filter_upwards [ha] with x ⟨g1, g2, g3⟩
    by_cases hz : (v x).1.toReal < tm a b
    · exact (low_eventually (q := fun n => q n x) hk g2 g1 g3 hz.le (η := ρ / 4) (by positivity) hδ).mono fun n h h' => h'.2 h
    · exact .of_forall fun n h => hz h.1
  have hpt : ∀ᶠ n in atTop, 4 / ρ ≤ F05.peelingTime (k n) :=
    (P33.tendsto_peelingTime.comp (tendsto_natCast_atTop_atTop.comp hk)).eventually_ge_atTop _
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h4 _ hη2, hk.eventually_gt_atTop 1, hpt, hk.eventually (clock_small hδ')] with n g1 g2 g3 g4
  set P := F05.peelingTime (k n)
  have hP : 0 < P := P163.clock_pos (by exact_mod_cast g2)
  have hρP : 4 ≤ ρ * P := by rwa [div_le_iff₀ hl, mul_comm] at g3
  set J := ⌈((tm a b : ℝ) + ρ / 4) * P⌉₊
  set R := ⌊ρ / 2 * P⌋₊
  have hR1 : ρ / 4 * P ≤ R := by have := Nat.lt_floor_add_one (ρ / 2 * P); linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hJR : ((J + R : ℕ) : ℝ) ≤ ((tm a b : ℝ) + ρ) * P := by
    have e1 := (Nat.ceil_lt_add_one (a := ((tm a b : ℝ) + ρ / 4) * P) (by positivity)).le
    have e2 := Nat.floor_le (a := ρ / 2 * P) (by positivity)
    push_cast
    nlinarith
  have key : μ {x | (v x).1.toReal < tm a b ∧ Lifes l a b (k n) (q n x)} ≤
      μ ((F1 n ∪ {x | q n x ∈ {q | Rebound (δ * k n) (δ' * k n) q}}) ∪ {x | q n x ∈ {q | Lasts (δ' * k n) J R q}}) := by
    refine measure_mono_ae ?_
    filter_upwards [ha] with x ⟨_, g5, _⟩ ⟨g6, g7⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have c1' : Low (tm a b + ρ / 4) δ (k n) (q n x) := by
      by_contra h; exact c1 ⟨g6, h⟩
    obtain ⟨i, e1, c, e2, e3⟩ := c1'
    obtain ⟨d, hd⟩ := take_some (g5 n) J
    have hi : i ≤ J := by exact_mod_cast e1.trans (Nat.le_ceil _)
    refine c3 ⟨d, hd, ?_, by exact_mod_cast hJR.trans g7⟩
    by_contra hcon
    exact c2 ⟨i, J, c, d, hi, e2, hd, e3, (not_le.1 hcon).le⟩
  have h6 : μ {x | q n x ∈ {q | Rebound (δ * k n) (δ' * k n) q}} ≤ η / 2 / 2 :=
    ((h n _).trans (mul_le_mul_right (hC δ δ' hδ hδ2 (k n) g2) D)).trans hδ1
  have h7 : μ {x | q n x ∈ {q | Lasts (δ' * k n) J R q}} ≤ η / 2 / 2 := by
    refine ((h n _).trans (mul_le_mul_right ((lasts_le hC' hL (by exact_mod_cast hR0) g4 J (k n)).trans (ENNReal.ofReal_le_ofReal ?_)) D)).trans hδ1'
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    rw [div_le_div_iff₀ hR0 hl]
    nlinarith
  refine key.trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add g1 h6)) h7).trans ?_))
  rw [add_assoc, ENNReal.add_halves, ENNReal.add_halves]

/-- One subsequence along which all late quantities disappear. -/
theorem tails (h2 : S48.TailSmall) (h3 : P658.FiniteLifetime) (hk : Tendsto k atTop atTop) (hq : ∀ n, Measurable (q n)) (hvm : Measurable v)
    (hD : D ≠ ⊤) (h : Dominated μ k q D)
    (ha : ∀ᵐ x ∂μ, Ends (v x) ∧ (∀ n, (runLengths (q n x).1 (q n x).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (q n x).1 (S48.asSequence (q n x).2)) (v x)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, (∀ l : ℕ, ∀ᶠ n in atTop, ¬ Thicks ⌈ep l * k (s n)⌉₊ (k (s n) ^ 2) (q (s n) x)) ∧
      (∀ l a b : ℕ, Quiet l a b (v x) → ∀ᶠ n in atTop, ¬ Lates l a b (k (s n)) (q (s n) x) ∧ ¬ Sums l a b (k (s n)) (q (s n) x)) ∧
      ∀ l a b : ℕ, (v x).1.toReal < tm a b → ∀ᶠ n in atTop, ¬ Lifes l a b (k (s n)) (q (s n) x) := by
  let φ : ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → ℕ → Set X := fun y n => match y with
    | .inl l => {x | q n x ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}}
    | .inr (.inl y) => {x | Quiet y.1 y.2.1 y.2.2 (v x) ∧ (Lates y.1 y.2.1 y.2.2 (k n) (q n x) ∨ Sums y.1 y.2.1 y.2.2 (k n) (q n x))}
    | .inr (.inr y) => {x | (v x).1.toReal < tm y.2.1 y.2.2 ∧ Lifes y.1 y.2.1 y.2.2 (k n) (q n x)}
  have hφ0 : ∀ y, Tendsto (fun n => μ (φ y n)) atTop (𝓝 0) := by
    rintro (l | y | y)
    · exact dom_tendsto hD h (thicks_tendsto hk l)
    · exact late_tendsto h2 hk hq hvm hD h ha _ _ _
    · exact life_tendsto h2 h3 hk hq hvm hD h ha _ _ _
  let c : ℕ ≃ ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) := (Denumerable.eqv _).symm
  obtain ⟨s, hs, hsum⟩ := exists_summable_subseq (φ := fun i n => μ (φ (c i) n)) (fun i n => prob_le_one) fun i => hφ0 (c i)
  have key : ∀ y, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ φ y (s n) := fun y => by
    have h := hsum (c.symm y)
    rw [c.apply_symm_apply] at h
    exact ae_eventually_notMem h
  refine ⟨s, hs, ?_⟩
  filter_upwards [ae_all_iff.2 fun l => key (.inl l), ae_all_iff.2 fun y => key (.inr (.inl y)), ae_all_iff.2 fun y => key (.inr (.inr y))] with x g1 g2 g3
  refine ⟨g1, fun l a b hQ => (g2 (l, a, b)).mono fun n hn => ?_, fun l a b hv => (g3 (l, a, b)).mono fun n hn hL => hn ⟨hv, hL⟩⟩
  exact ⟨fun h => hn ⟨hQ, Or.inl h⟩, fun h => hn ⟨hQ, Or.inr h⟩⟩

end CriticalFK.P907
#print axioms CriticalFK.P907.tails
