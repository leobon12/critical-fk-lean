import CriticalFK.P488Late
import CriticalFK.P488Tools
import CriticalFK.S48StatementsFinite

/-! P488: thick rings and large late pieces have small probability at large perimeters. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

lemma rate_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (A / (ε * k n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ε * (k n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop hε
  simpa using ENNReal.tendsto_ofReal (h1.const_div_atTop A)

lemma large_scale {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n in atTop, A ≤ ε * k n :=
  ((tendsto_natCast_atTop_atTop.comp hk).const_mul_atTop hε).eventually_ge_atTop A

theorem thicks_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (l : ℕ) :
    Tendsto (fun n => S48.wordLaw (k n) {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := bad_le
  have hl := ep_pos l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_tendsto hk hl (C * 243 / ep l ^ 2)) (.of_forall fun n => zero_le) ?_
  filter_upwards [large_scale hk hl 65536] with n hn
  set x := ep l * k n
  have hK : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hK' : 65536 ≤ ⌈x⌉₊ := by exact_mod_cast hn.trans hK
  refine (early_thick (m := 2) (h _ 2 hK' le_rfl) (k n ^ 2) (k n)).trans ?_
  have h0 : ((k n ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k n : ℝ) ^ 2) := by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [h0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 < x := by linarith
  have h1 : (k n : ℝ) ^ 2 = x ^ 2 / ep l ^ 2 := by simp only [x]; field_simp
  have h2 : x ^ 8 ≤ (1 + (⌈x⌉₊ : ℝ)) ^ 8 := by gcongr; linarith
  have h3 : x ^ 3 ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc (k n : ℝ) ^ 2 * (C * (1 + ((2 : ℕ) : ℝ)) ^ 5 / (1 + (⌈x⌉₊ : ℝ)) ^ 8)
      ≤ (x ^ 2 / ep l ^ 2) * (C * 243 / x ^ 3) := by
        rw [h1]
        gcongr
        · norm_num
        · exact h3.trans h2
    _ = _ := by field_simp

theorem lateThick_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (l : ℕ) (M : ℕ → ℝ) :
    Tendsto (fun n => S48.wordLaw (k n) {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (M n) q ∧
      ¬ Rebound (M n) (ep l * k n) q}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := bad_le
  have hl := ep_pos l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_tendsto hk hl (C * 243)) (.of_forall fun n => zero_le) ?_
  filter_upwards [large_scale hk hl 65536] with n hn
  set x := ep l * k n
  have hK : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hK' : 65536 ≤ ⌈x⌉₊ := by exact_mod_cast hn.trans hK
  refine (late_thick (m := ⌈x⌉₊ + 2) (h _ _ hK' (by omega)) (M' := x) (by push_cast; linarith) (k n)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 < x := by linarith
  set y : ℝ := (⌈x⌉₊ : ℝ)
  have hy : 0 < y := by linarith
  have h2 : x ≤ (1 + y) ^ 3 := by
    have : 1 + y ≤ (1 + y) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  calc C * (1 + ((⌈x⌉₊ + 2 : ℕ) : ℝ)) ^ 5 / (1 + y) ^ 8 ≤ C * (3 * (1 + y)) ^ 5 / (1 + y) ^ 8 := by
        gcongr; push_cast; linarith
    _ = C * 243 / (1 + y) ^ 3 := by field_simp; norm_num
    _ ≤ _ := by gcongr

lemma measurableSet_quiet (l a b : ℕ) : MeasurableSet {v | Quiet l a b v} :=
  (measurableSet_alive _).inter (measurableSet_rest _ _)

lemma read_law {k : ℕ → ℕ} {Q : Measure ((ℕ → Word) × S07.CornerPath)}
    (hQ : ∀ n, Q.map (fun z => z.1 n) = S48.wordLaw (k n)) (n : ℕ) (S : Set Word) :
    Q {z | z.1 n ∈ S} = S48.wordLaw (k n) S := by
  have := P163.countable_step
  have := P163.countable_lengths
  rw [← hQ n, Measure.map_apply (by fun_prop) (.of_discrete)]; rfl

theorem lates_tendsto (h2 : S48.TailSmall) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {Q : Measure ((ℕ → Word) × S07.CornerPath)} [IsProbabilityMeasure Q]
    (hQ : ∀ n, Q.map (fun z => z.1 n) = S48.wordLaw (k n))
    (ha : ∀ᵐ z ∂Q, Ends z.2 ∧ (∀ n, (runLengths (z.1 n).1 (z.1 n).2).isSome) ∧
      PreterminalJ1 (fun n => sequencePath (k n) (z.1 n).1 (S48.asSequence (z.1 n).2)) z.2) (l a b : ℕ) :
    Tendsto (fun n => Q {z | Quiet l a b z.2 ∧ Lates l a b (k n) (z.1 n)}) atTop (𝓝 0) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, hC⟩ := h2
  have hl := ep_pos l
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- the level for the dip
  obtain ⟨δ, hδ1, hδ2, hδ⟩ : ∃ δ : ℝ, ENNReal.ofReal (C * (δ / ep l) ^ 2) ≤ η / 2 ∧ δ < ep l ∧ 0 < δ := by
    have h3 : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * (δ / ep l) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun δ : ℝ => ENNReal.ofReal (C * (δ / ep l) ^ 2) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ep l := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)
    exact ((ENNReal.tendsto_nhds_zero.1 h3 _ hη2).and (h4.and self_mem_nhdsWithin)).exists
  let F1 : ℕ → Set ((ℕ → Word) × S07.CornerPath) := fun n => {z | Quiet l a b z.2 ∧ ¬ Dips (k n) (tm (a + 1) b) δ (ep l) (z.1 n)}
  have hF1 : ∀ n, MeasurableSet (F1 n) := fun n => by
    have hm : Measurable fun z : (ℕ → Word) × S07.CornerPath => z.1 n := by fun_prop
    exact (measurable_snd (measurableSet_quiet l a b)).inter
      (hm (MeasurableSet.of_discrete (s := {q : Word | ¬ Dips (k n) (tm (a + 1) b) δ (ep l) q})))
  have h4 : Tendsto (fun n => Q (F1 n)) atTop (𝓝 0) := by
    refine measure_tendsto_zero hF1 ?_
    filter_upwards [ha] with z ⟨g1, g2, g3⟩
    by_cases hz : Quiet l a b z.2
    · exact (dips_eventually hk g2 g1 g3 (tm_lt a b) hz.1 hl hδ
        fun t ht ht' => (le_abs_self _).trans (hz.2.all ht ht')).mono fun n h h' => h'.2 h
    · exact .of_forall fun n h => hz h.1
  have h5 := (h4.add (thicks_tendsto hk l)).add (lateThick_tendsto hk l fun n => δ * k n)
  simp only [add_zero] at h5
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h5 _ hη2, hk.eventually_gt_atTop 1, large_scale hk hl 1] with n g1 g2 g3
  have g2' : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  have key : Q {z | Quiet l a b z.2 ∧ Lates l a b (k n) (z.1 n)} ≤
      Q (((F1 n ∪ {z | z.1 n ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}}) ∪
        {z | z.1 n ∈ {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (δ * k n) q ∧
          ¬ Rebound (δ * k n) (ep l * k n) q}}) ∪ {z | z.1 n ∈ {q | Rebound (δ * k n) (ep l * k n) q}}) := by
    refine measure_mono_ae ?_
    filter_upwards [ha] with z ⟨_, g5, _⟩ ⟨g6, i, p, g7, g8, g9⟩
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have c1' : Dips (k n) (tm (a + 1) b) δ (ep l) (z.1 n) := by
      by_contra h; exact c1 ⟨g6, h⟩
    have c3' : ¬ LateThick ⌈ep l * k n⌉₊ (δ * k n) (z.1 n) := fun h => c3 ⟨g5 n, h, c4⟩
    have hK : (⌈ep l * k n⌉₊ : ℝ) ≤ 2 * (ep l * k n) := by
      have := (Nat.ceil_lt_add_one (a := ep l * k n) (by linarith)).le
      linarith
    exact absurd (late_small (g5 n) g2 c1' hK c4 c2 c3' i p g7 g8) (not_lt.2 g9)
  refine key.trans ((measure_union_le _ _).trans ?_)
  have h6 : Q {z | z.1 n ∈ {q | Rebound (δ * k n) (ep l * k n) q}} ≤ η / 2 := by
    rw [read_law hQ]; exact (hC δ (ep l) hδ hδ2 (k n) g2).trans hδ1
  have h7 := (measure_union_le (μ := Q) (F1 n ∪ {z | z.1 n ∈ {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}})
    {z | z.1 n ∈ {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (δ * k n) q ∧
      ¬ Rebound (δ * k n) (ep l * k n) q}}).trans (add_le_add (measure_union_le _ _) le_rfl)
  rw [read_law hQ, read_law hQ] at h7
  calc _ ≤ η / 2 + η / 2 := add_le_add (h7.trans g1) h6
    _ = η := ENNReal.add_halves η

end CriticalFK.P488
#print axioms CriticalFK.P488.lates_tendsto
