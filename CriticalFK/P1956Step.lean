import CriticalFK.P1507Jump
import CriticalFK.P1427
import CriticalFK.P1431Sums

/-! P1956: one step of a word in a narrow window of sizes, or beyond a macroscopic size, with the end point of the word prescribed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P1956
open P33

lemma tail : LogTail rawWeight := P393.logTail_of P73.E3_3_of

abbrev steps : Measure S08.RawMove := S08.rawMoveLaw S03.cStar S03.f S03.gTilde
abbrev words (n : ℕ) : Measure (Fin n → S08.RawMove) := S08.rawWordLaw S03.cStar S03.f S03.gTilde n

lemma steps_eq : steps = moveLaw rawWeight := rfl

instance steps_probability : IsProbabilityMeasure steps := tail.isProbabilityMeasure_move
instance words_probability (n : ℕ) : IsProbabilityMeasure (words n) := tail.isProbabilityMeasure_word n

/-- log(aP) against log P. -/
lemma log_scale {a P : ℝ} (ha : 0 < a) (h1 : 1 < P) (h2 : a ≤ P) : Real.log (a * P) ≤ 2 * Real.log P := by
  have hP : 0 < P := by linarith
  rw [Real.log_mul ha.ne' hP.ne', two_mul]
  linarith [Real.log_le_log ha h2]

lemma log_time {P : ℝ} (h1 : 1 < P) : Real.log P = Real.pi ^ 2 / 2 * P / F05.peelingTime P := by
  have h3 : 0 < P := by linarith
  have := Real.log_pos h1
  unfold F05.peelingTime; field_simp

/-- A step beyond the size a. -/
lemma step_tail {a : ℝ} (ha : 0 < a) : ∃ C P₀ : ℝ, 0 < C ∧ ∀ P ≥ P₀, 1 < P →
    steps {m | a < |(m.2 : ℝ)| / P} ≤ ENNReal.ofReal (C / F05.peelingTime P) := by
  obtain ⟨P₁, H⟩ := tail.integral_cap_le
  refine ⟨80 * Real.pi ^ 2 / a, max (max (P₁ / a) a) (2 / a), by positivity, fun P hP h1 => ?_⟩
  have hP0 : 0 < P := by linarith
  have hT := P1298.peelingTime_pos h1
  have e1 : P₁ ≤ a * P := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
    rw [div_le_iff₀ ha] at this; linarith
  have e2 : a ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have e3 : 1 < a * P := by
    have := (le_max_right _ _).trans hP
    rw [div_le_iff₀ ha] at this; linarith
  have hK : 0 < a * P := by positivity
  have h2 := H (a * P) e1 e3
  have h3 : (steps {m | a < |(m.2 : ℝ)| / P}).toReal ≤ ∫ m, cap (a * P) m ∂steps := by
    have := setIntegral_const (μ := steps) (s := {m | a < |(m.2 : ℝ)| / P}) (1 : ℝ)
    rw [smul_eq_mul, mul_one, measureReal_def] at this
    rw [← this, ← integral_indicator (Set.to_countable _).measurableSet]
    refine integral_mono ((integrable_const (1:ℝ)).indicator (Set.to_countable _).measurableSet) (integrable_cap tail _) fun m => ?_
    by_cases hm : a < |(m.2 : ℝ)| / P
    · rw [indicator_of_mem (by exact hm), cap_large hK ((lt_div_iff₀ hP0).1 hm)]
    · rw [indicator_of_notMem (by exact hm)]; exact cap_nonneg _ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top steps _)]
  refine ENNReal.ofReal_le_ofReal (h3.trans (h2.trans ?_))
  have h4 := log_scale ha h1 e2
  rw [log_time h1] at h4
  calc _ ≤ 80 * (2 * (Real.pi ^ 2 / 2 * P / F05.peelingTime P) / (a * P)) := by gcongr
    _ = _ := by field_simp

def sides : Finset F14.Side := {.left, .right}
lemma mem_sides (s : F14.Side) : s ∈ sides := by cases s <;> simp [sides]
lemma sides_card : sides.card ≤ 2 := Finset.card_le_two

/-- Integers in a window. -/
lemma window_card (a b : ℝ) (h : a ≤ b) : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le b
  have h2 := Int.le_ceil a
  rcases le_total 0 (⌊b⌋ + 1 - ⌈a⌉) with h3 | h3
  · have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ⌊b⌋ + 1 - ⌈a⌉ := by rw [Int.toNat_of_nonneg h3]; push_cast; ring
    rw [Int.cast_natCast] at this
    rw [this]; linarith
  · rw [Int.toNat_of_nonpos h3]; push_cast; linarith

/-- A step in a window of sizes. -/
lemma step_window {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ x : ℝ, a ≤ x - ε →
    steps {m | x - ε < |(m.2 : ℝ)| / P ∧ |(m.2 : ℝ)| / P < x + ε} ≤ ENNReal.ofReal (C * ε / F05.peelingTime P) := by
  obtain ⟨C, K₀, hC, H⟩ := P1507.weight_le tail
  refine ⟨12 * (C * Real.pi ^ 2 / a ^ 2), by positivity, fun ε hε => ⟨max (max (K₀ / a) a) (max (1 / ε) (2 / a)), fun P hP h1 x hx => ?_⟩⟩
  have hP0 : 0 < P := by linarith
  have hT := P1298.peelingTime_pos h1
  have e1 : K₀ ≤ a * P := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hP)
    rw [div_le_iff₀ ha] at this; linarith
  have e2 : a ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hP)
  have e3 : 1 ≤ ε * P := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hP)
    rw [div_le_iff₀ hε] at this; linarith
  set M := C * (Real.pi ^ 2 / (a ^ 2 * P * F05.peelingTime P)) with hM
  have hM0 : 0 < M := by positivity
  have hw : ∀ m : S08.RawMove, x - ε < |(m.2 : ℝ)| / P → steps {m} ≤ ENNReal.ofReal M := by
    intro m hm
    have h2 := H (a * P) e1 m.2 ((lt_div_iff₀ hP0).1 (hx.trans_lt hm))
    rw [steps_eq, moveLaw_singleton]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    have h4 := log_scale ha h1 e2
    rw [log_time h1] at h4
    calc _ ≤ C * (2 * (Real.pi ^ 2 / 2 * P / F05.peelingTime P) / (a * P) ^ 2) := by gcongr
      _ = M := by rw [hM]; field_simp
  let I := Finset.Icc ⌈(x - ε) * P⌉ ⌊(x + ε) * P⌋
  let S : Finset S08.RawMove := (sides ×ˢ I) ∪ (sides ×ˢ I).image fun m => (m.1, -m.2)
  have hsub : {m : S08.RawMove | x - ε < |(m.2 : ℝ)| / P ∧ |(m.2 : ℝ)| / P < x + ε} ⊆
      ⋃ m ∈ S.filter (fun m => x - ε < |(m.2 : ℝ)| / P), {m} := by
    rintro ⟨s, d⟩ ⟨h2, h3⟩
    simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_right', Finset.mem_filter]
    refine ⟨?_, h2⟩
    have h4 := (lt_div_iff₀ hP0).1 h2
    have h5 := (div_lt_iff₀ hP0).1 h3
    dsimp only at h4 h5
    rcases le_total 0 (d : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at h4 h5
      exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨mem_sides _, Finset.mem_Icc.2 ⟨Int.ceil_le.2 h4.le, Int.le_floor.2 h5.le⟩⟩)
    · rw [abs_of_nonpos h0] at h4 h5
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, -d), Finset.mem_product.2 ⟨mem_sides _, Finset.mem_Icc.2
        ⟨Int.ceil_le.2 (by push_cast; exact h4.le), Int.le_floor.2 (by push_cast; exact h5.le)⟩⟩, by simp⟩)
  have hcard : (S.card : ℝ) ≤ 12 * (ε * P) := by
    have h2 : S.card ≤ 4 * I.card := by
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans ?_)
      rw [Finset.card_product]; have := sides_card; nlinarith
    have h3 := window_card ((x - ε) * P) ((x + ε) * P) (by nlinarith)
    have h4 : (S.card : ℝ) ≤ 4 * I.card := by exact_mod_cast h2
    have h5 : (I.card : ℝ) ≤ (x + ε) * P - (x - ε) * P + 1 := h3
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun m hm => hw m (Finset.mem_filter.1 hm).2).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : ((S.filter (fun m => x - ε < |(m.2 : ℝ)| / P)).card : ℝ) ≤ 12 * (ε * P) :=
    le_trans (by exact_mod_cast Finset.card_filter_le _ _) hcard
  calc _ ≤ 12 * (ε * P) * M := by gcongr
    _ = _ := by rw [hM]; field_simp

/-- One prescribed step and the end point: the other steps still carry the bound of the end point. -/
lemma one_step (n : ℕ) (i : Fin (n + 1)) (S : Set S08.RawMove) (z : ℤ × ℤ) {B : ℝ≥0∞}
    (hB : ∀ y, S12.endpointLaw n {y} ≤ B) : words (n + 1) {v | S12.integerEndpoint v = z ∧ v i ∈ S} ≤ steps S * B := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => steps) i
  let A : Set (S08.RawMove × (Fin n → S08.RawMove)) := {p | P1507.vz p.1 + S12.integerEndpoint p.2 = z ∧ p.1 ∈ S}
  have hA : MeasurableSet A := (Set.to_countable _).measurableSet
  have e : {v : Fin (n + 1) → S08.RawMove | S12.integerEndpoint v = z ∧ v i ∈ S} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S08.RawMove) i) ⁻¹' A := by
    ext v
    simp only [mem_ofPred_eq, mem_preimage, A, P1507.end_eq, Fin.sum_univ_succAbove _ i]
    rfl
  change (Measure.pi fun _ : Fin (n + 1) => steps) _ ≤ _
  rw [e, hp.measure_preimage hA.nullMeasurableSet]
  change (steps.prod (words n)) A ≤ _
  rw [Measure.prod_apply hA, mul_comm, ← lintegral_indicator_const (Set.to_countable S).measurableSet]
  refine lintegral_mono fun m => ?_
  by_cases hm : m ∈ S
  · rw [indicator_of_mem hm]
    refine le_trans ?_ (hB (z - P1507.vz m))
    rw [S12.endpointLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    exact measure_mono fun v hv => eq_sub_of_add_eq' hv.1
  · have : Prod.mk m ⁻¹' A = ∅ := by ext v; simp [A, hm]
    rw [this, measure_empty]; exact zero_le

end CriticalFK.P1956
