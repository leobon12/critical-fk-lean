import CriticalFK.P143HeightRenew
import CriticalFK.P143HeightBound

/-! # P143, part 11. Two independent Cauchy paths have no common record level -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P143
open F04 MoT.Lev

variable {μ : Measure SP}

/-- Both paths pass some level of the window `(a, 2a)` of a mesh `a / 2n` with small overshoot. -/
def bothHit (a : ℝ) (n : ℕ) : Set (SP × SP) :=
  ⋃ k ∈ Finset.Ico (2 * n) (2 * n + 2 * n),
    Hit (k * (a / (2 * n))) (2 * (a / (2 * n))) ×ˢ Hit (k * (a / (2 * n))) (2 * (a / (2 * n)))

lemma measurable_bothHit (hμ : IsC μ) (a : ℝ) (n : ℕ) : MeasurableSet (bothHit a n) :=
  Finset.measurableSet_biUnion _ fun _ _ => (measurable_Hit hμ _ _).prod (measurable_Hit hμ _ _)

lemma hit_unit (hμ : IsC μ) {η : ℝ} (hη : 0 < η) (x : ℝ) : μ (Hit (x * η) η) = μ (Hit x 1) := by
  have h := hit_scale hμ (c := ⟨η, hη.le⟩) hη x 1
  rw [← h]
  change _ = μ (Hit (η * x) (η * 1))
  rw [mul_one, mul_comm]

theorem common_levels_null (hμ : IsC μ) {a : ℝ} (ha : 0 < a) :
    (μ.prod μ) (⋂ n : ℕ, ⋂ _ : 1 ≤ n, bothHit a n) = 0 := by
  have := hμ.prob
  obtain ⟨C, hC⟩ := hit_bound hμ
  set Z := ⋂ n : ℕ, ⋂ _ : 1 ≤ n, bothHit a n with hZ
  let p : ℕ → ℝ≥0∞ := fun n => μ (Hit (n : ℝ) 1)
  have hpt : ∀ n, p n ≠ ⊤ := fun n => measure_ne_top _ _
  have hle : ∀ n : ℕ, 1 ≤ n → ∀ l : ℕ, 2 * n ≤ l →
      μ (Hit (l * (a / (2 * n))) (2 * (a / (2 * n)))) ≤ p n := by
    intro n hn l hl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hη : 0 < 2 * (a / (2 * n)) := by positivity
    have e : (l : ℝ) * (a / (2 * n)) = l / 2 * (2 * (a / (2 * n))) := by ring
    rw [e, hit_unit hμ hη]
    apply hit_anti hμ hn' _ zero_le_one
    have : (2 * n : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have b1 : ∀ n : ℕ, 1 ≤ n → (μ.prod μ) Z ≤ ((2 * n : ℕ) : ℝ≥0∞) * (p n * p n) := by
    intro n hn
    calc _ ≤ (μ.prod μ) (bothHit a n) := measure_mono (iInter₂_subset n hn)
      _ ≤ ∑ k ∈ Finset.Ico (2 * n) (2 * n + 2 * n), p n * p n := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [Measure.prod_prod]
          have h := hle n hn k (Finset.mem_Ico.1 hk).1
          exact mul_le_mul' h h
      _ = _ := by rw [Finset.sum_const]; simp
  have b2 : ∀ n : ℕ, 1 ≤ n → (∑ r ∈ Finset.Icc 2 n, p r * p r) * (μ.prod μ) Z ≤
      ((5 * n : ℕ) : ℝ≥0∞) * (p n * p n) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hη : 0 < a / (2 * n) := by positivity
    have h := second_moment (μ := μ) (μ' := μ) (fun k => measurable_Hit hμ _ _)
      (fun k => measurable_Hit hμ _ _) (hit_renews hμ hη n) (hit_renews hμ hη n) (2 * n) (2 * n)
    simp only [hit_unit hμ hη] at h
    calc _ ≤ (∑ r ∈ Finset.Icc 2 n, p r * p r) * (μ.prod μ) (bothHit a n) :=
          mul_le_mul_right (measure_mono (iInter₂_subset n hn)) _
      _ ≤ _ := h
      _ ≤ ∑ l ∈ Finset.range (2 * n + 2 * n + n), p n * p n := by
          refine Finset.sum_le_sum fun l _ => ?_
          split_ifs with hl
          · have h := hle n hn l hl
            exact mul_le_mul' h h
          · exact zero_le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 2
          omega
  have hreal : ((μ.prod μ) Z).toReal = 0 := by
    refine soft_zero (f := fun n => (p n).toReal ^ 2) (fun n => sq_nonneg _) ENNReal.toReal_nonneg
      (show (0 : ℝ) < 5 by norm_num) 2 hC ?_ ?_
    · intro n hn _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (hpt n) (hpt n))) (b1 n hn)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
      push_cast at h
      have : 0 ≤ (n : ℝ) * (p n).toReal ^ 2 := by positivity
      nlinarith
    · intro n hn _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (hpt n) (hpt n))) (b2 n hn)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (hpt r) (hpt r)] at h
      simp only [ENNReal.toReal_mul, ← pow_two, ENNReal.toReal_pow] at h
      push_cast at h
      linarith
  exact (ENNReal.toReal_eq_zero_iff _).1 hreal |>.resolve_right (measure_ne_top _ _)

/-- `-h` is a value or left limit at a time `s < t` which is a minimum so far. -/
def Lev (w : SP) (t : ℝ≥0) (h : ℝ) : Prop :=
  ∃ s < t, 0 < s ∧ (w.val s = -h ∨ Function.leftLim w.val s = -h) ∧ ∀ r < s, -h ≤ w.val r

lemma lev_hit {w : SP} {t : ℝ≥0} {h x ε : ℝ} (hl : Lev w t h) (h1 : x < h) (h2 : h < x + ε) :
    w ∈ HitB t x ε := by
  obtain ⟨s, hs, hs0, hv, hr⟩ := hl
  by_cases hsv : w.val s = -h
  · refine ⟨s, hs, h - x, by linarith, by linarith, fun r hrs => ?_⟩
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · linarith
    · linarith [hr r hlt]
  · have hv' := hv.resolve_left hsv
    have ht := w.property.tendsto_nhdsLT_leftLim s
    rw [hv'] at ht
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    obtain ⟨u, hu, hus⟩ := ((ht.eventually (Iio_mem_nhds (show -h < -x by linarith))).and
      self_mem_nhdsWithin).exists
    have hus' : u < s := hus
    exact ⟨u, hus'.trans hs, h - x, by linarith, hu, fun r hru => by linarith [hr r (hru.trans_lt hus')]⟩

/-- Every level of `(a, 2a]` lies in one of the cells. -/
lemma lev_cell {a h : ℝ} (ha : 0 < a) (h1 : a < h) (h2 : h ≤ 2 * a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ∈ Finset.Ico (2 * n) (2 * n + 2 * n), (k : ℝ) * (a / (2 * n)) < h ∧
      h < k * (a / (2 * n)) + 2 * (a / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set η := a / (2 * n) with hη
  have hη0 : 0 < η := by positivity
  have e : 2 * n * η = a := by rw [hη]; field_simp
  have hy : 0 < h / η := by have := ha.trans h1; positivity
  have hc1 := Nat.ceil_lt_add_one hy.le
  have hc2 := Nat.le_ceil (h / η)
  rw [div_le_iff₀ hη0] at hc2
  have hc1' : ((⌈h / η⌉₊ : ℝ) - 1) * η < h := by
    rw [← lt_div_iff₀ hη0]; linarith
  have hge : 2 * n + 1 ≤ ⌈h / η⌉₊ := by
    apply Nat.lt_ceil.2
    rw [lt_div_iff₀ hη0]
    push_cast
    linarith
  have hle : ⌈h / η⌉₊ ≤ 2 * n + 2 * n := by
    apply Nat.ceil_le.2
    rw [div_le_iff₀ hη0]
    push_cast
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
  refine ⟨2 * n + k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_, ?_⟩
  · have : ((2 * n + k : ℕ) : ℝ) = (⌈h / η⌉₊ : ℝ) - 1 := by rw [hk]; push_cast; ring
    rw [this]
    exact hc1'
  · have : ((2 * n + k : ℕ) : ℝ) = (⌈h / η⌉₊ : ℝ) - 1 := by rw [hk]; push_cast; ring
    rw [this]
    nlinarith

end CriticalFK.P143
