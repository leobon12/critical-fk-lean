import CriticalFK.P393Short

/-! Chaining of short blocks, for every fixed duration. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P393
open CriticalFK.P33

variable {w : ℤ → ℝ}

/-- All integer pairs in the box of radius `R`. -/
def box (R : ℝ) : Finset S12.IntegerEndpoint :=
  Finset.Icc (-(⌊R⌋₊ : ℤ)) ⌊R⌋₊ ×ˢ Finset.Icc (-(⌊R⌋₊ : ℤ)) ⌊R⌋₊

lemma norm_box {R : ℝ} (hR : 0 ≤ R) {y : S12.IntegerEndpoint} (hy : y ∈ box R) :
    ‖realEnd y‖ ≤ R := by
  have hf := Nat.floor_le hR
  have key : ∀ k : ℤ, k ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) ⌊R⌋₊ → ‖(k : ℝ)‖ ≤ R := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h1 : (-(⌊R⌋₊ : ℝ)) ≤ k := by exact_mod_cast hk.1
    have h2 : (k : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hk.2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  rw [box, Finset.mem_product] at hy
  exact norm_prod_le_iff.2 ⟨key _ hy.1, key _ hy.2⟩

lemma card_box {R : ℝ} (hR : 0 ≤ R) : R ^ 2 ≤ ((box R).card : ℝ) := by
  have h1 := Nat.lt_floor_add_one R
  have e : (box R).card = (2 * ⌊R⌋₊ + 1) ^ 2 := by
    rw [box, Finset.card_product, Int.card_Icc, sq]
    congr 1 <;> omega
  rw [e]; push_cast
  have : (0 : ℝ) ≤ ⌊R⌋₊ := by positivity
  gcongr; linarith

/-- Induction on the number of blocks. -/
theorem chain (h : LogTail w) {κ a : ℝ} (ha : 0 < a) {P₁ : ℝ}
    (S : ∀ P ≥ P₁, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a (4 * a) → ∀ z : S12.IntegerEndpoint,
        ‖realEnd z‖ ≤ a * P →
        ENNReal.ofReal (1 / (16384 * a ^ 2) / P ^ 2) ≤ wordLaw w n (stay n (κ * P) z)) (k : ℕ) :
    ∃ c P₀ : ℝ, 0 < c ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a ((4 + k) * a) →
      ∀ z : S12.IntegerEndpoint, ‖realEnd z‖ ≤ a / 2 * P →
        ENNReal.ofReal (c / P ^ 2) ≤ wordLaw w n (stay n ((a / 2 + κ) * P) z) := by
  induction k with
  | zero =>
    refine ⟨1 / (16384 * a ^ 2), P₁, by positivity, fun P hP h1 n hn z hz => ?_⟩
    have hP0 : 0 < P := by linarith
    refine (S P hP h1 n (by simpa using hn) z (hz.trans (by nlinarith))).trans (measure_mono ?_)
    exact fun v hv => ⟨hv.1, fun j hj => (hv.2 j hj).trans (by nlinarith)⟩
  | succ k ih =>
    obtain ⟨c, P₀, hc, H⟩ := ih
    obtain ⟨P₂, D⟩ := eventually_duration (η := a / 2) (by positivity)
    set c₁ : ℝ := 1 / (16384 * a ^ 2) with hc₁
    have hc₁0 : 0 < c₁ := by positivity
    refine ⟨min c ((a / 2) ^ 2 * (c * c₁)), max P₀ (max P₁ P₂), by positivity,
      fun P hP h1 n hn z hz => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hP
    obtain ⟨p0, p1, p2⟩ := hP
    have hP0 : 0 < P := by linarith
    have hk0 : (0 : ℝ) ≤ k := by positivity
    by_cases hcase : duration P n ≤ (4 + k) * a
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (H P p0 h1 n ⟨hn.1, hcase⟩ z hz)
      gcongr; exact min_le_left _ _
    · rw [not_le] at hcase
      have hd := abs_le.1 (D P p2 h1 (3 * a / 2) (by positivity))
      set r := S12.stepCount P (3 * a / 2) with hr
      have hr1 : a ≤ duration P r := by linarith
      have hr2 : duration P r ≤ 2 * a := by linarith
      have hn2 : duration P n ≤ (5 + k) * a := by
        have := hn.2; push_cast at this; linarith
      have hka : 0 ≤ (k : ℝ) * a := by positivity
      have hT := peelingTime_pos h1
      have hrn : r ≤ n := by
        have e : duration P r ≤ duration P n := by nlinarith
        unfold duration at e
        rw [div_le_div_iff_of_pos_right hT] at e
        exact_mod_cast e
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
      have hm : duration P m = duration P (m + r) - duration P r := by
        rw [← duration_sub hrn, Nat.add_sub_cancel]
      have dm : duration P m ∈ Icc a ((4 + k) * a) := by
        rw [hm]; constructor <;> nlinarith
      have hR : 0 ≤ a / 2 * P := by positivity
      have hbox := stay_append_ge h (m := m) (r := r) (K := (a / 2 + κ) * P) (L := κ * P)
        (K' := (a / 2 + κ) * P) (box (a / 2 * P)) (fun y hy => norm_box hR hy) le_rfl
        (by linarith) z
      refine le_trans ?_ hbox
      have each : ∀ y ∈ box (a / 2 * P), ENNReal.ofReal (c / P ^ 2 * (c₁ / P ^ 2)) ≤
          wordLaw w m (stay m ((a / 2 + κ) * P) y) * wordLaw w r (stay r (κ * P) (z - y)) := by
        intro y hy
        have hy' := norm_box hR hy
        rw [ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (H P p0 h1 m dm y hy') (S P p1 h1 r ⟨hr1, by linarith⟩ (z - y) ?_)
        have e : realEnd (z - y) = realEnd z - realEnd y := by
          unfold realEnd; ext <;> simp
        rw [e]; exact (norm_sub_le _ _).trans (by linarith)
      refine le_trans ?_ (Finset.sum_le_sum each)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc min c ((a / 2) ^ 2 * (c * c₁)) / P ^ 2 ≤ (a / 2) ^ 2 * (c * c₁) / P ^ 2 := by
            gcongr; exact min_le_right _ _
        _ = (a / 2 * P) ^ 2 * (c / P ^ 2 * (c₁ / P ^ 2)) := by field_simp
        _ ≤ _ := by gcongr; exact card_box hR

/-- Lower mass of words which stay in the box of radius `κ P`, for all
durations in a compact interval; the end point runs over ALL integer pairs of
a small box. The box may be taken as small as one likes. -/
theorem stay_mass_ge (h : LogTail w) {κ b A : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    ∃ η c P₀ : ℝ, 0 < η ∧ η ≤ b ∧ 0 < c ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ,
      duration P n ∈ Icc b A → ∀ z : S12.IntegerEndpoint, ‖realEnd z‖ ≤ η * P →
        ENNReal.ofReal (c / P ^ 2) ≤ wordLaw w n (stay n (κ * P) z) := by
  obtain ⟨a₀, ha₀, H⟩ := short_block h (half_pos hκ)
  set a := min a₀ (min b κ) with hadef
  have ha : 0 < a := by positivity
  have h1 : a ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : a ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨P₁, S⟩ := H a ha (min_le_left _ _)
  obtain ⟨c, P₀, hc, G⟩ := chain h ha S ⌈A / a⌉₊
  refine ⟨a / 2, c, P₀, by positivity, by linarith, hc, fun P hP hP1 n hn z hz => ?_⟩
  have hA : A ≤ (4 + ⌈A / a⌉₊) * a := by
    have := Nat.le_ceil (A / a)
    rw [div_le_iff₀ ha] at this; nlinarith
  refine (G P hP hP1 n ⟨h1.trans hn.1, hn.2.trans hA⟩ z hz).trans (measure_mono ?_)
  exact fun v hv => ⟨hv.1, fun j hj => (hv.2 j hj).trans (by nlinarith)⟩

end CriticalFK.P393
