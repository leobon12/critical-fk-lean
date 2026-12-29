import CriticalFK.P494Cell
import CriticalFK.P494Inputs
import CriticalFK.S48StatementsSphere

/-! P494: the coupling of all cells of small width, for large sizes. The constants are chosen in the order `ε₁`, `c`, `δ`, `δ₂`, `n`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

theorem error_le {K₀ K₁ Kc ε₁ δ₂ ew ε : ℝ} (h0 : 0 ≤ K₀) (h1 : 0 ≤ K₁) (hc : 0 ≤ Kc) (p1 : 0 ≤ ε₁) (p2 : 0 ≤ δ₂) (p3 : 0 ≤ ew) (hε : 0 ≤ ε)
    (e1 : (K₁ + K₀) * ε₁ ≤ ε / 3) (e2 : Kc * (ew + δ₂) ≤ ε / 3) : cellError K₀ K₁ Kc ε₁ δ₂ ew (ε / 3) ≤ ENNReal.ofReal ε := by
  unfold cellError
  rw [← ENNReal.ofReal_add h1 h0, ← ENNReal.ofReal_add p3 p2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The perimeter of the hole on the scale of the sphere. -/
theorem hole_window {a b c δ s x y z : ℝ} (ha : 0 < a) (h1 : δ ≤ c / 2) (h2 : δ ≤ 1) (hc : 0 < c) (hs : c ≤ s) (hs1 : s ≤ 1) (hz : z = x * y)
    (hx : |x - s| < δ) (hy : a / 2 ≤ y) (hy' : y ≤ b + 1) : a * c / 4 ≤ z ∧ z ≤ 2 * (b + 1) := by
  obtain ⟨x1, x2⟩ := abs_lt.1 hx
  have x3 : c / 2 ≤ x := by linarith
  have x4 : x ≤ 2 := by linarith
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  subst hz
  constructor
  · calc a * c / 4 = c / 2 * (a / 2) := by ring
      _ ≤ x * y := by gcongr
  · gcongr

theorem cell_uniform (hR : ReservoirTheorem) (hD : DiskTheorem) (hT : TreeExists) {a b : ℝ} (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc a b → J.Nonempty → ∀ k l : ℕ,
      (∀ t ∈ J, |(k : ℝ) / B n - t| ≤ η ∧ |(l : ℝ) / B n - t| ≤ η) →
      ∃ R : Measure (P191.CutCode × Seen), R.map Prod.fst ≤ scaleLaw J univ • cellCode n k l ∧ R.map Prod.snd ≤ limitLaw J ∧
        R {z | ¬ SeenNear ε n z.1 z.2} ≤ scaleLaw J univ * ENNReal.ofReal ε ∧
        scaleLaw J univ * cellCode n k l univ ≤ R univ + scaleLaw J univ * ENNReal.ofReal ε ∧
        limitLaw J univ ≤ R univ + scaleLaw J univ * ENNReal.ofReal ε := by
  obtain ⟨Ω, i1, i2, T, tree, -⟩ := hT
  have hb : 0 < b := ha.trans hab
  set K₀ := 4 * Real.exp (-2) / a ^ 2 with hK₀
  set K₁ := 4 * Real.exp (-2) / (a / 2) ^ 2 + 1 with hK₁
  have k0 : 0 < K₀ := by positivity
  have k1 : 0 < K₁ := by positivity
  obtain ⟨ε₀, e0, hs⟩ := seen_close ha hab hε
  set ε₁ := min (min ε₀ 1) (ε / (3 * (K₁ + K₀))) with hε₁
  have p1 : 0 < ε₁ := by positivity
  have q1 : ε₁ ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have q2 : ε₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have q3 : (K₁ + K₀) * ε₁ ≤ ε / 3 := by
    have h := min_le_right (min ε₀ 1) (ε / (3 * (K₁ + K₀)))
    rw [← hε₁, le_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨c, hc, hres⟩ := hR Ω T tree ε₁ p1
  set Kc := 4 * Real.exp (-2) / (a * c / 4) ^ 2 + 1 with hKc
  have kc : 0 < Kc := by positivity
  obtain ⟨δs, ds, hs⟩ := hs ε₁ p1 q1
  obtain ⟨δd, dd, hd⟩ := density_close reservoir_limit ha hab hc (show 0 < ε / 3 by positivity)
  set δ := min (min δs δd) (min (c / 2) (min (a / 6) 1)) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ δs := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δd := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ a / 6 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d5 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set δ₂ := min (min δ ε) (ε / (6 * Kc)) with hδ₂
  have w0 : 0 < ε / (6 * Kc) := by positivity
  have c0 : 0 < δ₂ := by positivity
  have c1 : δ₂ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : δ₂ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have c3 : Kc * (ε / (6 * Kc) + δ₂) ≤ ε / 3 := by
    calc _ ≤ Kc * (ε / (6 * Kc) + ε / (6 * Kc)) := by gcongr; exact min_le_right _ _
      _ = ε / 3 := by field_simp; ring
  obtain ⟨Nw, hw⟩ := word_small hε w0
  obtain ⟨Pk, hPk⟩ := eventually_atTop.1 (hres δ d0)
  obtain ⟨Pl, hPl⟩ := eventually_atTop.1 (hD Ω T tree 0 δ₂ c0)
  refine ⟨δ, d0, ?_⟩
  filter_upwards [hs, hd, P188.window_large (ulo := a / 2) (by positivity) (Pk + Pl + Nw + 1), P191.local_bound reservoir_limit (α := a / 2) (β := b + 1)
    (by positivity) (by linarith), P191.local_bound reservoir_limit (α := a * c / 4) (β := 2 * (b + 1) + a * c) (by positivity)
    (by nlinarith [mul_pos ha hc])] with n hs hd hlarge hb1 hbc J mJ hJ hJn k l hkl
  obtain ⟨hB, -, hlarge⟩ := hlarge
  obtain ⟨t₀, ht₀⟩ := hJn
  obtain ⟨x1, x2⟩ := abs_le.1 (hkl t₀ ht₀).1
  obtain ⟨y1, y2⟩ := abs_le.1 (hkl t₀ ht₀).2
  have t1 := (hJ ht₀).1
  have t2 := (hJ ht₀).2
  have xk : a / 2 ≤ (k : ℝ) / B n := by linarith
  have xl : a / 2 ≤ (l : ℝ) / B n := by linarith
  have xk' : (k : ℝ) / B n ≤ b + 1 := by linarith
  have xl' : (l : ℝ) / B n ≤ b + 1 := by linarith
  have Lk := hlarge k xk
  have Ll := hlarge l xl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have r1 : (1 / 2 : ℝ) * k ≤ l := by
    have : (1 / 2 : ℝ) * (k / B n) ≤ l / B n := by linarith
    rw [← mul_div_assoc] at this
    exact (div_le_div_iff_of_pos_right hB).1 this
  have r2 : (l : ℝ) ≤ 2 * k := by
    have : (l : ℝ) / B n ≤ 2 * (k / B n) := by linarith
    rw [← mul_div_assoc] at this
    exact (div_le_div_iff_of_pos_right hB).1 this
  obtain ⟨O, hO⟩ := hPk k (by omega)
  have H : CellInput J n k l ε ε₁ c δ δ₂ (ε / (6 * Kc)) K₁ Kc (ε / 3) := by
    refine ⟨hw k l (by omega) (by omega) r1 r2 (by omega), fun out => hb1 l out xl xl', fun p s h1 h2 h3 out => ?_, fun t ht s v h1 => ?_, ?_, ?_⟩
    · obtain ⟨z1, z2⟩ := hole_window (z := (p : ℝ) / B n) ha d3 d5 hc h1 h2 (by field_simp) h3 xk xk'
      exact hbc p out z1 (z2.trans (by nlinarith [mul_pos ha hc]))
    · have ht' := (hJ ht).1
      have h2 : a * c / 4 ≤ t * s := by
        have : a * c ≤ t * s := mul_le_mul ht' h1 hc.le (ha.le.trans ht')
        nlinarith [mul_pos ha hc]
      exact (P188.d_le (by positivity) h2).trans (by linarith)
    · intro p N V t s A A' ht h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact hd k l p N V t s A A' (hJ ht) ((hkl t ht).1.trans d2) ((hkl t ht).2.trans d2) h1 h2 (h3.trans d2) h4 (h5.trans d2) h6 (h7.trans d2) h8 h9
    · intro w D E t y R h1 h2 h3 ht h4 h5 h6 h7 h8 h9 h10 h11 h12
      exact hs k l w D E t y R h1 h2 h3 (hJ ht) ((hkl t ht).1.trans d1) ((hkl t ht).2.trans d1) h4 h5 h6 h7 h8 h9 h10 (h11.trans d1) h12
  have hE := error_le k0.le k1.le kc.le p1.le c0.le w0.le hε.le q3 c3
  obtain ⟨R, a1, a2, a3, a4, a5⟩ := cell_fixed tree mJ ha hJ hc q2 c1 c2 hO (hPl l (by omega)) H
  exact ⟨R, a1, a2, a3.trans (by gcongr), a4.trans (by gcongr), a5.trans (by gcongr)⟩

/-- The mass of one cell of codes is bounded. -/
theorem cell_bounded {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∀ᶠ n : ℕ in atTop, ∀ k l : ℕ, a / 2 ≤ (l : ℝ) / B n → (l : ℝ) / B n ≤ b + 1 →
    cellCode n k l univ ≤ ENNReal.ofReal (4 * Real.exp (-2) / (a / 2) ^ 2 + 1) := by
  filter_upwards [P191.local_bound reservoir_limit (α := a / 2) (β := b + 1) (by positivity) (by linarith)] with n h k l h1 h2
  exact cell_mass_le n k l fun out => h l out h1 h2

end CriticalFK.P494
