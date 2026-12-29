import CriticalFK.P29RadialIncrements
import CriticalFK.P29Rectangle

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Energy on the four coordinate lines supporting a centered square. -/
def squareSliceEnergy (F : ℂ → ℝ) (c : ℂ) (t : ℝ) : ℝ :=
  (∫ x : ℝ, F (coordinateLine 1 (c.re - t) x)) +
  (∫ x : ℝ, F (coordinateLine 1 (c.re + t) x)) +
  (∫ x : ℝ, F (coordinateLine 0 (c.im - t) x)) +
  (∫ x : ℝ, F (coordinateLine 0 (c.im + t) x))

/-- The boundary energy of a square controls displacement between its center
and every point inside, using openness of the homeomorphism. -/
theorem square_displacement_sq_le (f : OpenPartialHomeomorph ℂ ℂ)
    {c p : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hs : rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t) ⊆ f.source)
    {F : ℂ → ℝ} (hF : ∀ z, 0 ≤ F z)
    (hside : ∀ i : Fin 2, ∀ y ∈ ({transverse i c - t, transverse i c + t} : Set ℝ),
      ∀ u ∈ Icc (coordinate i c - t) (coordinate i c + t),
      ∀ v ∈ Icc (coordinate i c - t) (coordinate i c + t),
      dist (f (coordinateLine i y u)) (f (coordinateLine i y v)) ^ 2 ≤
        dist u v * ∫ x : ℝ, F (coordinateLine i y x))
    (hp : p ∈ rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t)) :
    dist (f p) (f c) ^ 2 ≤ 32 * t * squareSliceEnergy F c t := by
  let E₁ := ∫ x : ℝ, F (coordinateLine 1 (c.re - t) x)
  let E₂ := ∫ x : ℝ, F (coordinateLine 1 (c.re + t) x)
  let E₃ := ∫ x : ℝ, F (coordinateLine 0 (c.im - t) x)
  let E₄ := ∫ x : ℝ, F (coordinateLine 0 (c.im + t) x)
  let A := Real.sqrt (2 * t * E₁)
  let B := Real.sqrt (2 * t * E₂)
  let C := Real.sqrt (2 * t * E₃)
  let D := Real.sqrt (2 * t * E₄)
  have hE (i : Fin 2) (y : ℝ) : 0 ≤ ∫ x : ℝ, F (coordinateLine i y x) :=
    integral_nonneg fun x => hF _
  have hsqA : A ^ 2 = 2 * t * E₁ := Real.sq_sqrt (mul_nonneg (by positivity) (hE _ _))
  have hsqB : B ^ 2 = 2 * t * E₂ := Real.sq_sqrt (mul_nonneg (by positivity) (hE _ _))
  have hsqC : C ^ 2 = 2 * t * E₃ := Real.sq_sqrt (mul_nonneg (by positivity) (hE _ _))
  have hsqD : D ^ 2 = 2 * t * E₄ := Real.sq_sqrt (mul_nonneg (by positivity) (hE _ _))
  have hb (i : Fin 2) (y : ℝ) (hy : y ∈ ({transverse i c - t, transverse i c + t} : Set ℝ))
      (u : ℝ) (hu : u ∈ Icc (coordinate i c - t) (coordinate i c + t)) :
      dist (f (coordinateLine i y u)) (f (coordinateLine i y (coordinate i c - t))) ≤
        Real.sqrt (2 * t * ∫ x : ℝ, F (coordinateLine i y x)) := by
    apply Real.le_sqrt_of_sq_le
    apply (hside i y hy u hu (coordinate i c - t) ⟨le_rfl, by linarith⟩).trans
    apply mul_le_mul_of_nonneg_right _ (hE i y)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2]
  have hd : ∀ z ∈ rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t),
      dist (f z) (f (Complex.mk (c.re - t) (c.im - t))) ≤ A + B + C + D := by
    intro z hz
    exact rectangle_displacement_bound f (by linarith) (by linarith) hs
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (hb 1 _ (by simp [transverse])) (hb 1 _ (by simp [transverse]))
      (hb 0 _ (by simp [transverse])) (hb 0 _ (by simp [transverse])) hz
  have hc : c ∈ rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t) := by
    constructor <;> constructor <;> linarith
  have hdist : dist (f p) (f c) ≤ 2 * (A + B + C + D) := by
    have htri := dist_triangle (f p) (f (Complex.mk (c.re - t) (c.im - t))) (f c)
    rw [dist_comm (f (Complex.mk (c.re - t) (c.im - t))) (f c)] at htri
    linarith [hd p hp, hd c hc]
  have hsum : (A + B + C + D) ^ 2 ≤ 4 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) := by
    nlinarith [sq_nonneg (A - B), sq_nonneg (C - D), sq_nonneg (A + B - C - D)]
  have hdist2 := pow_le_pow_left₀ dist_nonneg hdist 2
  change dist (f p) (f c) ^ 2 ≤ 32 * t * (E₁ + E₂ + E₃ + E₄)
  nlinarith

end CriticalFK.P29
