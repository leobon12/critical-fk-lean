import CriticalFK.P127Length
import CriticalFK.S06DefsGeometry

/-! P127: a lower bound of the weight gives lower bounds of the path infimum and of the cost of an annulus. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06

theorem piece_le_weighted (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ → ℝ≥0∞) (p : ℝ → ℂ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t)
    (h1 : t ≤ 1) : (⨅ u ∈ Icc s t, w (p u)) * length D p s t ≤ weightedLength D w p := by
  let τ : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then s else if i = 2 then t else 1
  have hτ : Monotone τ := by
    refine monotone_nat_of_le_succ fun n => ?_
    rcases n with _ | _ | _ | n
    · simpa [τ] using h0
    · simpa [τ] using hst
    · simpa [τ] using h1
    · simp [τ]
  refine le_trans ?_ (le_iSup₂_of_le 3 τ (le_iSup₂_of_le hτ (by simp [τ]) (le_iSup_of_le (by simp [τ]) le_rfl)))
  have := Finset.single_le_sum (f := fun i => (⨅ u ∈ Icc (τ i) (τ (i + 1)), w (p u)) * length D p (τ i) (τ (i + 1)))
    (fun _ _ => zero_le) (Finset.mem_range.2 (by norm_num : 1 < 3))
  simpa [τ] using this

theorem const_mul_length_le {D : ℂ → ℂ → ℝ≥0∞} {w : ℂ → ℝ≥0∞} {p : ℝ → ℂ} {c : ℝ≥0∞} {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t)
    (h1 : t ≤ 1) (hc : ∀ u ∈ Icc s t, c ≤ w (p u)) : c * length D p s t ≤ weightedLength D w p :=
  (mul_le_mul_left (le_iInf₂ hc) _).trans (piece_le_weighted D w p h0 hst h1)

/-- A weight `≥ c` on `U`. -/
theorem lowerCost_weight {U : Set ℂ} {D D' : ℂ → ℂ → ℝ≥0∞} {w : ℂ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ p : InteriorPath U, length D' p.1 0 1 = weightedLength D w p.1) (hc : ∀ z ∈ U, c ≤ w z) (ε : ℝ) :
    c * lowerCost U D ε ≤ lowerCost U D' ε := by
  refine le_iInf₂ fun p hp => ?_
  rw [h p]
  exact (mul_le_mul_right (iInf₂_le p hp) c).trans (const_mul_length_le le_rfl zero_le_one le_rfl fun u hu => hc _ (p.2 u hu))

/-- A weight `≥ c` on the disk around the annulus. -/
theorem cross_weight {U : Set ℂ} {D D' : ℂ → ℂ → ℝ≥0∞} {w : ℂ → ℝ≥0∞} {c : ℝ≥0∞} (hD' : InteriorMetric U D')
    (h : ∀ p : InteriorPath U, length D' p.1 0 1 = weightedLength D w p.1) {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hU : Metric.closedBall z (2 * r) ⊆ U) (hc : ∀ v ∈ Metric.closedBall z (2 * r), c ≤ w v) :
    c * cross D z r ≤ cross D' z r := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  have hxU : x ∈ U := hU (Metric.mem_closedBall.2 (by rw [Metric.mem_sphere.1 hx]; linarith))
  have hyU : y ∈ U := hU (Metric.mem_closedBall.2 (by rw [Metric.mem_sphere.1 hy]))
  rw [hD'.2.2.2.2.2.2 x hxU y hyU]
  refine le_iInf fun p => le_iInf₂ fun hp0 hp1 => ?_
  rw [h p]
  obtain ⟨t0, t1, a1, a2, a3, a4, a5, a6⟩ := traverse_up (f := fun u => dist (p.1 u) z)
    (p.1.continuous.dist continuous_const) zero_le_one (by linarith : r ≤ 2 * r)
    (by rw [hp0]; exact (Metric.mem_sphere.1 hx).le) (by rw [hp1]; exact (Metric.mem_sphere.1 hy).ge)
  refine le_trans (mul_le_mul_right ?_ c) (const_mul_length_le a1 a2 a3 fun u hu => hc _ (Metric.mem_closedBall.2 (a6 u hu).2))
  exact (cross_le a4 a5).trans (two_le_length D p.1 le_rfl a2 le_rfl)

/-- The set cost in the plane is below the cost of an annulus for a larger interior metric. -/
theorem setCost_le_cross {U A B : Set ℂ} {D E : ℂ → ℂ → ℝ≥0∞} (hD : InteriorMetric U D) (hE : ∀ x ∈ U, ∀ y ∈ U, E x y ≤ D x y)
    {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hU : Metric.closedBall z (2 * r) ⊆ U) (hA : Metric.sphere z r ⊆ A)
    (hB : Metric.sphere z (2 * r) ⊆ B) {V : Set ℂ} (hUV : U ⊆ V) : setCost E V A B ≤ cross D z r := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  have hxU : x ∈ U := hU (Metric.mem_closedBall.2 (by rw [Metric.mem_sphere.1 hx]; linarith))
  have hyU : y ∈ U := hU (Metric.mem_closedBall.2 (by rw [Metric.mem_sphere.1 hy]))
  rw [hD.2.2.2.2.2.2 x hxU y hyU]
  refine le_iInf fun p => le_iInf₂ fun hp0 hp1 => ?_
  refine (iInf_le_of_le (⟨p.1, fun t ht => hUV (p.2 t ht)⟩ : InteriorPath V)
    (iInf₂_le_of_le (by rw [hp0]; exact hA hx) (by rw [hp1]; exact hB hy) le_rfl)).trans ?_
  refine iSup_mono fun n => iSup_mono fun t => iSup_mono fun ht => iSup_mono fun h0 => iSup_mono fun hn => ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have hm : ∀ j ≤ n, p.1 (t j) ∈ U := fun j hj => p.2 _ ⟨h0 ▸ ht (Nat.zero_le j), hn ▸ ht hj⟩
  exact hE _ (hm i hi.le) _ (hm (i + 1) hi)

end CriticalFK.P127
