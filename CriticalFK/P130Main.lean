import CriticalFK.P130Access
import CriticalFK.P130Join
import CriticalFK.P130State
import CriticalFK.S06StatementsEstimates
import CriticalFK.S06RepairP129
import CriticalFK.S06StatementsBoundary

/-! P130: E4.1, access from both ends of the strip with the explicit constant. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P130
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P120

theorem beta_pos {γ : ℝ} (h : 0 < γ) : 0 < beta γ := by
  have := gamma0_spec.2.2.1
  unfold beta; positivity

/-- Points of the strip near a label. -/
theorem near_label {z : ℂ} {u : Bool} (hz : z.im = side u) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ Str, dist y z < ε := by
  have hp := Real.pi_gt_three
  set η := min (ε / 2) 1 with hη
  have h1 : 0 < η := lt_min (by positivity) one_pos
  have h2 : η ≤ ε / 2 := min_le_left _ _
  have h3 : η ≤ 1 := min_le_right _ _
  refine ⟨z + ((if u then -η else η : ℝ) : ℂ) * Complex.I, mem_strip.2 ?_, ?_⟩
  · have e : (z + ((if u then -η else η : ℝ) : ℂ) * Complex.I).im = side u + if u then -η else η := by
      rw [Complex.add_im, hz]; simp
    rw [e]
    cases u <;> simp only [side, ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> linarith
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have : |if u then -η else η| = η := by cases u <;> simp [abs_of_pos h1]
    rw [this]; linarith

/-- Straight paths: access without any bound of the cost. -/
theorem access_free (r : Bool) {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, (z i).im = 0 ∨ (z i).im = Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ, v ∈ Str ∧ dist (S04.compactify v) (if r then 1 else -1) < ε ∧
      ∃ p : Fin n → InteriorPath Str, ∀ i, (p i).1 0 = v ∧
        dist (S04.compactify ((p i).1 1)) (S04.compactify (z i)) < ε := by
  have hp := Real.pi_gt_three
  obtain ⟨R, hR⟩ := compactify_near r hε
  have hs : ∀ x : ℝ, (⟨x, 1⟩ : ℂ) ∈ Str := fun x => mem_strip.2 ⟨by norm_num, by show (1 : ℝ) < _; linarith⟩
  set v : ℂ := ⟨if r then R else -R, 1⟩ with hv
  have key : ∀ i, ∃ p : InteriorPath Str, p.1 0 = v ∧ dist (S04.compactify (p.1 1)) (S04.compactify (z i)) < ε := by
    intro i
    obtain ⟨u, hu⟩ := side_cases (hz i)
    obtain ⟨ε', hε', hcont⟩ := Metric.continuousAt_iff.1 (compactify_cont (hz i)) ε hε
    obtain ⟨y, hy, hyz⟩ := near_label hu hε'
    refine ⟨⟨⟨fun t => v + (t : ℂ) * (y - v), by fun_prop⟩, fun t ht => ?_⟩, by simp, ?_⟩
    · have h1 := mem_strip.1 (hs (if r then R else -R)); have h2 := mem_strip.1 hy
      refine mem_strip.2 ?_
      show 0 < (v + (t : ℂ) * (y - v)).im ∧ (v + (t : ℂ) * (y - v)).im < Real.pi
      have e : (v + (t : ℂ) * (y - v)).im = (1 - t) * v.im + t * y.im := by simp; ring
      have hv1 : v.im = 1 := rfl
      rw [e, hv1]
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; constructor <;> linarith
      · constructor <;> nlinarith [mul_pos h h2.1, mul_pos h (sub_pos.2 h2.2), ht.2]
    · show dist (S04.compactify (v + ((1 : ℝ) : ℂ) * (y - v))) _ < ε
      rw [Complex.ofReal_one, one_mul, add_sub_cancel]
      exact hcont hyz
  choose p hp using key
  exact ⟨v, hs _, hR v (by cases r <;> simp [hv]), p, hp⟩

theorem tail_pos {M : Measure ℂ} (hM : GoodLen M) (u r : Bool) (x : ℝ) : 0 < tail M u r x := by
  cases r
  · refine (hM.2 u (x - 1) x (by linarith)).trans_le (measure_mono ?_)
    rintro w ⟨h1, -, h2⟩
    exact ⟨h1, by simpa using h2.le⟩
  · refine (hM.2 u x (x + 1) (by linarith)).trans_le (measure_mono ?_)
    rintro w ⟨h1, h2, -⟩
    exact ⟨h1, by simpa using h2.le⟩

/-- The powers of the perimeter. -/
theorem power_cancel {s α β : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (T : ℝ≥0∞) :
    ENNReal.ofReal (s ^ β) * (T / ENNReal.ofReal s) ^ α = ENNReal.ofReal (s ^ (β - α)) * T ^ α := by
  rw [ENNReal.div_rpow_of_nonneg _ _ hα, ENNReal.ofReal_rpow_of_pos hs, Real.rpow_sub hs,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hs _)]
  simp only [div_eq_mul_inv]; ring

/-- The sum of the slab majorants is at most a hundredth of the access constant. -/
theorem slab_total {γ θ s : ℝ} (hs : 0 < s) {ω : StripNoise} (h : ∀ k : ℤ, diskSlabRatio γ θ s ω k ≤
      ENNReal.ofReal (s ^ (beta γ - alpha γ θ) * boundaryScale γ ^ (-beta γ)) *
        shapePerimeter γ ω ^ (-(1 - θ) * beta γ) * lateralCoefficient γ θ ω.2 k *
        radialFactor (drift γ) (deficit θ) 10 4 ω.1 k) :
    4 * ∑' k, diskSlabRatio γ θ s ω k ≤ ENNReal.ofReal (s ^ (beta γ - alpha γ θ)) * accessConstant γ θ ω := by
  have h1 : ∑' k, diskSlabRatio γ θ s ω k ≤ ENNReal.ofReal (s ^ (beta γ - alpha γ θ)) *
      (ENNReal.ofReal (boundaryScale γ ^ (-beta γ)) * shapePerimeter γ ω ^ (-(1 - θ) * beta γ) *
        ∑' k : ℤ, lateralCoefficient γ θ ω.2 k * radialFactor (drift γ) (deficit θ) 10 4 ω.1 k) := by
    refine (ENNReal.tsum_le_tsum h).trans (le_of_eq ?_)
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    ring
  refine (mul_le_mul' (show (4 : ℝ≥0∞) ≤ 100 by norm_num) h1).trans (le_of_eq ?_)
  unfold accessConstant
  ring

/-- **E4.1.** -/
theorem E4_1_of (h1 : CriticalFK.S06.D4_6_proxy_repaired) (h2 : CriticalFK.S06.U4_6_versions_repaired)
    (h3 : CriticalFK.S06.U4_6_pullback_repaired) (h4 : CriticalFK.S06.U4_10_radial_repaired)
    (h5 : CriticalFK.S04.U4_1_marking) (h6 : CriticalFK.S04.L4_4_limit) : CriticalFK.S06.E4_1 := by
  intro θ hθ
  obtain ⟨γ₀, hγ₀, hrad⟩ := h4 θ hθ
  have h83 : Real.sqrt (8 / 3) < 2 := by
    rw [Real.sqrt_lt' two_pos]; norm_num
  refine ⟨max γ₀ (Real.sqrt (8 / 3)), ⟨hγ₀.1.trans_le (le_max_left _ _), max_lt hγ₀.2 h83⟩, ?_⟩
  intro γ hγ s hs hs0
  have hγ1 : γ₀ < γ := (le_max_left _ _).trans_lt hγ.1
  have hγ0 : 0 < γ := gamma0_spec.1.trans (hγ₀.1.trans hγ1)
  have hsub : Subcritical γ ∨ γ = 2 := by
    rcases hγ.2.eq_or_lt with h | h
    · exact Or.inr h
    · exact Or.inl ⟨(le_max_right _ _).trans_lt hγ.1, h⟩
  have hα : 0 ≤ alpha γ θ := mul_nonneg hθ.1.le (beta_pos hγ0).le
  have ac := shape_ac γ
  filter_upwards [good_len h5 h6 hsub, ac.ae_le (hrad γ ⟨hγ1, hγ.2⟩ s hs hs0),
    ac.ae_le (small_join h1 h2 h3 hγ0 hγ.2 hs (go true 0) (go_inj true 0)),
    ac.ae_le (small_join h1 h2 h3 hγ0 hγ.2 hs (go false 0) (go_inj false 0)),
    ac.ae_le (interior_ae h1 (measurable_disk γ hs) (loc_disk γ hs))] with ω g1 g2 g3 g4 g5
  have hM := g1 (s ω)
  set M := stripLength γ (S04.diskField γ (s ω) ω) with hMd
  have htot := slab_total (hs0 ω) g2
  intro r n z hz ε hε
  by_cases hK : accessConstant γ θ ω = ⊤
  · obtain ⟨v, hv, hv', p, hp⟩ := access_free r z hz hε
    refine ⟨v, hv, hv', p, fun i => ⟨(hp i).1, (hp i).2, ?_⟩⟩
    obtain ⟨u, hu⟩ := side_cases (hz i)
    have hT : M {w | w.im = (z i).im ∧ (if r then (z i).re ≤ w.re else w.re ≤ (z i).re)} = tail M u r (z i).re := by
      rw [hu]; rfl
    rw [hT, mul_assoc, power_cancel (hs0 ω) hα, hK, ENNReal.top_mul, top_add]
    · exact le_top
    · refine mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hs0 ω) _)).ne' ?_
      exact (ENNReal.rpow_pos (tail_pos hM u r _) ((tail_le _ _ _ _).trans_lt hM.1).ne).ne'
  · have hS : ∑' k, slabSum γ θ (weightedDistance Str (LD (S04.diskField γ (s ω) ω)) (upperWeight γ)) M k ≠ ⊤ := by
      have hlt : 4 * ∑' k, diskSlabRatio γ θ (s ω) ω k ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) htot
      intro h
      refine hlt ?_
      have h' : ∑' k, diskSlabRatio γ θ (s ω) ω k = ⊤ := h
      rw [h', ENNReal.mul_top (by norm_num)]
    obtain ⟨v, hv, hv', p, hp⟩ := access hα (semiMetric_of_interior g5) (upperWeight γ) hM hS r
      (by cases r; exacts [g4, g3]) z hz hε
    refine ⟨v, hv, hv', p, fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.trans (add_le_add ?_ le_rfl)⟩⟩
    rw [mul_assoc (accessConstant γ θ ω), power_cancel (hs0 ω) hα, ← mul_assoc (accessConstant γ θ ω),
      mul_comm (accessConstant γ θ ω)]
    exact mul_le_mul' htot le_rfl

end CriticalFK.P130
