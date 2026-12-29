import CriticalFK.P571Transfer
import CriticalFK.P30Clock
import CriticalFK.P313Variational

/-! P557, deterministic part of U8.5-advance (p. 146), first half: ordered pieces of a curve, and the projection
argument which turns a finite cover by small holes into a lower bound for the sum of their radii. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.P571

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The visits of one piece, outside its right end, are visits of the whole curve during these times. -/
theorem mult_seg_le (γ : Curve X) {a b : Time} (hab : a < b) {x : X} (hx : γ b ≠ x) :
    S15.multiplicity (γ.comp (seg a b)) x ≤ P30.multOn γ (P30.cell a b) x := by
  have hinj : Function.Injective (seg a b) := by
    intro s t h
    have h1 := congrArg (fun u : Time => (u : ℝ)) h
    simp only [seg_val hab.le] at h1
    have h2 : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 hab
    exact Subtype.ext (mul_right_cancel₀ h2.ne' (by linarith))
  refine ENat.toENNReal_le.2 (encard_le_encard_of_injOn (f := seg a b) (fun s hs => ?_) hinj.injOn)
  have hs' : γ (seg a b s) = x := hs
  have hm := seg_mem hab.le s
  exact ⟨⟨hm.1, lt_of_le_of_ne (show (seg a b s : ℝ) ≤ b from hm.2)
    (fun h => hx (by rw [← hs', Subtype.ext h]))⟩, hs'⟩

theorem arcMeasure_seg_le (γ : Curve X) {a b : Time} (hab : a < b) :
    arcMeasure (γ.comp (seg a b)) ≤ P30.arcOn γ a b := by
  refine withDensity_mono ?_
  filter_upwards [P30.ae_notMem_countable (countable_singleton (γ b))] with x hx
  exact mult_seg_le γ hab fun h => hx h.symm

theorem sum_arcOn (γ : Curve X) : ∀ (n : ℕ) (t : Fin (n + 1) → Time), StrictMono t →
    ∑ i : Fin n, P30.arcOn γ (t i.castSucc) (t i.succ) ≤ P30.arcOn γ (t 0) (t (Fin.last n))
  | 0, t, _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact Measure.zero_le _
  | n + 1, t, ht => by
    have ih := sum_arcOn γ n (fun i => t i.castSucc) (fun i j h => ht (by exact h))
    rw [Fin.sum_univ_castSucc]
    have h1 : ((t (Fin.last n).castSucc : Time) : ℝ) ≤ t (Fin.last n).succ :=
      (ht (Fin.castSucc_lt_succ)).le
    have h0 : ((t 0 : Time) : ℝ) ≤ t (Fin.last n).castSucc := ht.monotone (Fin.zero_le _)
    have h2 := P30.arcOn_add γ h0 h1
    rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, h2]
    exact add_le_add (by simpa using ih) le_rfl

/-- Ordered pieces of a curve charge at most as much as the curve. -/
theorem sum_pieces_le (γ : Curve X) (g : X → ℝ≥0∞) (n : ℕ) (t : Fin (n + 1) → Time) (ht : StrictMono t) :
    ∑ i : Fin n, lineIntegral g (γ.comp (seg (t i.castSucc) (t i.succ))) ≤ lineIntegral g γ := by
  simp only [lineIntegral]
  rw [← lintegral_finsetSum_measure]
  refine lintegral_mono' ?_ le_rfl
  refine (Finset.sum_le_sum fun i _ => arcMeasure_seg_le γ (ht (Fin.castSucc_lt_succ))).trans ?_
  refine (sum_arcOn γ n t ht).trans ?_
  rw [← P30.arcOn_full]
  exact P30.arcOn_le γ (by rw [P30.cell_univ]; exact subset_univ _)

theorem lineIntegral_comp_le (γ : Curve X) (g : X → ℝ≥0∞) (f : C(Time, Time)) (hf : Monotone f ∨ Antitone f) :
    lineIntegral g (γ.comp f) ≤ lineIntegral g γ :=
  lintegral_mono' (P30.arcMeasure_comp_le γ f hf) le_rfl

/-- Orthogonal projection on the line through the ends: if every point of the path lies in at least `m` of the
balls of radius `r s / 4`, the radii of the balls which the path meets have sum at least `2 m` times the advance. -/
theorem radii_sum {ι : Type*} (S : Finset ι) (z : ι → ℂ) (r : ι → ℝ) (hr : ∀ s ∈ S, 0 < r s) (p : Curve ℂ)
    {m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ t, m ≤ ((S.filter fun s => p t ∈ Metric.ball (z s) (r s / 4)).card : ℝ)) :
    2 * m * dist (p ⟨0, by norm_num⟩) (p ⟨1, by norm_num⟩) ≤
      ∑ s ∈ S.filter (fun s => ∃ t, p t ∈ Metric.ball (z s) (r s / 4)), r s := by
  set S' := S.filter (fun s => ∃ t, p t ∈ Metric.ball (z s) (r s / 4)) with hS'
  set p0 := p ⟨0, by norm_num⟩
  set p1 := p ⟨1, by norm_num⟩
  set D := dist p0 p1 with hD
  have hrs : 0 ≤ ∑ s ∈ S', r s := Finset.sum_nonneg fun s hs => (hr s (Finset.mem_filter.1 hs).1).le
  rcases eq_or_lt_of_le (show 0 ≤ D from dist_nonneg) with h0 | hpos
  · rw [show D = 0 from h0.symm]; simpa using hrs
  let u : ℂ := (p1 - p0) / D
  have hu : ‖u‖ = 1 := by
    have : ‖p1 - p0‖ = D := by rw [hD, dist_comm, dist_eq_norm]
    simp only [u, norm_div, this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact div_self (show D ≠ 0 from hpos.ne')
  let φ : ℂ → ℝ := fun w => ((w - p0) * (starRingEnd ℂ) u).re
  have hφc : Continuous φ := by fun_prop
  have hlip : ∀ v w, dist (φ v) (φ w) ≤ dist v w := by
    intro v w
    have : φ v - φ w = ((v - w) * (starRingEnd ℂ) u).re := by
      simp only [φ, ← Complex.sub_re]; congr 1; ring
    rw [Real.dist_eq, this, dist_eq_norm]
    calc _ ≤ ‖(v - w) * (starRingEnd ℂ) u‖ := Complex.abs_re_le_norm _
      _ = ‖v - w‖ := by rw [norm_mul, Complex.norm_conj, hu, mul_one]
  have hφ0 : φ p0 = 0 := by simp [φ]
  have hφ1 : φ p1 = D := by
    have h1 : p1 - p0 = D * u := by
      simp only [u]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
    have h2 : (p1 - p0) * (starRingEnd ℂ) u = (D : ℂ) := by
      rw [h1, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    simp only [φ, h2, Complex.ofReal_re]
  have hsurj : ∀ y ∈ Icc 0 D, ∃ t, φ (p t) = y := by
    intro y hy
    have h01 : (⟨0, by norm_num⟩ : Time) ≤ ⟨1, by norm_num⟩ := by
      change (0 : ℝ) ≤ 1; norm_num
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc h01 (hφc.comp p.continuous).continuousOn
      (show y ∈ Icc (φ p0) (φ p1) by rwa [hφ0, hφ1])
    exact ⟨t, ht⟩
  have key : ENNReal.ofReal m * volume (Icc 0 D) ≤ ∑ s ∈ S', volume (Metric.ball (φ (z s)) (r s / 4)) := by
    rw [← setLIntegral_const]
    calc _ ≤ ∫⁻ y in Icc 0 D, ∑ s ∈ S', (Metric.ball (φ (z s)) (r s / 4)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
          refine setLIntegral_mono' measurableSet_Icc fun y hy => ?_
          obtain ⟨t, rfl⟩ := hsurj y hy
          have h1 : ∑ s ∈ S', (Metric.ball (φ (z s)) (r s / 4)).indicator (fun _ => (1 : ℝ≥0∞)) (φ (p t)) =
              ((S'.filter fun s => φ (p t) ∈ Metric.ball (φ (z s)) (r s / 4)).card : ℝ≥0∞) := by
            simp only [indicator_apply, Finset.sum_boole]
          rw [h1, ← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ((hc t).trans ?_)
          exact_mod_cast Finset.card_le_card fun s hs => by
            obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
            exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hs1, t, hs2⟩,
              Metric.mem_ball.2 ((hlip _ _).trans_lt (Metric.mem_ball.1 hs2))⟩
      _ ≤ ∫⁻ y, ∑ s ∈ S', (Metric.ball (φ (z s)) (r s / 4)).indicator (fun _ => (1 : ℝ≥0∞)) y :=
          setLIntegral_le_lintegral _ _
      _ = _ := by
          rw [lintegral_finsetSum _ fun s _ => measurable_const.indicator Metric.isOpen_ball.measurableSet]
          exact Finset.sum_congr rfl fun s _ => by
            rw [lintegral_indicator Metric.isOpen_ball.measurableSet]; simp
  have h3 : ∑ s ∈ S', volume (Metric.ball (φ (z s)) (r s / 4)) = ENNReal.ofReal (∑ s ∈ S', r s / 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s hs => by have := hr s (Finset.mem_filter.1 hs).1; positivity]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.volume_ball]; congr 1; ring
  rw [h3, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hm, ← Finset.sum_div] at key
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 key
  linarith

end CriticalFK.P557
