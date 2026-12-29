import CriticalFK.P266Disc
import CriticalFK.F01Coordinates

/-! P266: the boundary loops of the half-disc, of the disc with other speeds, and of the triangle. -/
noncomputable section
open Set Topology Metric
namespace CriticalFK.P266

theorem ex_im (x : ℝ) : (ex x).im = Real.sin (2 * Real.pi * x) := by
  unfold ex; exact Complex.exp_ofReal_mul_I_im _

theorem ex_im_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 0 ≤ (ex x).im := by
  rw [ex_im]
  have := Real.pi_pos
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

theorem ex_im_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : 0 < (ex x).im := by
  rw [ex_im]
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

theorem ex_im_neg {x : ℝ} (h0 : 1 / 2 < x) (h1 : x < 1) : (ex x).im < 0 := by
  have h : ex x = -ex (x - 1 / 2) := by
    rw [show x = (x - 1 / 2) + 1 / 2 by ring, ex_add, ex_half]; ring_nf
  rw [h, Complex.neg_im]
  linarith [ex_im_pos (x := x - 1 / 2) (by linarith) (by linarith)]

/-- A point of `K` at which a line leaves `K` is not interior. -/
theorem notMem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {z v : E}
    (h : ∀ t : ℝ, 0 < t → z + t • v ∉ K) : z ∉ interior K := by
  intro hz
  have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
  have h0 : (fun t : ℝ => z + t • v) ⁻¹' interior K ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hz))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h0
  exact h (ε / 2) (by positivity) (interior_subset (hb (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]; linarith)))

/-! The upper half-disc. -/

def halfDisc : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

theorem halfDisc_compact : IsCompact halfDisc :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem halfDisc_convex : Convex ℝ halfDisc :=
  (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)

theorem halfDisc_interior : interior halfDisc = {z | ‖z‖ < 1 ∧ 0 < z.im} := by
  unfold halfDisc
  rw [interior_inter, interior_closedBall _ one_ne_zero, Complex.interior_setOfPred_le_im]
  ext z; simp

theorem halfDisc_nonempty : (interior halfDisc).Nonempty := by
  rw [halfDisc_interior]
  refine ⟨((1 / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  · simp

theorem halfDisc_frontier : frontier halfDisc = {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im ∧ (‖z‖ = 1 ∨ z.im = 0)} := by
  rw [halfDisc_compact.isClosed.frontier_eq, halfDisc_interior]
  ext z
  simp only [halfDisc, mem_sdiff, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq, not_and, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases h1.lt_or_eq with h | h
    · exact Or.inr (le_antisymm (h3 h) h2)
    · exact Or.inl h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun h => ?_⟩
    rcases h3 with h3 | h3
    · exact absurd h3 h.ne
    · exact h3.le

/-- Once around the half-disc: the arc on `[0,p]`, the diameter on `[p,m]`. -/
def halfLoop (p m : ℝ) (x : ℝ) : ℂ :=
  if x ≤ p then ex (x / (2 * p)) else ((2 * (x - p) / (m - p) - 1 : ℝ) : ℂ)

theorem halfLoop_arc {p m x : ℝ} (h : x ≤ p) : halfLoop p m x = ex (x / (2 * p)) := ite_eq_left h

theorem halfLoop_line {p m x : ℝ} (hp : 0 < p) (h : p ≤ x) :
    halfLoop p m x = ((2 * (x - p) / (m - p) - 1 : ℝ) : ℂ) := by
  rcases h.eq_or_lt with h | h
  · subst h
    rw [halfLoop_arc le_rfl, show p / (2 * p) = 1 / 2 by field_simp, ex_half]; simp
  · exact ite_eq_right (not_le.mpr h)

theorem halfLoop_bdry {p m : ℝ} (hp : 0 < p) (hm : p < m) : IsBdry halfDisc m (halfLoop p m) := by
  have hmp : 0 < m - p := by linarith
  have arc : ∀ x, 0 ≤ x → x ≤ p → 0 ≤ x / (2 * p) ∧ x / (2 * p) ≤ 1 / 2 := by
    intro x h0 h1
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; linarith
  have lin : ∀ x, p ≤ x → x ≤ m → -1 ≤ 2 * (x - p) / (m - p) - 1 ∧ 2 * (x - p) / (m - p) - 1 ≤ 1 := by
    intro x h0 h1
    have h2 : 0 ≤ 2 * (x - p) / (m - p) := div_nonneg (by linarith) hmp.le
    have h3 : 2 * (x - p) / (m - p) ≤ 2 := by rw [div_le_iff₀ hmp]; nlinarith
    constructor <;> linarith
  have lin' : ∀ x, x < m → 2 * (x - p) / (m - p) - 1 < 1 := by
    intro x h1
    have h3 : 2 * (x - p) / (m - p) < 2 := by rw [div_lt_iff₀ hmp]; nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    unfold halfLoop
    refine Continuous.if_le (ex_continuous.comp (by fun_prop)) (by fun_prop) continuous_id continuous_const ?_
    rintro x rfl
    rw [show x / (2 * x) = 1 / 2 by field_simp, ex_half]; simp
  · rw [halfLoop_arc hp.le, halfLoop_line hp hm.le, zero_div, ex_zero]
    rw [show 2 * (m - p) / (m - p) - 1 = 1 by field_simp; norm_num]; simp
  · -- injective
    have mixed : ∀ x y, 0 ≤ x → x ≤ p → p < y → y < m → halfLoop p m x ≠ halfLoop p m y := by
      intro x y hx0 hx hy hym h
      rw [halfLoop_arc hx, halfLoop_line hp hy.le] at h
      have h1 : ‖ex (x / (2 * p))‖ = 1 := ex_norm _
      rw [h, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := lin' y hym
      have h3 : 0 < 2 * (y - p) / (m - p) := div_pos (by linarith) hmp
      have h4 : |2 * (y - p) / (m - p) - 1| < 1 := abs_lt.mpr ⟨by linarith, h2⟩
      exact h4.ne h1
    intro x hx y hy h
    rcases le_or_gt x p with h1 | h1 <;> rcases le_or_gt y p with h2 | h2
    · rw [halfLoop_arc h1, halfLoop_arc h2] at h
      have ha := arc x hx.1 h1; have hb := arc y hy.1 h2
      have := ex_injOn ⟨ha.1, by linarith⟩ ⟨hb.1, by linarith⟩ h
      field_simp at this; exact this
    · exact (mixed x y hx.1 h1 h2 hy.2 h).elim
    · exact (mixed y x hy.1 h2 h1 hx.2 h.symm).elim
    · rw [halfLoop_line hp h1.le, halfLoop_line hp h2.le] at h
      have := Complex.ofReal_injective h
      field_simp at this; linarith
  · rw [halfDisc_frontier]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases le_or_gt x p with h1 | h1
      · rw [halfLoop_arc h1]
        have ha := arc x hx.1 h1
        exact ⟨(ex_norm _).le, ex_im_nonneg ha.1 ha.2, Or.inl (ex_norm _)⟩
      · rw [halfLoop_line hp h1.le]
        have := lin x h1.le hx.2.le
        refine ⟨?_, ?_, Or.inr ?_⟩
        · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr this
        · rw [Complex.ofReal_im]
        · rw [Complex.ofReal_im]
    · rintro ⟨h1, h2, h3⟩
      have onArc : ‖z‖ = 1 → z ∈ halfLoop p m '' Ico 0 m := by
        intro hz
        obtain ⟨y, hy, rfl⟩ := exists_ex hz
        have hy' : y ≤ 1 / 2 := by
          by_contra hc
          exact absurd h2 (not_le.mpr (ex_im_neg (not_le.mp hc) hy.2))
        have h4 : y * (2 * p) ≤ p := by nlinarith
        refine ⟨y * (2 * p), ⟨by have := hy.1; positivity, by linarith⟩, ?_⟩
        rw [halfLoop_arc h4, mul_div_cancel_right₀ _ (by positivity)]
      by_cases hz : ‖z‖ = 1
      · exact onArc hz
      · have him := h3.resolve_left hz
        have hz' : z = (z.re : ℂ) := Complex.ext rfl (by rw [him, Complex.ofReal_im])
        have hr : |z.re| < 1 := by
          rw [hz', Complex.norm_real] at h1 hz; exact lt_of_le_of_ne h1 hz
        obtain ⟨h5, h6⟩ := abs_lt.mp hr
        refine ⟨p + (z.re + 1) / 2 * (m - p), ⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [halfLoop_line hp (by nlinarith), hz']
        congr 1
        simp only [Complex.ofReal_re]
        field_simp; ring

/-! The disc, with the speed changed at `p`. -/

def speedLoop (p q : ℝ) (x : ℝ) : ℂ :=
  if x ≤ p then ex (x / (2 * p)) else ex (1 / 2 + (x - p) / (2 * q))

theorem speedLoop_low {p q x : ℝ} (h : x ≤ p) : speedLoop p q x = ex (x / (2 * p)) := ite_eq_left h

theorem speedLoop_high {p q x : ℝ} (hp : 0 < p) (h : p ≤ x) :
    speedLoop p q x = ex (1 / 2 + (x - p) / (2 * q)) := by
  rcases h.eq_or_lt with h | h
  · subst h
    rw [speedLoop_low le_rfl, show p / (2 * p) = 1 / 2 by field_simp]; simp
  · exact ite_eq_right (not_le.mpr h)

theorem speedLoop_bdry {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsBdry (closedBall 0 1) (p + q) (speedLoop p q) := by
  have low : ∀ x, 0 ≤ x → x ≤ p → 0 ≤ x / (2 * p) ∧ x / (2 * p) ≤ 1 / 2 := by
    intro x h0 h1
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; linarith
  have high : ∀ x, p < x → x < p + q → 1 / 2 < 1 / 2 + (x - p) / (2 * q) ∧ 1 / 2 + (x - p) / (2 * q) < 1 := by
    intro x h0 h1
    have h2 : 0 < (x - p) / (2 * q) := div_pos (by linarith) (by positivity)
    have h3 : (x - p) / (2 * q) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    unfold speedLoop
    refine Continuous.if_le (ex_continuous.comp (by fun_prop)) (ex_continuous.comp (by fun_prop))
      continuous_id continuous_const ?_
    rintro x rfl
    rw [show x / (2 * x) = 1 / 2 by field_simp]; simp
  · rw [speedLoop_low hp.le, speedLoop_high hp (by linarith), zero_div, ex_zero]
    rw [show 1 / 2 + (p + q - p) / (2 * q) = 1 by field_simp; ring, ex_one]
  · intro x hx y hy h
    rcases le_or_gt x p with h1 | h1 <;> rcases le_or_gt y p with h2 | h2
    · rw [speedLoop_low h1, speedLoop_low h2] at h
      have ha := low x hx.1 h1; have hb := low y hy.1 h2
      have := ex_injOn ⟨ha.1, by linarith⟩ ⟨hb.1, by linarith⟩ h
      field_simp at this; exact this
    · rw [speedLoop_low h1, speedLoop_high hp h2.le] at h
      have ha := low x hx.1 h1; have hb := high y h2 hy.2
      have := ex_injOn ⟨ha.1, by linarith⟩ ⟨by linarith [hb.1], hb.2⟩ h
      linarith
    · rw [speedLoop_high hp h1.le, speedLoop_low h2] at h
      have ha := high x h1 hx.2; have hb := low y hy.1 h2
      have := ex_injOn ⟨by linarith [ha.1], ha.2⟩ ⟨hb.1, by linarith⟩ h
      linarith
    · rw [speedLoop_high hp h1.le, speedLoop_high hp h2.le] at h
      have ha := high x h1 hx.2; have hb := high y h2 hy.2
      have := ex_injOn ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ h
      field_simp at this; linarith
  · rw [frontier_closedBall 0 one_ne_zero]
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨x, -, rfl⟩
      unfold speedLoop; split_ifs <;> exact ex_norm _
    · intro hz
      obtain ⟨y, hy, rfl⟩ := exists_ex hz
      rcases le_or_gt y (1 / 2) with h | h
      · have h4 : y * (2 * p) ≤ p := by nlinarith
        refine ⟨y * (2 * p), ⟨by have := hy.1; positivity, by linarith⟩, ?_⟩
        rw [speedLoop_low h4, mul_div_cancel_right₀ _ (by positivity)]
      · refine ⟨p + (y - 1 / 2) * (2 * q), ⟨by nlinarith, by nlinarith [hy.2]⟩, ?_⟩
        rw [speedLoop_high hp (by nlinarith)]
        congr 1; field_simp; ring

end CriticalFK.P266
