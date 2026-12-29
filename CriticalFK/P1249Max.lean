import CriticalFK.P25Green
import IGBlueprint.Lib.N79_2LocalZero

/-! P1249: a harmonic function on a punctured disc with bounded averages on a sequence
of discs around the puncture is bounded near the puncture. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal
open InteractingSLE InteractingSLE.GFF
open InnerProductSpace (HarmonicOnNhd)
namespace CriticalFK.P1249

/-- The open annulus. -/
def ann (b : ℂ) (r R : ℝ) : Set ℂ := {y | r < ‖y - b‖ ∧ ‖y - b‖ < R}

theorem ann_open (b : ℂ) (r R : ℝ) : IsOpen (ann b r R) := by
  have h : Continuous fun y : ℂ => ‖y - b‖ := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem ann_conn (b : ℂ) {r R : ℝ} (hr : 0 < r) : IsPreconnected (ann b r R) := by
  by_cases hR : 0 < R
  swap
  · have : ann b r R = ∅ := by
      ext y; simp only [ann, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    rw [this]; exact isPreconnected_empty
  have e : ann b r R = (fun z => exp z + b) '' (re ⁻¹' Ioo (Real.log r) (Real.log R)) := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : y - b ≠ 0 := norm_pos_iff.1 (hr.trans h1)
      refine ⟨log (y - b), ?_, by simp only [exp_log h0, sub_add_cancel]⟩
      rw [mem_preimage, log_re]
      exact ⟨Real.log_lt_log hr h1, Real.log_lt_log (hr.trans h1) h2⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      simp only [ann, mem_ofPred_eq, add_sub_cancel_right, norm_exp]
      exact ⟨(Real.log_lt_iff_lt_exp hr).1 h1, (Real.lt_log_iff_exp_lt hR).1 h2⟩
  rw [e]
  exact ((convex_Ioo _ _).linear_preimage reLm).isPreconnected.image _ (by fun_prop)

/-- Maximum principle on an annulus. -/
theorem max_ann {b : ℂ} {r R B : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : HarmonicOnNhd f {y | r ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ R}) (h1 : ∀ y, ‖y - b‖ = r → f y ≤ B)
    (h2 : ∀ y, ‖y - b‖ = R → f y ≤ B) : ∀ y ∈ ann b r R, f y ≤ B := by
  intro y hy
  have hsub : ann b r R ⊆ {y | r ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ R} := fun y h => ⟨h.1.le, h.2.le⟩
  have hc : IsClosed {y : ℂ | r ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ R} := by
    have h : Continuous fun y : ℂ => ‖y - b‖ := by fun_prop
    exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)
  have hb : Bornology.IsBounded (ann b r R) := isBounded_ball.subset
    (fun y h => (mem_ball_iff_norm.2 h.2 : y ∈ ball b R))
  have hne : ann b r R ≠ univ := fun h => by
    have := (h ▸ mem_univ b : b ∈ ann b r R).1
    rw [sub_self, norm_zero] at this; linarith
  have := IGBlueprint.Lib.N79_2.harmonic_nonpos (ann_open b r R) (ann_conn b hr) hb hne
    (f := fun y => f y - B)
    (fun y h => (hf y (hsub h)).sub (InnerProductSpace.harmonicAt_const _)) ?_ y hy
  · linarith
  intro ζ hζ hn ε hε
  have hz := closure_minimal hsub hc hζ
  have hcont := (hf ζ hz).1.continuousAt
  have hle : f ζ ≤ B := by
    by_cases k : ‖ζ - b‖ = r
    · exact h1 _ k
    · refine h2 _ (le_antisymm hz.2 (not_lt.1 fun h => hn ⟨lt_of_le_of_ne hz.1 (Ne.symm k), h⟩))
  have : ∀ᶠ w in 𝓝 ζ, f w < B + ε := hcont.eventually_lt continuousAt_const (by linarith)
  exact (this.filter_mono nhdsWithin_le_nhds).mono fun w hw => by linarith

theorem bump_le (x : ℂ) (δ : ℝ) (y : ℂ) : bumpFun x δ y ≤ 1 := by
  refine (bumpFun_le x δ y).trans ?_
  rw [expNegInvGlue]
  norm_num

/-- The value at a point is bounded by the average over a disc. -/
theorem abs_le_avg {f : ℂ → ℝ} {y : ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ} (hU : IsOpen U)
    (hf : HarmonicOnNhd f U) (hb : closedBall y δ ⊆ U) :
    ENNReal.ofReal (|f y| * (δ ^ 2 * bumpMass)) ≤ ∫⁻ x in closedBall y δ, ENNReal.ofReal |f x| := by
  have h1 := integral_mul_bumpFun_of_harmonic hU hf hδ hb
  have hM : 0 ≤ δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  have h2 : |f y| * (δ ^ 2 * bumpMass) = ‖∫ x, f x * bumpFun y δ x‖ := by
    rw [h1, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
  rw [h2, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_indicator measurableSet_closedBall]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ closedBall y δ
  · rw [indicator_of_mem hx, ← Real.enorm_eq_ofReal_abs]
    rw [enorm_mul]
    refine (mul_le_mul_right ?_ _).trans_eq (mul_one _)
    rw [Real.enorm_eq_ofReal (bumpFun_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.2 (bump_le _ _ _)
  · rw [bumpFun_eq_zero hδ (not_le.1 fun k => hx (mem_closedBall.2 k)).le]
    simp

/-- **Bounded averages along a sequence of discs give a bound near the puncture.** -/
theorem bdd_near {b : ℂ} {R K : ℝ} (hR : 0 < R) {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball b R \ {b}))
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (hl : Tendsto ρ atTop (𝓝 0))
    (h : ∃ᶠ i in atTop, ∫⁻ x in ball b (2 * ρ i), ENNReal.ofReal |f x| ≤
      ENNReal.ofReal (K * ρ i ^ 2)) :
    ∃ r B : ℝ, 0 < r ∧ ∀ y, 0 < ‖y - b‖ → ‖y - b‖ < r → |f y| ≤ B := by
  have hM := bumpMass_pos
  have hU : IsOpen (ball b R \ {b}) := isOpen_ball.sdiff isClosed_singleton
  set B : ℝ := 4 * |K| / bumpMass with hB
  have circ : ∀ i, 2 * ρ i < R → ∫⁻ x in ball b (2 * ρ i), ENNReal.ofReal |f x| ≤
      ENNReal.ofReal (K * ρ i ^ 2) → ∀ y, ‖y - b‖ = ρ i → |f y| ≤ B := by
    intro i hi hK y hy
    have hp := hρ i
    have hs : closedBall y (ρ i / 2) ⊆ ball b (2 * ρ i) \ {b} := fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      constructor
      · rw [mem_ball, dist_eq_norm]
        have := norm_add_le (x - y) (y - b)
        rw [sub_add_sub_cancel] at this; linarith
      · rintro rfl
        rw [norm_sub_rev, hy] at hx; linarith
    have h1 := abs_le_avg (half_pos hp) hU hf
      (hs.trans (sdiff_subset_sdiff_left (ball_subset_ball hi.le)))
    have h2 := (h1.trans (lintegral_mono_set (hs.trans sdiff_subset))).trans hK
    have h3 : |f y| * ((ρ i / 2) ^ 2 * bumpMass) ≤ |K| * ρ i ^ 2 := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans
        (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    rw [hB, le_div_iff₀ hM]
    have h4 : 0 < ρ i ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h4
    nlinarith
  have hev : ∀ᶠ i in atTop, 2 * ρ i < R := by
    have := hl.const_mul 2
    rw [mul_zero] at this
    exact this.eventually_lt_const hR
  obtain ⟨i, hi, hiR⟩ := (h.and_eventually hev).exists
  refine ⟨ρ i, B, hρ i, fun y h0 h1 => ?_⟩
  obtain ⟨j, hj, hjR, hjy⟩ :=
    (h.and_eventually (hev.and (hl.eventually_lt_const h0))).exists
  have ci := circ i hiR hi
  have cj := circ j hjR hj
  have hs : {y | ρ j ≤ ‖y - b‖ ∧ ‖y - b‖ ≤ ρ i} ⊆ ball b R \ {b} := fun x hx => by
    have := hρ i
    have := hρ j
    refine ⟨mem_ball_iff_norm.2 (by linarith [hx.2]), ?_⟩
    rintro rfl
    have := hx.1
    rw [sub_self, norm_zero] at this; linarith
  have a1 := max_ann (B := B) (hρ j) (fun x hx => hf x (hs hx))
    (fun x hx => (le_abs_self _).trans (cj x hx)) (fun x hx => (le_abs_self _).trans (ci x hx))
    y ⟨hjy, h1⟩
  have a2 := max_ann (B := B) (f := fun x => -f x) (hρ j) (fun x hx => (hf x (hs hx)).neg)
    (fun x hx => (neg_le_abs _).trans (cj x hx)) (fun x hx => (neg_le_abs _).trans (ci x hx))
    y ⟨hjy, h1⟩
  exact abs_le.2 ⟨by linarith, a1⟩

end CriticalFK.P1249
