import CriticalFK.ST2Coordinates
import CriticalFK.ST3Sphere

/-! P350: planar circles on the sphere: small neighbourhoods with connected complement, separation by
a circle, and the choice of a family of circles which separates marks. -/

noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P350

/-- The inside and the outside of the circle `|w - c| = r` on the sphere. -/
def inside (c : ℂ) (r : ℝ) : Set ST2.Sphere := pt '' Metric.ball c r
def outside (c : ℂ) (r : ℝ) : Set ST2.Sphere := (pt '' Metric.closedBall c r)ᶜ

theorem isOpen_inside (c : ℂ) (r : ℝ) : IsOpen (inside c r) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem isOpen_outside (c : ℂ) (r : ℝ) : IsOpen (outside c r) :=
  OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall c r⟩

theorem pt_injective : Function.Injective (pt : ℂ → ST2.Sphere) := OnePoint.coe_injective

theorem mem_inside {c w : ℂ} {r : ℝ} : pt w ∈ inside c r ↔ ‖w - c‖ < r := by
  rw [inside, pt_injective.mem_set_image, Metric.mem_ball, dist_eq_norm]

theorem mem_outside {c w : ℂ} {r : ℝ} : pt w ∈ outside c r ↔ r < ‖w - c‖ := by
  rw [outside, mem_compl_iff, pt_injective.mem_set_image, Metric.mem_closedBall, dist_eq_norm,
    not_le]

theorem pole_mem_outside (c : ℂ) (r : ℝ) : pole ∈ outside c r := by
  rintro ⟨w, -, h⟩; exact OnePoint.coe_ne_infty w h

theorem disjoint_sides (c : ℂ) (r : ℝ) : Disjoint (inside c r) (outside c r) :=
  disjoint_compl_right_iff_subset.2 (image_mono Metric.ball_subset_closedBall)

theorem sides_or (c : ℂ) (r : ℝ) (y : ST2.Sphere) :
    (y ∈ inside c r ∨ y ∈ outside c r) ∨ ∃ w : ℂ, ‖w - c‖ = r ∧ y = pt w := by
  induction y using OnePoint.rec with
  | infty => exact Or.inl (Or.inr (pole_mem_outside c r))
  | coe w =>
    rcases lt_trichotomy ‖w - c‖ r with h | h | h
    · exact Or.inl (Or.inl (mem_inside.2 h))
    · exact Or.inr ⟨w, h, rfl⟩
    · exact Or.inl (Or.inr (mem_outside.2 h))

/-- A connected set with points on both sides meets the circle. -/
theorem meets_circle {A : Set ST2.Sphere} (hA : IsPreconnected A) {c : ℂ} {r : ℝ}
    {x y : ST2.Sphere} (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∈ inside c r) (hy' : y ∈ outside c r) :
    ∃ w : ℂ, ‖w - c‖ = r ∧ pt w ∈ A := by
  by_contra hne
  push Not at hne
  obtain ⟨z, -, h1, h2⟩ := hA _ _ (isOpen_inside c r) (isOpen_outside c r) (fun z hz => by
    rcases sides_or c r z with h | ⟨w, h, rfl⟩
    · exact h
    · exact absurd hz (hne w h)) ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
  exact disjoint_left.1 (disjoint_sides c r) h1 h2

theorem preconnected_disk (c : ℂ) (r : ℝ) :
    IsPreconnected (pt '' Metric.closedBall c r : Set ST2.Sphere) :=
  (convex_closedBall c r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

/-- The complement of a round open disc is connected on the sphere. -/
theorem preconnected_compl_inside (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (inside c r)ᶜ := by
  have h1 : IsPreconnected {z : ℂ | Real.log r ≤ z.re} :=
    (convex_halfSpace_re_ge (Real.log r)).isPreconnected
  have h2 : (fun z : ℂ => c + Complex.exp z) '' {z : ℂ | Real.log r ≤ z.re} =
      {w | r ≤ ‖w - c‖} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      change r ≤ ‖c + Complex.exp z - c‖
      rw [add_sub_cancel_left, Complex.norm_exp]
      exact (Real.log_le_iff_le_exp hr).1 hz
    · intro hw
      have h0 : 0 < ‖w - c‖ := hr.trans_le hw
      refine ⟨Complex.log (w - c), ?_, ?_⟩
      · change Real.log r ≤ (Complex.log (w - c)).re
        rw [Complex.log_re]; exact Real.log_le_log hr hw
      · change c + Complex.exp (Complex.log (w - c)) = w
        rw [Complex.exp_log (norm_pos_iff.1 h0)]; ring
  have h3 : IsPreconnected (pt '' {w | r ≤ ‖w - c‖} : Set ST2.Sphere) := by
    rw [← h2, ← image_comp]
    exact h1.image _ (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
  have h4 : (inside c r)ᶜ = insert pole (pt '' {w | r ≤ ‖w - c‖}) := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      refine iff_of_true (fun h => ?_) (mem_insert _ _)
      obtain ⟨w, -, e⟩ := h
      exact OnePoint.coe_ne_infty w e
    | coe w =>
      change ¬ (pt w ∈ inside c r) ↔ (pt w = pole ∨ pt w ∈ pt '' {w | r ≤ ‖w - c‖})
      rw [mem_inside, not_lt, pt_injective.mem_set_image]
      exact ⟨Or.inr, fun h => h.resolve_left (OnePoint.coe_ne_infty w)⟩
  rw [h4]
  refine h3.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  -- the pole is a limit of large points
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨t, ⟨-, ht⟩, hN'⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hN
  obtain ⟨M, hM⟩ := ht.isBounded.subset_closedBall c
  have hv : ‖c + ((max r (M + 1) : ℝ) : ℂ) - c‖ = max r (M + 1) := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr.trans_le (le_max_left _ _))]
  refine ⟨pt (c + ((max r (M + 1) : ℝ) : ℂ)), hN' (Or.inl ⟨_, fun h => ?_, rfl⟩), _, ?_, rfl⟩
  · have := hM h
    rw [Metric.mem_closedBall, dist_eq_norm, hv] at this
    linarith [le_max_right r (M + 1)]
  · change r ≤ ‖c + ((max r (M + 1) : ℝ) : ℂ) - c‖
    rw [hv]; exact le_max_left _ _

/-- **Small sets lie in small neighbourhoods with connected complement.** -/
theorem exists_small_nbhd {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ST2.Sphere, ∃ U : Set ST2.Sphere, Metric.ball x δ ⊆ U ∧
      (∀ y ∈ U, ∀ y' ∈ U, dist y y' < ε) ∧ IsPreconnected Uᶜ := by
  have key : ∀ x : ST2.Sphere, ∃ U : Set ST2.Sphere, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ∀ y' ∈ U, dist y y' < ε) ∧ IsPreconnected Uᶜ := by
    intro x
    have hd : ∀ y ∈ Metric.ball x (ε / 2), ∀ y' ∈ Metric.ball x (ε / 2), dist y y' < ε := by
      intro y hy y' hy'
      have := dist_triangle_right y y' x
      rw [Metric.mem_ball] at hy hy'
      linarith
    have hN : Metric.ball x (ε / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by positivity)
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨t, ⟨-, ht⟩, hN'⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hN
      obtain ⟨M, hM⟩ := ht.isBounded.subset_closedBall 0
      refine ⟨outside 0 M, isOpen_outside 0 M, pole_mem_outside 0 M, ?_, ?_⟩
      · have : outside 0 M ⊆ Metric.ball (OnePoint.infty : ST2.Sphere) (ε / 2) := by
          intro y hy
          refine hN' ?_
          induction y using OnePoint.rec with
          | infty => exact Or.inr rfl
          | coe w => exact Or.inl ⟨w, fun h => hy ⟨w, hM h, rfl⟩, rfl⟩
        exact fun y hy y' hy' => hd y (this hy) y' (this hy')
      · rw [outside, compl_compl]; exact preconnected_disk 0 M
    | coe z =>
      have h1 : pt ⁻¹' Metric.ball (pt z : ST2.Sphere) (ε / 2) ∈ 𝓝 z :=
        OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hN
      obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
      have : inside z r ⊆ Metric.ball (pt z : ST2.Sphere) (ε / 2) := by
        rintro _ ⟨w, hw, rfl⟩; exact h2 hw
      exact ⟨inside z r, isOpen_inside z r, mem_inside.2 (by simpa using hr),
        fun y hy y' hy' => hd y (this hy) y' (this hy'), preconnected_compl_inside z hr⟩
  choose U h1 h2 h3 h4 using key
  obtain ⟨δ, hδ, h5⟩ := lebesgue_number_lemma_of_metric isCompact_univ h1
    fun x _ => mem_iUnion.2 ⟨x, h2 x⟩
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨i, hi⟩ := h5 x (mem_univ x)
  exact ⟨U i, hi, h3 i, h4 i⟩

/-- **Circles which separate marks**: a whole family of concentric circles has `m` and exactly one of
`p`, `q` inside. -/
theorem exists_separating {m p q : ℂ} (hmp : m ≠ p) (hmq : m ≠ q) (hpq : p ≠ q) :
    ∃ (c : ℂ) (a b : ℝ), a < b ∧ ∀ s ∈ Ioo a b, ‖m - c‖ < Real.exp s ∧
      ((‖p - c‖ < Real.exp s ∧ Real.exp s < ‖q - c‖) ∨
        (‖q - c‖ < Real.exp s ∧ Real.exp s < ‖p - c‖)) := by
  obtain ⟨c, h1, h2, h3⟩ : ∃ c : ℂ, ‖m - c‖ < ‖p - c‖ ∧ ‖m - c‖ < ‖q - c‖ ∧
      ‖p - c‖ ≠ ‖q - c‖ := by
    by_cases h : ‖p - m‖ = ‖q - m‖
    · have hd : 0 < ‖p - m‖ := norm_pos_iff.2 (sub_ne_zero.2 hmp.symm)
      have hl : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
      set t : ℝ := ‖p - m‖ / (4 * ‖p - q‖) with ht
      have ht0 : 0 < t := by positivity
      have h4 : ‖(t : ℂ) * (p - q)‖ = ‖p - m‖ / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, ht]; field_simp
      have hm : ‖m - (m + t * (p - q))‖ = ‖p - m‖ / 4 := by
        rw [← h4, ← norm_neg]; congr 1; ring
      have low : ∀ x : ℂ, ‖x - m‖ - ‖p - m‖ / 4 ≤ ‖x - (m + t * (p - q))‖ := fun x => by
        rw [← h4]
        have := norm_sub_norm_le (x - m) ((t : ℂ) * (p - q))
        rwa [show x - m - (t : ℂ) * (p - q) = x - (m + t * (p - q)) by ring] at this
      refine ⟨m + t * (p - q), ?_, ?_, fun e => ?_⟩
      · rw [hm]; linarith [low p]
      · rw [hm]; linarith [low q]
      · have e2 : Complex.normSq (p - (m + t * (p - q))) =
            Complex.normSq (q - (m + t * (p - q))) := by
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, e]
        have e3 : Complex.normSq (p - m) = Complex.normSq (q - m) := by
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]
        have e4 : 0 < Complex.normSq (p - q) := by
          rw [Complex.normSq_eq_norm_sq]; positivity
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero] at e2 e3 e4
        nlinarith [mul_pos ht0 e4]
    · refine ⟨m, ?_, ?_, h⟩
      · rw [sub_self, norm_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 hmp.symm)
      · rw [sub_self, norm_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 hmq.symm)
  have hp : 0 < ‖p - c‖ := (norm_nonneg _).trans_lt h1
  have hq : 0 < ‖q - c‖ := (norm_nonneg _).trans_lt h2
  rcases lt_or_gt_of_ne h3 with h | h
  · refine ⟨c, Real.log ‖p - c‖, Real.log ‖q - c‖, Real.log_lt_log hp h, fun s hs => ?_⟩
    have h4 := (Real.log_lt_iff_lt_exp hp).1 hs.1
    exact ⟨h1.trans h4, Or.inl ⟨h4, (Real.lt_log_iff_exp_lt hq).1 hs.2⟩⟩
  · refine ⟨c, Real.log ‖q - c‖, Real.log ‖p - c‖, Real.log_lt_log hq h, fun s hs => ?_⟩
    have h4 := (Real.log_lt_iff_lt_exp hq).1 hs.1
    exact ⟨h2.trans h4, Or.inr ⟨h4, (Real.lt_log_iff_exp_lt hp).1 hs.2⟩⟩

end CriticalFK.P350
