import MoT.S03J1B
import CriticalFK.S41Defs

/-! P472, part 18: test functions on the half-plane with mean zero on every semicircle about the origin, and enough of them to see every box in the
coordinates `|z|²`, `x / y`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Real ContDiff
namespace CriticalFK.P472

/-- Mean zero on the semicircles. -/
def Flat (f : HTest) : Prop := ∀ r > 0, ∫ θ in (0 : ℝ)..π, f (circleMap 0 r θ) = 0

theorem Flat.add {f g : HTest} (hf : Flat f) (hg : Flat g) : Flat (f + g) := fun r hr => by
  have h : ∀ F : HTest, IntervalIntegrable (fun θ => F (circleMap 0 r θ)) volume 0 π := fun F =>
    (F.continuous.comp (continuous_circleMap 0 r)).intervalIntegrable _ _
  show ∫ θ in (0 : ℝ)..π, (f (circleMap 0 r θ) + g (circleMap 0 r θ)) = 0
  rw [intervalIntegral.integral_add (h f) (h g), hf r hr, hg r hr, add_zero]

/-- The function `a(|z|²) b(x/y)`. -/
def pol (a b : ℝ → ℝ) (z : ℂ) : ℝ := if 0 < z.im then a (Complex.normSq z) * b (z.re / z.im) else 0

/-- The coordinates. -/
def box (p q u v : ℝ) : Set ℂ := {z | 0 < z.im ∧ Complex.normSq z ∈ Ioo p q ∧ z.re / z.im ∈ Ioo u v}

theorem low_im {p v : ℝ} (hp : 0 < p) : ∃ m > 0, ∀ z : ℂ, 0 < z.im → p ≤ Complex.normSq z → |z.re / z.im| ≤ v → m ≤ z.im := by
  refine ⟨Real.sqrt (p / (1 + v ^ 2)), Real.sqrt_pos.2 (by positivity), fun z hz h1 h2 => ?_⟩
  refine Real.sqrt_le_iff.2 ⟨hz.le, (div_le_iff₀ (by positivity)).2 ?_⟩
  have h3 : |z.re| ≤ v * z.im := by rwa [abs_div, abs_of_pos hz, div_le_iff₀ hz] at h2
  have h4 : z.re ^ 2 ≤ (v * z.im) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [Complex.normSq_apply] at h1
  nlinarith

theorem pol_smooth {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {p q w : ℝ} (hp : 0 < p) (sa : ∀ x, a x ≠ 0 → x ∈ Icc p q)
    (sb : ∀ x, b x ≠ 0 → |x| ≤ w) :
    ∃ f : HTest, ∀ z, f z = pol a b z := by
  obtain ⟨m, hm, h1⟩ := low_im (v := w) hp
  have h0 : ∀ z, pol a b z ≠ 0 → m ≤ z.im ∧ Complex.normSq z ≤ q := fun z hz => by
    unfold pol at hz
    split_ifs at hz with hi
    · exact ⟨h1 z hi (sa _ (left_ne_zero_of_mul hz)).1 (sb _ (right_ne_zero_of_mul hz)), (sa _ (left_ne_zero_of_mul hz)).2⟩
    · exact absurd rfl hz
  let S : Set ℂ := {z | m ≤ z.im ∧ Complex.normSq z ≤ q}
  have hS : IsClosed S := (isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_normSq continuous_const)
  have hC : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded hS ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.sqrt q)).subset fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Complex.normSq_eq_norm_sq]; exact hz.2
  have hs : Function.support (pol a b) ⊆ S := fun z hz => h0 z hz
  have ht : tsupport (pol a b) ⊆ S := closure_minimal hs hS
  refine ⟨⟨pol a b, ?_, HasCompactSupport.of_support_subset_isCompact hC hs, fun z hz => hm.trans_le (ht hz).1⟩, fun z => rfl⟩
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : 0 < z.im
  · have e : pol a b =ᶠ[𝓝 z] fun z => a (Complex.normSq z) * b (z.re / z.im) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with y hy
      exact ite_eq_left hy
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    have c1 : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have c2 : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    have c3 : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
      have : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := funext Complex.normSq_apply
      rw [this]; exact (c1.mul c1).add (c2.mul c2)
    exact (ha.comp c3).contDiffAt.mul (hb.contDiffAt.comp z (c1.contDiffAt.div c2.contDiffAt hz.ne'))
  · have e : pol a b =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show z.im < m by linarith [not_lt.1 hz])] with y hy
      by_contra k; exact absurd (h0 y k).1 (not_le.2 hy)
    exact contDiffAt_const.congr_of_eventuallyEq e

/-- The mean over the angles. -/
def ang (b : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, if 0 < Real.sin θ then b (Real.cos θ / Real.sin θ) else 0

theorem pol_circle (a b : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : ∫ θ in (0 : ℝ)..π, pol a b (circleMap 0 r θ) = a (r ^ 2) * ang b := by
  unfold ang
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e1 : (circleMap 0 r θ).re = r * Real.cos θ := by simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have e2 : (circleMap 0 r θ).im = r * Real.sin θ := by simp [circleMap, Complex.exp_ofReal_mul_I_im]
  have e3 : Complex.normSq (circleMap 0 r θ) = r ^ 2 := by
    rw [Complex.normSq_apply, e1, e2]; nlinarith [Real.sin_sq_add_cos_sq θ]
  show pol a b _ = _
  unfold pol
  rw [e3, e1, e2]
  by_cases h : 0 < Real.sin θ
  · rw [ite_eq_left (mul_pos hr h), ite_eq_left h, mul_div_mul_left _ _ hr.ne']
  · rw [ite_eq_right h, ite_eq_right fun k => h (pos_of_mul_pos_right k hr.le), mul_zero]

/-- A bump on an interval. -/
theorem bump {u v : ℝ} : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, 0 ≤ b x) ∧ ∀ x, b x ≠ 0 ↔ x ∈ Ioo u v := by
  obtain ⟨b, h1, h2, h3⟩ := (isOpen_Ioo (a := u) (b := v)).exists_contDiff_support_eq (n := ⊤)
  exact ⟨b, h2, fun x => (h3 (mem_range_self x)).1, fun x => by rw [← h1]; rfl⟩

theorem ang_pos {b : ℝ → ℝ} (hb : Continuous b) (h0 : ∀ x, 0 ≤ b x) {u v : ℝ} (huv : u < v) (h : ∀ x, b x ≠ 0 ↔ x ∈ Ioo u v) : 0 < ang b := by
  set w := (u + v) / 2 with hw
  set F : ℝ → ℝ := fun θ => if 0 < Real.sin θ then b (Real.cos θ / Real.sin θ) else 0 with hF
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ => by rw [hF]; dsimp only; split_ifs; exacts [h0 _, le_rfl]
  -- the angle with cotangent `w`
  let θ₀ : ℝ := Real.arccos (w / Real.sqrt (1 + w ^ 2))
  have hs : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : Real.sqrt (1 + w ^ 2) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : |w / Real.sqrt (1 + w ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hs, div_lt_one hs]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [sq_abs]; linarith
  have hc : Real.cos θ₀ = w / Real.sqrt (1 + w ^ 2) := Real.cos_arccos (abs_lt.1 hlt).1.le (abs_lt.1 hlt).2.le
  have hθ : θ₀ ∈ Ioo 0 π := by
    refine ⟨Real.arccos_pos.2 (abs_lt.1 hlt).2, lt_of_le_of_ne (Real.arccos_le_pi _) fun k => ?_⟩
    have := Real.arccos_eq_pi.1 k
    linarith [(abs_lt.1 hlt).1]
  have hsin : 0 < Real.sin θ₀ := Real.sin_pos_of_mem_Ioo hθ
  have hsv : Real.sin θ₀ = 1 / Real.sqrt (1 + w ^ 2) := by
    have h1 := Real.sin_sq_add_cos_sq θ₀
    rw [hc, div_pow, hs2] at h1
    have h2 : Real.sin θ₀ ^ 2 = (1 / Real.sqrt (1 + w ^ 2)) ^ 2 := by
      rw [div_pow, hs2, one_pow]
      field_simp at h1 ⊢; linarith
    exact (pow_left_inj₀ hsin.le (by positivity) two_ne_zero).1 h2
  have hcot : Real.cos θ₀ / Real.sin θ₀ = w := by rw [hc, hsv]; field_simp
  have hcont : ContinuousOn F (Ioo 0 π) := by
    have : ContinuousOn (fun θ => b (Real.cos θ / Real.sin θ)) (Ioo 0 π) :=
      hb.comp_continuousOn (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun θ hθ => (Real.sin_pos_of_mem_Ioo hθ).ne')
    refine this.congr fun θ hθ => ?_
    exact ite_eq_left (Real.sin_pos_of_mem_Ioo hθ)
  have hFp : 0 < F θ₀ := by
    rw [hF]; dsimp only
    rw [ite_eq_left hsin, hcot]
    exact lt_of_le_of_ne (h0 _) (Ne.symm ((h w).2 ⟨by linarith, by linarith⟩))
  have hB : ∃ C, ∀ θ, ‖F θ‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn hb.continuousOn
    refine ⟨max C 0, fun θ => ?_⟩
    rw [hF]; dsimp only
    split_ifs with k
    · by_cases k2 : b (Real.cos θ / Real.sin θ) = 0
      · rw [k2, norm_zero]; exact le_max_right _ _
      · exact (hC _ (Ioo_subset_Icc_self ((h _).1 k2))).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  have hint : IntegrableOn F (Ioc 0 π) := by
    obtain ⟨C, hC⟩ := hB
    have hm : AEStronglyMeasurable F (volume.restrict (Ioo 0 π)) := hcont.aestronglyMeasurable measurableSet_Ioo
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) π)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    exact Integrable.of_bound hm C (ae_of_all _ hC)
  show 0 < ∫ θ in (0 : ℝ)..π, F θ
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hF0) hint).2 ?_
  have hO : IsOpen (Ioo 0 π ∩ F ⁻¹' Ioi 0) := hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  exact (hO.measure_pos volume ⟨θ₀, hθ, hFp⟩).trans_le
    (measure_mono fun θ hθ => ⟨(show 0 < F θ from hθ.2).ne', Ioo_subset_Ioc_self hθ.1⟩)

/-- **Every box is seen**: products of two such exponentials increase to the indicator of the box. -/
theorem exists_pair {p q u v : ℝ} (hp : 0 < p) (huv : u < v) : ∃ F G : ℕ → HTest, (∀ n, Flat (F n) ∧ Flat (G n)) ∧
    (∀ n (z : ℂ), 0 ≤ (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) ∧ (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) ≤ 1) ∧
    (∀ n (z : ℂ), z ∉ box p q u v → (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) = 0) ∧
    ∀ z ∈ box p q u v, Tendsto (fun n => (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1)) atTop (𝓝 1) := by
  obtain ⟨a, a1, a2, a3⟩ := bump (u := p) (v := q)
  obtain ⟨b, b1, b2, b3⟩ := bump (u := u) (v := v)
  obtain ⟨c, c1, c2, c3⟩ := bump (u := v + 1) (v := v + 2)
  obtain ⟨e, e1, e2, e3⟩ := bump (u := v + 3) (v := v + 4)
  have key : ∀ (k : ℝ → ℝ), ContDiff ℝ ∞ k → (∀ x, 0 ≤ k x) → ∀ s t : ℝ, s < t → (∀ x, k x ≠ 0 ↔ x ∈ Ioo s t) → ∀ n : ℕ, ∃ f : HTest, Flat f ∧
      ∀ z, f z = pol (fun x => -(n * a x)) (fun x => b x - ang b / ang k * k x) z := by
    intro k k1 k2 s t hst k3 n
    obtain ⟨f, hf⟩ := pol_smooth (a := fun x => -(n * a x)) (b := fun x => b x - ang b / ang k * k x) (p := p) (q := q)
      (w := max (max |u| |v|) (max |s| |t|)) (contDiff_const.mul a1).neg (b1.sub (contDiff_const.mul k1)) hp
      (fun x hx => Ioo_subset_Icc_self ((a3 x).1 fun h => hx (by simp [h]))) (fun x hx => by
        by_cases h : b x = 0
        · have h2 := (k3 x).1 fun h' => hx (by simp [h, h'])
          exact (abs_le_max_abs_abs h2.1.le h2.2.le).trans (le_max_right _ _)
        · have h2 := (b3 x).1 h
          exact (abs_le_max_abs_abs h2.1.le h2.2.le).trans (le_max_left _ _))
    refine ⟨f, fun r hr => ?_, hf⟩
    simp only [hf]
    rw [pol_circle _ _ hr]
    have hk := ang_pos k1.continuous k2 hst k3
    have hi : ∀ m : ℝ → ℝ, Continuous m → ∀ s t : ℝ, (∀ x, m x ≠ 0 → x ∈ Ioo s t) →
        IntervalIntegrable (fun θ => if 0 < Real.sin θ then m (Real.cos θ / Real.sin θ) else 0) volume 0 π := fun m hm s t hms => by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn hm.continuousOn
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) π)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
      refine Integrable.of_bound (C := max C 0) ?_ (ae_of_all _ fun θ => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        exact Measurable.ite (measurableSet_lt measurable_const Real.measurable_sin)
          (hm.measurable.comp (Real.measurable_cos.div Real.measurable_sin)) measurable_const
      · split_ifs
        · by_cases k2 : m (Real.cos θ / Real.sin θ) = 0
          · rw [k2, norm_zero]; exact le_max_right _ _
          · exact (hC _ (Ioo_subset_Icc_self (hms _ k2))).trans (le_max_left _ _)
        · rw [norm_zero]; exact le_max_right _ _
    have e0 : ang (fun x => b x - ang b / ang k * k x) = ang b - ang b / ang k * ang k := by
      have h1 := hi b b1.continuous u v fun x => (b3 x).1
      have h2 := hi k k1.continuous s t fun x => (k3 x).1
      unfold ang at h1 h2 ⊢
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h2.const_mul _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only
      split_ifs <;> simp
    rw [e0, div_mul_cancel₀ _ hk.ne', sub_self, mul_zero]
  choose F hF hF' using key c c1 c2 _ _ (by linarith) c3
  choose G hG hG' using key e e1 e2 _ _ (by linarith) e3
  -- on the box both are `-n a b`
  have on : ∀ n (z : ℂ), 0 < z.im → b (z.re / z.im) ≠ 0 → F n z = -(n * a (Complex.normSq z)) * b (z.re / z.im) ∧
      G n z = -(n * a (Complex.normSq z)) * b (z.re / z.im) := fun n z hz hb => by
    have h1 := (b3 _).1 hb
    have h2 : c (z.re / z.im) = 0 := by by_contra k; have := (c3 _).1 k; linarith [h1.2, this.1]
    have h3 : e (z.re / z.im) = 0 := by by_contra k; have := (e3 _).1 k; linarith [h1.2, this.1]
    rw [hF', hG']; unfold pol; rw [ite_eq_left hz, ite_eq_left hz]; simp [h2, h3]
  have off : ∀ n (z : ℂ), z ∉ box p q u v → (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) = 0 := fun n z hz => by
    by_cases h0 : 0 < z.im
    · by_cases hb : b (z.re / z.im) = 0
      · by_cases hc : c (z.re / z.im) = 0
        · have : F n z = 0 := by rw [hF']; unfold pol; rw [ite_eq_left h0]; simp [hb, hc]
          simp [this]
        · have h2 := (c3 _).1 hc
          have h3 : e (z.re / z.im) = 0 := by by_contra k; have := (e3 _).1 k; linarith [h2.2, this.1]
          have : G n z = 0 := by rw [hG']; unfold pol; rw [ite_eq_left h0]; simp [hb, h3]
          simp [this]
      · have ha : a (Complex.normSq z) = 0 := by by_contra k; exact hz ⟨h0, (a3 _).1 k, (b3 _).1 hb⟩
        rw [(on n z h0 hb).1, ha]; simp
    · have : F n z = 0 := by rw [hF']; unfold pol; exact ite_eq_right h0
      simp [this]
  refine ⟨F, G, fun n => ⟨hF n, hG n⟩, fun n z => ?_, off, fun z hz => ?_⟩
  · by_cases hz : z ∈ box p q u v
    · obtain ⟨h1, h2⟩ := on n z hz.1 ((b3 _).2 hz.2.2)
      rw [h1, h2]
      have h3 : -(n * a (Complex.normSq z)) * b (z.re / z.im) ≤ 0 := by
        have := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (a2 (Complex.normSq z))) (b2 (z.re / z.im)); linarith
      have h4 := Real.exp_le_one_iff.2 h3
      have h5 := Real.exp_pos (-(n * a (Complex.normSq z)) * b (z.re / z.im))
      constructor <;> nlinarith
    · rw [off n z hz]; exact ⟨le_rfl, zero_le_one⟩
  · have hc : 0 < a (Complex.normSq z) * b (z.re / z.im) :=
      mul_pos (lt_of_le_of_ne (a2 _) (Ne.symm ((a3 _).2 hz.2.1))) (lt_of_le_of_ne (b2 _) (Ne.symm ((b3 _).2 hz.2.2)))
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(n * a (Complex.normSq z)) * b (z.re / z.im))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have : (fun n : ℕ => -(n * a (Complex.normSq z)) * b (z.re / z.im)) = fun n : ℕ => -((n : ℝ) * (a (Complex.normSq z) * b (z.re / z.im))) := by
        funext n; ring
      rw [this]
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
    have h2 := (h1.sub_const 1).mul (h1.sub_const 1)
    refine (h2.congr fun n => ?_).trans (by norm_num)
    obtain ⟨h3, h4⟩ := on n z hz.1 ((b3 _).2 hz.2.2)
    rw [h3, h4]

end CriticalFK.P472
