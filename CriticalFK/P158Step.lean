import CriticalFK.P158Kernel

/-! One step of the pair, weighted by the kernels: the exact inequality behind
`E ∏ phi (Δ^2) ≤ phi (S^2)`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P158

/-- The test function, bounded by `1 / t^2`. -/
def Gt (t s : ℝ) : ℝ := gk 1 (s ^ 2 + t ^ 2)

lemma Gt_eq {t : ℝ} (ht : 0 < t) (s : ℝ) : Gt t s = Real.pi / t * q t s := by
  unfold Gt q qb; field_simp

lemma Gt_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < Gt t s := gk_pos (sq_pos ht s)

lemma Gt_le {t : ℝ} (ht : 0 < t) (s : ℝ) : Gt t s ≤ 1 / t ^ 2 := by
  refine (gk_le (sq_pos ht s)).trans ?_
  gcongr; nlinarith [sq_nonneg s]

lemma Gt_cont {t : ℝ} (ht : 0 < t) : Continuous (Gt t) :=
  gk_cont.comp_continuous (by fun_prop) fun h => sq_pos ht h

lemma q_semi' {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : ℝ) :
    Integrable (fun h => q s h * q t (a + h)) ∧ ∫ h, q s h * q t (a + h) = q (s + t) a := by
  have e : (fun h => q s h * q t (a + h)) = fun h => (fun h => q s h * q t (a - h)) (-h) := by
    funext h; simp only [q_neg, sub_neg_eq_add]
  constructor
  · rw [e]; exact (q_prod_int hs ht a).comp_neg
  · rw [e, integral_neg_eq_self (fun h => q s h * q t (a - h)) volume, q_semi hs ht]

lemma q_tail {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    ∫ h in Iic (-x), q θ h ≤ θ / (Real.pi * x) := by
  have h1 : IntegrableOn (fun h : ℝ => h ^ (-2 : ℝ)) (Ioi x) := integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have h2 : ∫ h in Ioi x, h ^ (-2 : ℝ) = 1 / x := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hx, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have e : ∫ h in Iic (-x), q θ h = ∫ h in Ioi x, q θ h := by
    rw [← integral_comp_neg_Ioi (f := q θ)]; simp only [q_neg]
  rw [e, show θ / (Real.pi * x) = ∫ h in Ioi x, θ / Real.pi * h ^ (-2 : ℝ) by
    rw [integral_const_mul, h2]; field_simp]
  refine setIntegral_mono_on (q_int hθ).integrableOn (h1.const_mul _) measurableSet_Ioi fun h hh => ?_
  have h0 : 0 < h := hx.trans hh
  unfold q qb
  have h3 := gk_le (sq_pos hθ h)
  have h4 : 1 / (h ^ 2 + θ ^ 2) ≤ h ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h0.le, Real.rpow_natCast, one_div]
    gcongr; nlinarith [sq_nonneg θ]
  gcongr; exact h3.trans h4

variable {θ t x y : ℝ}

/-- The weighted integrand. -/
def Q2 (θ t S : ℝ) (h : ℝ × ℝ) : ℝ := q θ h.1 * q θ h.2 * Gt t (S + h.1 + h.2)

lemma Q2_nonneg (hθ : 0 < θ) (ht : 0 < t) (S : ℝ) (h : ℝ × ℝ) : 0 ≤ Q2 θ t S h :=
  mul_nonneg (mul_nonneg (q_pos hθ _).le (q_pos hθ _).le) (Gt_pos ht _).le

lemma Q2_cont (hθ : 0 < θ) (ht : 0 < t) (S : ℝ) : Continuous (Q2 θ t S) := by
  have := q_cont hθ; have := Gt_cont ht
  exact ((((q_cont hθ).comp continuous_fst)).mul ((q_cont hθ).comp continuous_snd)).mul
    ((Gt_cont ht).comp (by fun_prop))

lemma qq_int (hθ : 0 < θ) : Integrable (fun h : ℝ × ℝ => q θ h.1 * q θ h.2) (volume.prod volume) :=
  (q_int hθ).mul_prod (q_int hθ)

lemma Q2_le (hθ : 0 < θ) (ht : 0 < t) (S : ℝ) (h : ℝ × ℝ) :
    Q2 θ t S h ≤ q θ h.1 * q θ h.2 * (1 / t ^ 2) :=
  mul_le_mul_of_nonneg_left (Gt_le ht _) (mul_nonneg (q_pos hθ _).le (q_pos hθ _).le)

lemma Q2_int (hθ : 0 < θ) (ht : 0 < t) (S : ℝ) : Integrable (Q2 θ t S) (volume.prod volume) := by
  refine ((qq_int hθ).mul_const (1 / t ^ 2)).mono' (Q2_cont hθ ht S).aestronglyMeasurable
    (.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (Q2_nonneg hθ ht S h)]; exact Q2_le hθ ht S h

/-- Integration of one coordinate. -/
lemma inner_int (hθ : 0 < θ) (ht : 0 < t) (S h1 : ℝ) :
    ∫ h2, Q2 θ t S (h1, h2) = Real.pi / t * (q θ h1 * q (θ + t) (S + h1)) := by
  have e : ∀ h2, Q2 θ t S (h1, h2) = Real.pi / t * q θ h1 * (q θ h2 * q t (S + h1 + h2)) := by
    intro h2; simp only [Q2, Gt_eq ht]; ring
  simp only [e]
  rw [integral_const_mul, (q_semi' hθ ht _).2]; ring

lemma Q2_swap (θ t S : ℝ) (h : ℝ × ℝ) : Q2 θ t S h.swap = Q2 θ t S h := by
  simp only [Q2, Prod.fst_swap, Prod.snd_swap]
  rw [show S + h.2 + h.1 = S + h.1 + h.2 by ring]; ring

lemma part_one (hθ : 0 < θ) (ht : 0 < t) (S a : ℝ) :
    ∫ h, (Prod.fst ⁻¹' Iic a).indicator (Q2 θ t S) h ∂(volume.prod volume) =
      Real.pi / t * ∫ h1 in Iic a, q θ h1 * q (θ + t) (S + h1) := by
  have hm : MeasurableSet (Prod.fst ⁻¹' Iic a : Set (ℝ × ℝ)) := measurable_fst measurableSet_Iic
  rw [integral_prod _ ((Q2_int hθ ht S).indicator hm), ← integral_const_mul,
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (.of_forall fun h1 => ?_)
  by_cases h : h1 ∈ Iic a
  · simp only [indicator_of_mem h]
    rw [← inner_int hθ ht]
    exact integral_congr_ae (.of_forall fun h2 => indicator_of_mem (show (h1, h2) ∈ Prod.fst ⁻¹' Iic a from h) _)
  · simp only [indicator_of_notMem h]
    rw [← integral_zero ℝ ℝ]
    exact integral_congr_ae (.of_forall fun h2 =>
      indicator_of_notMem (show (h1, h2) ∉ Prod.fst ⁻¹' Iic a from h) _)

lemma part_two (hθ : 0 < θ) (ht : 0 < t) (S a : ℝ) :
    ∫ h, (Prod.snd ⁻¹' Iic a).indicator (Q2 θ t S) h ∂(volume.prod volume) =
      Real.pi / t * ∫ h1 in Iic a, q θ h1 * q (θ + t) (S + h1) := by
  rw [← part_one hθ ht, ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun h => ?_)
  change (Prod.snd ⁻¹' Iic a).indicator (Q2 θ t S) h.swap = _
  by_cases hh : h.1 ∈ Iic a
  · rw [indicator_of_mem (show h.swap ∈ Prod.snd ⁻¹' Iic a from hh), Q2_swap,
      indicator_of_mem (show h ∈ Prod.fst ⁻¹' Iic a from hh)]
  · rw [indicator_of_notMem (show h.swap ∉ Prod.snd ⁻¹' Iic a from hh),
      indicator_of_notMem (show h ∉ Prod.fst ⁻¹' Iic a from hh)]

lemma part_all (hθ : 0 < θ) (ht : 0 < t) (S : ℝ) :
    ∫ h, Q2 θ t S h ∂(volume.prod volume) = Real.pi / t * q (θ + (θ + t)) S := by
  rw [integral_prod _ (Q2_int hθ ht S)]
  simp only [inner_int hθ ht]
  rw [integral_const_mul, (q_semi' hθ (add_pos hθ ht) S).2]

/-- The two removed half planes together. -/
lemma parts_ge (hθ : 0 < θ) (ht : 0 < t) :
    θ / (θ + t) * q ((θ + t) + (θ + t)) (x + y) ≤
      (∫ h in Iic (-x), q θ h * q (θ + t) (x + y + h)) +
        ∫ h in Iic (-y), q θ h * q (θ + t) (x + y + h) := by
  set τ := θ + t with hτ
  have hτ0 : 0 < τ := add_pos hθ ht
  have hle : θ ≤ τ := by linarith
  set F : ℝ → ℝ := fun h => q τ h * q τ (x + y + h) with hF
  have iF : Integrable F := (q_semi' hτ0 hτ0 (x + y)).1
  have b : ∀ a, θ / τ * ∫ h in Iic a, F h ≤ ∫ h in Iic a, q θ h * q τ (x + y + h) := by
    intro a
    rw [← integral_const_mul]
    refine setIntegral_mono_on (iF.integrableOn.const_mul _) (q_semi' hθ hτ0 _).1.integrableOn
      measurableSet_Iic fun h _ => ?_
    simp only [hF]
    calc θ / τ * (q τ h * q τ (x + y + h)) = θ / τ * q τ h * q τ (x + y + h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (q_mono hθ hle h) (q_pos hτ0 _).le
  have e2 : ∫ h in Iic (-y), F h = ∫ h in Ioi (-x), F h := by
    have h1 := integral_sub_left_eq_self (fun h => (Iic (-y)).indicator F h) volume (-(x + y))
    rw [integral_indicator measurableSet_Iic] at h1
    rw [← h1, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun h => ?_)
    have hv : F (-(x + y) - h) = F h := by
      simp only [hF]
      rw [show x + y + (-(x + y) - h) = -h by ring, show -(x + y) - h = -(x + y + h) by ring, q_neg, q_neg]
      ring
    by_cases hh : h ∈ Ici (-x)
    · have : -(x + y) - h ∈ Iic (-y) := by simp only [mem_Ici, mem_Iic] at hh ⊢; linarith
      simp only [indicator_of_mem hh, indicator_of_mem this, hv]
    · have : -(x + y) - h ∉ Iic (-y) := by simp only [mem_Ici, mem_Iic] at hh ⊢; linarith
      simp only [indicator_of_notMem hh, indicator_of_notMem this]
  have e3 : (∫ h in Iic (-x), F h) + ∫ h in Ioi (-x), F h = q (τ + τ) (x + y) := by
    rw [intervalIntegral.integral_Iic_add_Ioi iF.integrableOn iF.integrableOn, (q_semi' hτ0 hτ0 _).2]
  have := b (-x); have := b (-y)
  rw [← e3, mul_add]
  rw [e2] at this
  linarith

/-- The value after removing both half planes, in closed form. -/
theorem quad_le (hθ : 0 < θ) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    ∫ h in (Prod.fst ⁻¹' Ioi (-x) ∩ Prod.snd ⁻¹' Ioi (-y) : Set (ℝ × ℝ)), Q2 θ t (x + y) h
        ∂(volume.prod volume) ≤
      Gt t (x + y) + 2 * θ / t * (4 * (θ + t) ^ 2 / (x + y) ^ 4) +
        1 / t ^ 2 * (θ / (Real.pi * x) * (θ / (Real.pi * y))) := by
  set S := x + y with hS
  have hS0 : 0 < S := add_pos hx hy
  have mA : MeasurableSet (Prod.fst ⁻¹' Iic (-x) : Set (ℝ × ℝ)) := measurable_fst measurableSet_Iic
  have mB : MeasurableSet (Prod.snd ⁻¹' Iic (-y) : Set (ℝ × ℝ)) := measurable_snd measurableSet_Iic
  have mQ : MeasurableSet (Prod.fst ⁻¹' Ioi (-x) ∩ Prod.snd ⁻¹' Ioi (-y) : Set (ℝ × ℝ)) :=
    (measurable_fst measurableSet_Ioi).inter (measurable_snd measurableSet_Ioi)
  have i0 := Q2_int hθ ht S
  have iA := i0.indicator mA; have iB := i0.indicator mB; have iAB := i0.indicator (mA.inter mB)
  have hid : ∀ h, (Prod.fst ⁻¹' Ioi (-x) ∩ Prod.snd ⁻¹' Ioi (-y) : Set (ℝ × ℝ)).indicator (Q2 θ t S) h =
      Q2 θ t S h - (Prod.fst ⁻¹' Iic (-x)).indicator (Q2 θ t S) h -
        (Prod.snd ⁻¹' Iic (-y)).indicator (Q2 θ t S) h +
        (Prod.fst ⁻¹' Iic (-x) ∩ Prod.snd ⁻¹' Iic (-y) : Set (ℝ × ℝ)).indicator (Q2 θ t S) h := by
    rintro ⟨a, b⟩
    simp only [indicator, mem_inter_iff, mem_preimage, mem_Ioi, mem_Iic]
    rcases lt_or_ge (-x) a with h1 | h1 <;> rcases lt_or_ge (-y) b with h2 | h2 <;>
      simp [h1, h2, not_le.2, not_lt.2]
  have hsum := integral_add ((i0.sub iA).sub iB) iAB
  have hsub := integral_sub (i0.sub iA) iB
  simp only [Pi.sub_apply] at hsum hsub
  rw [← integral_indicator mQ, integral_congr_ae (.of_forall hid),
    hsum, hsub, integral_sub i0 iA,
    part_all hθ ht, part_one hθ ht, part_two hθ ht]
  -- both
  have hboth : ∫ h, (Prod.fst ⁻¹' Iic (-x) ∩ Prod.snd ⁻¹' Iic (-y) : Set (ℝ × ℝ)).indicator (Q2 θ t S) h
      ∂(volume.prod volume) ≤ 1 / t ^ 2 * (θ / (Real.pi * x) * (θ / (Real.pi * y))) := by
    rw [integral_indicator (mA.inter mB)]
    calc _ ≤ ∫ h in (Iic (-x) ×ˢ Iic (-y) : Set (ℝ × ℝ)), q θ h.1 * q θ h.2 * (1 / t ^ 2)
          ∂(volume.prod volume) :=
          setIntegral_mono i0.integrableOn ((qq_int hθ).mul_const _).integrableOn (Q2_le hθ ht S)
      _ = (∫ h in Iic (-x), q θ h) * (∫ h in Iic (-y), q θ h) * (1 / t ^ 2) := by
          rw [integral_mul_const, setIntegral_prod_mul]
      _ ≤ θ / (Real.pi * x) * (θ / (Real.pi * y)) * (1 / t ^ 2) := by
          have h1 := q_tail hθ hx; have h2 := q_tail hθ hy
          have h3 : 0 ≤ ∫ h in Iic (-y), q θ h := integral_nonneg fun h => (q_pos hθ h).le
          gcongr
      _ = _ := by ring
  have hp := parts_ge (x := x) (y := y) hθ ht
  rw [← hS] at hp
  have hpi : 0 < Real.pi / t := div_pos Real.pi_pos ht
  have hp' := mul_le_mul_of_nonneg_left hp hpi.le
  -- the closed forms
  have g1 : gk 1 (S ^ 2 + (θ + (θ + t)) ^ 2) ≤ Gt t S :=
    gk_anti (sq_pos ht S) (by nlinarith [mul_pos hθ ht])
  have g2 : gk 1 (S ^ 2 + (θ + (θ + t)) ^ 2) ≤ gk 1 (S ^ 2) := gk_anti (by positivity) (by nlinarith [sq_nonneg (θ + (θ + t))])
  have g3 := gk_diff (s := S ^ 2) (r := ((θ + t) + (θ + t)) ^ 2) (by positivity) (by positivity)
  have e1 : Real.pi / t * q (θ + (θ + t)) S = gk 1 (S ^ 2 + (θ + (θ + t)) ^ 2) +
      2 * θ / t * gk 1 (S ^ 2 + (θ + (θ + t)) ^ 2) := by unfold q qb; field_simp; ring
  have e2 : Real.pi / t * (θ / (θ + t) * q ((θ + t) + (θ + t)) S) =
      2 * θ / t * gk 1 (S ^ 2 + ((θ + t) + (θ + t)) ^ 2) := by
    have : θ + t ≠ 0 := (add_pos hθ ht).ne'
    unfold q qb; field_simp; ring
  have e3 : ((θ + t) + (θ + t)) ^ 2 / (S ^ 2) ^ 2 = 4 * (θ + t) ^ 2 / S ^ 4 := by ring
  rw [e2] at hp'
  rw [e3] at g3
  have h2t : 0 ≤ 2 * θ / t := by positivity
  have g4 := mul_le_mul_of_nonneg_left (show gk 1 (S ^ 2 + (θ + (θ + t)) ^ 2) -
    gk 1 (S ^ 2 + ((θ + t) + (θ + t)) ^ 2) ≤ 4 * (θ + t) ^ 2 / S ^ 4 by linarith) h2t
  rw [mul_sub] at g4
  rw [e1]
  rw [mul_add] at hp'
  linarith

end CriticalFK.P158
