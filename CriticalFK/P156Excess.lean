import CriticalFK.P156Kernel
import CriticalFK.P156Cost

/-! The discrete drift of the killed power `S^q`: a uniform bound away from the
axes and its limit, minus the generator. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

def GM (q η : ℝ) (z : ℝ × ℝ) : ℝ := min (GG q z) (η ^ q)

/-- One discrete step of the killed power. -/
def drift (q : ℝ) (δ : ℝ≥0) (z : ℝ × ℝ) : ℝ := GG q z - ∫ ξ, GG q (z + ξ) ∂mu2 δ

def phi (q η : ℝ) (z ξ : ℝ × ℝ) : ℝ := GG q z - (GM q η (z + ξ) + GM q η (z - ξ)) / 2

/-- Points at distance `2η` from the axes. -/
def Bx (η : ℝ) : Set (ℝ × ℝ) := {z | 2 * η ≤ z.1 ∧ 2 * η ≤ z.2}

variable {q η : ℝ}

lemma Bx_sub (h : 0 < η) : Bx η ⊆ positiveQuadrant := fun z hz =>
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

lemma isClosed_Bx (η : ℝ) : IsClosed (Bx η) :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)

lemma measurable_GG (q : ℝ) : Measurable (GG q) := by
  have : MeasurableSet positiveQuadrant := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)
  exact Measurable.ite this (by fun_prop) measurable_const

lemma measurable_GM (q η : ℝ) : Measurable (GM q η) := (measurable_GG q).min measurable_const

lemma GM_nonneg (h : 0 < η) (z : ℝ × ℝ) : 0 ≤ GM q η z :=
  le_min (GG_nonneg q z) (Real.rpow_nonneg h.le _)

lemma GG_le (hq : q ≤ 0) (h : 0 < η) {z : ℝ × ℝ} (hz : η ≤ z.1 + z.2) : GG q z ≤ η ^ q := by
  unfold GG; split_ifs
  · exact Real.rpow_le_rpow_of_nonpos h hz hq
  · exact Real.rpow_nonneg h.le _

lemma GM_eq (hq : q ≤ 0) (h : 0 < η) {z : ℝ × ℝ} (hz : η ≤ z.1 + z.2) : GM q η z = GG q z :=
  min_eq_left (GG_le hq h hz)

lemma GM_eq2 (hq : q ≤ 0) (h : 0 < η) {z : ℝ × ℝ} (hz : 2 * η ≤ z.2) : GM q η z = GG q z := by
  by_cases hp : z ∈ positiveQuadrant
  · exact GM_eq hq h (by linarith [hp.1])
  · have : GG q z = 0 := ite_eq_right hp
    rw [GM, this]; exact min_eq_left (Real.rpow_nonneg h.le _)

lemma GM_eq1 (hq : q ≤ 0) (h : 0 < η) {z : ℝ × ℝ} (hz : 2 * η ≤ z.1) : GM q η z = GG q z := by
  have := GM_eq2 hq h (z := z.swap) hz
  rwa [GM, GG_swap] at this

/-- Second difference of a power at a point far from zero. -/
lemma second_diff (h0 : -1 < q) (hq : q ≤ 0) {S a : ℝ} (hS : 0 < S) (ha : |a| ≤ S / 2) :
    |S ^ q - ((S + a) ^ q + (S - a) ^ q) / 2| ≤ S ^ q * (2 * (a ^ 2 / S ^ 2)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = |a| / S := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hk1 : k ≤ 1 / 2 := by rw [hk, div_le_iff₀ hS]; linarith
  have e4 : (S + a) ^ q + (S - a) ^ q = S ^ q * ((1 + k) ^ q + (1 - k) ^ q) := by
    have g1 : S * (1 + k) = S + |a| := by rw [hk]; field_simp
    have g2 : S * (1 - k) = S - |a| := by rw [hk]; field_simp
    rw [mul_add, ← Real.mul_rpow hS.le (by linarith), ← Real.mul_rpow hS.le (by linarith), g1, g2]
    rcases abs_choice a with hh | hh <;> rw [hh]
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have a1 := two_le hq hk0 (by linarith)
  have b1 := le_two h0 hq hk0 (by linarith)
  have hSq : 0 < S ^ q := Real.rpow_pos_of_pos hS _
  have k2 : k ^ 2 ≤ 1 / 4 := by nlinarith
  have k3 : -q * k ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg k]
  have hd : 2 * -q * k ^ 2 / (1 - k ^ 2) ≤ 4 * k ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg k]
  have hka : a ^ 2 / S ^ 2 = k ^ 2 := by rw [hk, div_pow, sq_abs]
  rw [e4, hka, show S ^ q - S ^ q * ((1 + k) ^ q + (1 - k) ^ q) / 2 =
    -(S ^ q * (((1 + k) ^ q + (1 - k) ^ q - 2) / 2)) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg hSq.le (by linarith))]
  exact mul_le_mul_of_nonneg_left (by linarith) hSq.le

lemma phi_bound (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1) {z : ℝ × ℝ} (hz : z ∈ Bx η)
    (u v : ℝ) : |phi q η z (u, v)| ≤ η ^ q / η ^ 2 * (min 1 (u ^ 2) + min 1 (v ^ 2)) := by
  have hM : 0 < η ^ q := Real.rpow_pos_of_pos h _
  have hη2 : 0 < η ^ 2 := by positivity
  obtain ⟨hx, hy⟩ : 2 * η ≤ z.1 ∧ 2 * η ≤ z.2 := hz
  have hG : GG q z ≤ η ^ q := GG_le hq h (by linarith)
  have hfar : |phi q η z (u, v)| ≤ η ^ q := by
    have a1 := GM_nonneg (q := q) h (z + (u, v))
    have a2 := GM_nonneg (q := q) h (z - (u, v))
    have b1 : GM q η (z + (u, v)) ≤ η ^ q := min_le_right _ _
    have b2 : GM q η (z - (u, v)) ≤ η ^ q := min_le_right _ _
    have := GG_nonneg q z
    unfold phi; rw [abs_le]; constructor <;> linarith
  have hmu : 0 ≤ min 1 (u ^ 2) := le_min zero_le_one (sq_nonneg _)
  have hmv : 0 ≤ min 1 (v ^ 2) := le_min zero_le_one (sq_nonneg _)
  have hbig : ∀ s : ℝ, η < |s| → η ^ 2 ≤ min 1 (s ^ 2) := fun s hs => by
    refine le_min (by nlinarith) ?_
    rw [← sq_abs s]; exact pow_le_pow_left₀ h.le hs.le 2
  have hfar' : η ^ 2 ≤ min 1 (u ^ 2) + min 1 (v ^ 2) →
      |phi q η z (u, v)| ≤ η ^ q / η ^ 2 * (min 1 (u ^ 2) + min 1 (v ^ 2)) := fun hh => by
    refine hfar.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hη2]
    exact mul_le_mul_of_nonneg_left hh hM.le
  rcases lt_or_ge η |u| with hu | hu
  · exact hfar' (by linarith [hbig u hu])
  rcases lt_or_ge η |v| with hv | hv
  · exact hfar' (by linarith [hbig v hv])
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  obtain ⟨S, hS⟩ : ∃ S, S = z.1 + z.2 := ⟨_, rfl⟩
  have hS4 : 4 * η ≤ S := by linarith
  have hSp : 0 < S := by linarith
  have e1 : GM q η (z + (u, v)) = (S + (u + v)) ^ q := by
    rw [GM_eq hq h (by simp; linarith), GG, ite_eq_left ⟨by simp; linarith, by simp; linarith⟩]
    congr 1; simp [hS]; ring
  have e2 : GM q η (z - (u, v)) = (S - (u + v)) ^ q := by
    rw [GM_eq hq h (by simp; linarith), GG, ite_eq_left ⟨by simp; linarith, by simp; linarith⟩]
    congr 1; simp [hS]; ring
  have e3 : GG q z = S ^ q := by rw [hS]; exact ite_eq_left ⟨by linarith, by linarith⟩
  have hSM : S ^ q ≤ η ^ q := e3 ▸ hG
  have hmu' : min 1 (u ^ 2) = u ^ 2 := min_eq_right (by rw [← sq_abs]; nlinarith [abs_nonneg u])
  have hmv' : min 1 (v ^ 2) = v ^ 2 := min_eq_right (by rw [← sq_abs]; nlinarith [abs_nonneg v])
  have hd := second_diff h0 hq hSp (a := u + v) (by have := abs_add_le u v; linarith)
  have hk2 : 2 * ((u + v) ^ 2 / S ^ 2) ≤ (u ^ 2 + v ^ 2) / η ^ 2 := by
    rw [← mul_div_assoc]
    have k1 : 2 * (u + v) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    have k2 : 4 * η ^ 2 ≤ S ^ 2 := by nlinarith
    calc _ ≤ 4 * (u ^ 2 + v ^ 2) / (4 * η ^ 2) := div_le_div₀ (by positivity) k1 (by positivity) k2
      _ = _ := by field_simp
  rw [hmu', hmv', phi, e1, e2, e3]
  calc _ ≤ _ := hd
    _ ≤ η ^ q * ((u ^ 2 + v ^ 2) / η ^ 2) := mul_le_mul hSM hk2 (by positivity) hM.le
    _ = _ := by ring

/-! ### The singular remainder -/

lemma mu_restrict_le {δ : ℝ≥0} (hδ : 0 < δ) (h : 0 < η) :
    (mu δ).restrict {u | η ≤ |u|} ≤ ENNReal.ofReal (δ / (2 * η ^ 2)) • volume := by
  have hms : MeasurableSet {u : ℝ | η ≤ |u|} := measurableSet_le measurable_const measurable_id.abs
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, mu, cauchyMeasure_of_scale_ne_zero 0 (SmallBall.scale_ne_zero hδ),
    withDensity_apply _ (hs.inter hms), Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ u in s ∩ {u | η ≤ |u|}, cauchyPDF 0 (cauchyTimeScale δ) u
      ≤ ∫⁻ _ in s ∩ {u | η ≤ |u|}, ENNReal.ofReal (δ / (2 * η ^ 2)) := by
        refine setLIntegral_mono measurable_const fun u hu => ENNReal.ofReal_le_ofReal ?_
        rw [cauchy_density]
        have h1 : η ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ h.le hu.2 2
        have := sq_nonneg (Real.pi / 2 * (δ : ℝ))
        gcongr; linarith
    _ = ENNReal.ofReal (δ / (2 * η ^ 2)) * volume (s ∩ {u | η ≤ |u|}) := by simp
    _ ≤ _ := by gcongr; exact inter_subset_left

/-- A function supported near zero, seen from a point at distance `2η`. -/
lemma shifted {δ : ℝ≥0} (hδ : 0 < δ) (h : 0 < η) {x : ℝ} (hx : 2 * η ≤ x) {f : ℝ → ℝ}
    (hf0 : ∀ u, 0 ≤ f u) (hf : Integrable f) (hs : ∀ u, η ≤ u → f u = 0) :
    Integrable (fun u => f (x + u)) (mu δ) ∧
      ∫ u, f (x + u) ∂mu δ ≤ δ / (2 * η ^ 2) * ∫ u, f u := by
  have hsub : Function.support (fun u => f (x + u)) ⊆ {u | η ≤ |u|} := fun u hu => by
    have h1 : x + u < η := by
      by_contra hc; exact hu (hs _ (not_lt.1 hc))
    have : u ≤ -η := by linarith
    have h2 : η ≤ |u| := le_abs.2 (Or.inr (by linarith))
    exact h2
  have hfx : Integrable (fun u => f (x + u)) := hf.comp_add_left x
  have hi := hfx.smul_measure (c := ENNReal.ofReal (δ / (2 * η ^ 2))) ENNReal.ofReal_ne_top
  have hms : MeasurableSet {u : ℝ | η ≤ |u|} := measurableSet_le measurable_const measurable_id.abs
  constructor
  · have := hi.mono_measure (mu_restrict_le hδ h)
    exact (integrableOn_iff_integrable_of_support_subset hsub).1 this
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {u | η ≤ |u|})
      (fun u hu => by by_contra hc; exact hu (hsub hc))]
    refine (integral_mono_measure (mu_restrict_le hδ h) (.of_forall fun u => hf0 _) hi).trans ?_
    rw [integral_smul_measure, integral_add_left_eq_self f x,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

def ra (q η x : ℝ) : ℝ := (Ioo 0 η).indicator (fun x => x ^ q) x
def rb (η x : ℝ) : ℝ := (Ioo 0 η).indicator (fun _ => 1) x

lemma rest_le (hq : q ≤ 0) (h : 0 < η) (z : ℝ × ℝ) : GG q z - GM q η z ≤ ra q η z.1 * rb η z.2 := by
  have hr : 0 ≤ ra q η z.1 * rb η z.2 := mul_nonneg
    (indicator_nonneg (fun x hx => Real.rpow_nonneg hx.1.le _) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)
  rcases le_or_gt η (z.1 + z.2) with hz | hz
  · rw [GM_eq hq h hz, sub_self]; exact hr
  by_cases hp : z ∈ positiveQuadrant
  · have h1 : z.1 ∈ Ioo 0 η := ⟨hp.1, by linarith [hp.2]⟩
    have h2 : z.2 ∈ Ioo 0 η := ⟨hp.2, by linarith [hp.1]⟩
    rw [ra, rb, indicator_of_mem h1, indicator_of_mem h2, mul_one]
    have : GG q z ≤ z.1 ^ q := by
      rw [GG, ite_eq_left hp]
      exact Real.rpow_le_rpow_of_nonpos hp.1 (by linarith [hp.2]) hq
    linarith [GM_nonneg (q := q) h z]
  · have : GG q z = 0 := ite_eq_right hp
    rw [this]; linarith [GM_nonneg (q := q) h z]

lemma rest_nonneg (z : ℝ × ℝ) : 0 ≤ GG q z - GM q η z := sub_nonneg.2 (min_le_left _ _)

/-- Constant of the remainder. -/
def Cr (q η : ℝ) : ℝ := (1 / (2 * η ^ 2) * ∫ x, ra q η x) * (1 / (2 * η ^ 2) * ∫ x, rb η x)

lemma rest_bound (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) {δ : ℝ≥0} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Bx η) : Integrable (fun ξ => GG q (z + ξ) - GM q η (z + ξ)) (mu2 δ) ∧
      ∫ ξ, (GG q (z + ξ) - GM q η (z + ξ)) ∂mu2 δ ≤ δ ^ 2 * Cr q η := by
  have ia : Integrable (ra q η) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := η) h0)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le] at this
    exact (integrable_indicator_iff measurableSet_Ioo).2 this
  have ib : Integrable (rb η) := (integrable_indicator_iff measurableSet_Ioo).2 (by simp)
  have a0 : ∀ x, 0 ≤ ra q η x := indicator_nonneg fun x hx => Real.rpow_nonneg hx.1.le _
  have b0 : ∀ x, 0 ≤ rb η x := indicator_nonneg fun _ _ => zero_le_one
  have ha := shifted hδ h hz.1 a0 ia fun u hu => indicator_of_notMem (fun h => by linarith [h.2]) _
  have hb := shifted hδ h hz.2 b0 ib fun u hu => indicator_of_notMem (fun h => by linarith [h.2]) _
  have hp : Integrable (fun ξ : ℝ × ℝ => ra q η (z.1 + ξ.1) * rb η (z.2 + ξ.2)) (mu2 δ) :=
    ha.1.mul_prod hb.1
  have hle : ∀ ξ, GG q (z + ξ) - GM q η (z + ξ) ≤ ra q η (z.1 + ξ.1) * rb η (z.2 + ξ.2) :=
    fun ξ => rest_le hq h (z + ξ)
  have hi : Integrable (fun ξ => GG q (z + ξ) - GM q η (z + ξ)) (mu2 δ) := by
    refine hp.mono' (((measurable_GG q).comp (measurable_const_add z)).sub
      ((measurable_GM q η).comp (measurable_const_add z))).aestronglyMeasurable (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (rest_nonneg _)]; exact hle ξ
  refine ⟨hi, (integral_mono hi hp hle).trans ?_⟩
  rw [integral_prod_mul (fun u => ra q η (z.1 + u)) (fun v => rb η (z.2 + v))]
  refine (mul_le_mul ha.2 hb.2 (integral_nonneg fun _ => b0 _)
    (mul_nonneg (by positivity) (integral_nonneg a0))).trans (le_of_eq ?_)
  unfold Cr; ring

lemma mu2_neg {δ : ℝ≥0} (hδ : 0 < δ) (f : ℝ × ℝ → ℝ) (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) : ∫ ξ, f (-ξ) ∂mu2 δ = ∫ ξ, f ξ ∂mu2 δ := by
  have h1 : ∀ g : ℝ → ℝ, ∫ u, g (-u) ∂mu δ = ∫ u, g u ∂mu δ := fun g => by
    rw [Semigroup.integral_density hδ, Semigroup.integral_density hδ]
    exact Semigroup.integral_pdf_reflect δ g
  have hi : Integrable (fun ξ => f (-ξ)) (mu2 δ) := by
    have : Measurable fun ξ => f (-ξ) := hf.comp measurable_neg
    exact Integrable.of_bound this.aestronglyMeasurable C (.of_forall fun _ => hC _)
  rw [integral_prod _ hi, integral_prod _ (Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun _ => hC _)),
    ← h1 (fun u => ∫ v, f (u, v) ∂mu δ)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  exact h1 (fun v => f (-u, v))

lemma drift_eq (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) {δ : ℝ≥0} (hδ : 0 < δ) {z : ℝ × ℝ}
    (hz : z ∈ Bx η) : drift q δ z = (∫ ξ, phi q η z ξ ∂mu2 δ) -
      ∫ ξ, (GG q (z + ξ) - GM q η (z + ξ)) ∂mu2 δ := by
  have hb : ∀ z, |GM q η z| ≤ η ^ q := fun z => by
    rw [abs_of_nonneg (GM_nonneg h z)]; exact min_le_right _ _
  have i1 : Integrable (fun ξ => GM q η (z + ξ)) (mu2 δ) :=
    .of_bound ((measurable_GM q η).comp (measurable_const_add z)).aestronglyMeasurable _
      (.of_forall fun _ => hb _)
  have hms : Measurable fun ξ => GM q η (z - ξ) := (measurable_GM q η).comp (measurable_const_sub z)
  have i2 : Integrable (fun ξ => GM q η (z - ξ)) (mu2 δ) :=
    .of_bound hms.aestronglyMeasurable _ (.of_forall fun _ => hb _)
  have i3 := (rest_bound h0 hq h hδ hz).1
  have e1 : ∫ ξ, GM q η (z - ξ) ∂mu2 δ = ∫ ξ, GM q η (z + ξ) ∂mu2 δ := by
    rw [← mu2_neg hδ _ hms (fun _ => hb _)]; simp
  have e2 : ∫ ξ, GG q (z + ξ) ∂mu2 δ = (∫ ξ, GM q η (z + ξ) ∂mu2 δ) +
      ∫ ξ, (GG q (z + ξ) - GM q η (z + ξ)) ∂mu2 δ := by
    rw [← integral_add i1 i3]; simp
  unfold drift phi
  have i4 : Integrable (fun ξ => (GM q η (z + ξ) + GM q η (z - ξ)) / 2) (mu2 δ) :=
    (i1.add i2).div_const 2
  rw [integral_sub (integrable_const _) i4, integral_div, integral_add i1 i2, e1, e2]
  simp; ring

end CriticalFK.P156
