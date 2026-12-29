import CriticalFK.P1433Random
import CriticalFK.P54EndArea
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! P1433: from almost every rescaled shift to the shift itself. Null sets only; the law of the field is arbitrary. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
open IGBlueprint.Lib.N62_4ChartLaw
namespace CriticalFK.P1433
open S01 MoT.S03S2

/-- Smooth functions with compact support in the plane without 0. -/
def Smooth0 (g : ℂ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ points deletedPlane

/-- The field of the rescaled function. -/
def addq (g : ℂ → ℝ) (q : ℂ) : CylinderField := regular deletedPlane fun w => g (q * w)

/-- For almost every t the shift by g (q t ·) keeps the null sets of μ, for null sets which may depend on t. -/
def Keeps (μ : Measure CylinderField) {T : Type} [MeasurableSpace T] (ν : Measure T) (q : T → ℂ) : Prop :=
  ∀ g, Smooth0 g → ∀ S : Set (CylinderField × T), MeasurableSet S → (∀ᵐ t ∂ν, ∀ᵐ k ∂μ, (k, t) ∉ S) →
    ∀ᵐ t ∂ν, ∀ᵐ k ∂μ, (k + addq g (q t), t) ∉ S

theorem loc_mul {g : ℂ → ℝ} (hg : Continuous g) (q : ℂ) :
    LocallyIntegrableOn (fun w : ℂ => g (q * w)) (points deletedPlane) :=
  (hg.comp (by fun_prop)).locallyIntegrable.locallyIntegrableOn _

theorem measurable_reg {P : Type*} [MeasurableSpace P] {Γ : P → ℂ → ℝ} (h : Measurable fun p : P × ℂ => Γ p.1 p.2)
    (hl : ∀ p, LocallyIntegrableOn (Γ p) (points deletedPlane)) : Measurable fun p => regular deletedPlane (Γ p) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun p => regular deletedPlane (Γ p) φ) = fun p => ∫ z : ℂ, Γ p z * φ z := by
    funext p
    rw [Lib.N25_2.regular_apply (hl p)]
  rw [e]
  have h2 : StronglyMeasurable fun p : P × ℂ => Γ p.1 p.2 * φ p.2 :=
    (h.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact h2.integral_prod_right.measurable

theorem addq_add {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) (q : ℂ) :
    addq (fun w => f w + g w) q = addq f q + addq g q :=
  reg_add (f := fun w => f (q * w)) (g := fun w => g (q * w)) (loc_mul hf q) (loc_mul hg q)

theorem Smooth0.neg {g : ℂ → ℝ} (hg : Smooth0 g) : Smooth0 fun w => -g w := by
  have e : (fun w => -g w) = -g := rfl
  refine ⟨hg.1.neg, ?_, ?_⟩
  · rw [e]; exact hg.2.1.neg
  · rw [e, tsupport_neg]; exact hg.2.2

theorem addq_neg {g : ℂ → ℝ} (hg : Continuous g) (q : ℂ) : addq (fun w => -g w) q + addq g q = 0 := by
  rw [← addq_add (f := fun w => -g w) (g := g) hg.neg hg]
  simp only [neg_add_cancel]
  exact Lib.N25_2.regular_zero _

theorem smooth0_of {g : ℂ → ℝ} {K : Set ℂ} (h1 : ContDiff ℝ (⊤ : ℕ∞) g) (hK : IsCompact K) (hKD : K ⊆ points deletedPlane)
    (h : ∀ w ∉ K, g w = 0) : Smooth0 g := by
  have hs : tsupport g ⊆ K := closure_minimal (fun w hw => by_contra fun h' => hw (h w h')) hK.isClosed
  exact ⟨h1, HasCompactSupport.intro hK h, hs.trans hKD⟩

theorem measurable_null {P : Type*} [MeasurableSpace P] {μ : Measure CylinderField} [SFinite μ]
    {S : Set (P × CylinderField)} (hS : MeasurableSet S) : MeasurableSet {p | ∀ᵐ k ∂μ, (p, k) ∉ S} := by
  have e : {p | ∀ᵐ k ∂μ, (p, k) ∉ S} = (fun p => μ (Prod.mk p ⁻¹' S)) ⁻¹' {0} := by
    ext p
    simp only [Set.mem_ofPred_eq, ae_iff, not_not, mem_preimage, mem_singleton_iff]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left hS (measurableSet_singleton 0)

theorem upgrade {μ : Measure CylinderField} [SFinite μ] {T : Type} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {q : T → ℂ} (hq : Measurable q) (l : ℂ)
    (h : Keeps μ (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) fun p => q p.1 * Complex.exp (l * p.2)) : Keeps μ ν q := by
  intro g hg S hS h0
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 3 / 8, by norm_num, by norm_num⟩
  let F : ℝ × ℂ → ℝ := fun p => χ p.1 * g (Complex.exp (-(l * p.1)) * p.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine (χ.contDiff.comp contDiff_fst).mul (hg.1.comp (ContDiff.mul ?_ contDiff_snd))
    exact Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).neg)
  have hχ : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → χ s = 0 := by
    intro s hs
    refine χ.zero_of_le_dist ?_
    change (3 / 8 : ℝ) ≤ dist s (1 / 2)
    rw [Real.dist_eq]
    by_contra hc
    have := abs_lt.1 (not_le.1 hc)
    exact hs ⟨by linarith [this.1], by linarith [this.2]⟩
  let K : Set ℂ := (fun p : ℝ × ℂ => Complex.exp (l * p.1) * p.2) '' (Icc (0 : ℝ) 1 ×ˢ tsupport g)
  have hKc : IsCompact K := (isCompact_Icc.prod hg.2.1).image (by fun_prop)
  have hKD : K ⊆ points deletedPlane := by
    rintro _ ⟨p, hp, rfl⟩
    exact (P50.mem_deleted _).2 (mul_ne_zero (Complex.exp_ne_zero _) ((P50.mem_deleted _).1 (hg.2.2 hp.2)))
  have hFK : ∀ w ∉ K, ∀ s, F (s, w) = 0 := by
    intro w hw s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · have : Complex.exp (-(l * s)) * w ∉ tsupport g := fun hm => hw ⟨(s, _), ⟨Ioo_subset_Icc_self hs, hm⟩, by
        change Complex.exp (l * s) * (Complex.exp (-(l * s)) * w) = w
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]⟩
      change χ s * g _ = 0
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · change χ s * g _ = 0
      rw [hχ s hs, zero_mul]
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_Icc.prod hKc) (K := Icc (0 : ℝ) 1 ×ˢ K) fun p hp => ?_
    by_cases hw : p.2 ∈ K
    · have : p.1 ∉ Ioo (0 : ℝ) 1 := fun h => hp ⟨Ioo_subset_Icc_self h, hw⟩
      change χ p.1 * g _ = 0
      rw [hχ _ this, zero_mul]
    · exact hFK p.2 hw p.1
  have e0 : ∀ s : ℝ, s ∉ Ioo (0 : ℝ) 1 → ∀ w, F (s, w) = 0 := fun s hs w => by
    change χ s * g _ = 0
    rw [hχ s hs, zero_mul]
  obtain ⟨G, hGm, hGs, hGK, hGT⟩ := random hF hFc (e0 0 (by simp)) (e0 1 (by simp)) hFK
  have hG0 : ∀ y, Smooth0 (G y) := fun y => smooth0_of (hGs y) hKc hKD (hGK y)
  let ρ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let Q : T × ℝ → ℂ := fun p => q p.1 * Complex.exp (l * p.2)
  have hQ : Measurable Q := by fun_prop
  let R : T × ℝ → CylinderField := fun p => regular deletedPlane fun w => χ p.2 * g (q p.1 * w)
  have hχm : Measurable (χ : ℝ → ℝ) := χ.continuous.measurable
  have hR : Measurable R := measurable_reg (Γ := fun (p : T × ℝ) w => χ p.2 * g (q p.1 * w))
    (((hχm.comp measurable_fst.snd)).mul (hg.1.continuous.measurable.comp
      ((hq.comp measurable_fst.fst).mul measurable_snd)))
    fun p => (continuous_const.mul (hg.1.continuous.comp (by fun_prop))).locallyIntegrable.locallyIntegrableOn _
  let Z : (T × ℝ) × (ℕ → ℝ) → CylinderField := fun p => addq (G p.2) (Q p.1)
  have hZ : Measurable Z := measurable_reg (Γ := fun (p : (T × ℝ) × (ℕ → ℝ)) w => G p.2 (Q p.1 * w))
    (hGm.comp ((measurable_snd.comp measurable_fst).prodMk ((hQ.comp measurable_fst.fst).mul measurable_snd)))
    fun p => loc_mul (hGs _).continuous _
  -- the shift by G y
  have s1 : ∀ y, ∀ᵐ p ∂ν.prod ρ, ∀ᵐ k ∂μ, (k + Z (p, y), p.1) ∉ S := fun y =>
    h (G y) (hG0 y) ((fun x : CylinderField × (T × ℝ) => (x.1, x.2.1)) ⁻¹' S)
      ((measurable_fst.prodMk measurable_snd.fst) hS) (Measure.quasiMeasurePreserving_fst.ae h0)
  have mA : MeasurableSet {x : (T × ℝ) × (ℕ → ℝ) | ∀ᵐ k ∂μ, (k + Z x, x.1.1) ∉ S} := by
    refine measurable_null (P := (T × ℝ) × (ℕ → ℝ)) (S := (fun x => (x.2 + Z x.1, x.1.1.1)) ⁻¹' S) ?_
    exact ((meas_add measurable_snd (hZ.comp measurable_fst)).prodMk measurable_fst.fst.fst) hS
  have s2 : ∀ᵐ p ∂ν.prod ρ, ∀ᵐ y ∂gauss, ∀ᵐ k ∂μ, (k + Z (p, y), p.1) ∉ S :=
    (Measure.ae_ae_comm mA).2 (ae_of_all _ s1)
  have hin : ∀ᵐ p ∂ν.prod ρ, p.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  have hFR : ∀ (p : T × ℝ) w, F (p.2, Q p * w) = χ p.2 * g (q p.1 * w) := fun p w => by
    change χ p.2 * g (Complex.exp (-(l * p.2)) * (q p.1 * Complex.exp (l * p.2) * w)) = _
    congr 2
    have : Complex.exp (-(l * p.2)) * Complex.exp (l * p.2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    linear_combination (q p.1 * w) * this
  have s3 : ∀ᵐ p ∂ν.prod ρ, ∀ᵐ y ∂gauss, ∀ᵐ k ∂μ, (k + (Z (p, y) + R p), p.1) ∉ S := by
    filter_upwards [s2, hin] with p hp hs
    obtain ⟨U, hU, hac, hGU⟩ := hGT p.2 (Ioo_subset_Ico_self hs)
    filter_upwards [hGU, ae_of_ae_map hU.aemeasurable (hac.ae_le hp)] with y h1 h2
    have e : Z (p, U y) = Z (p, y) + R p := by
      change regular deletedPlane (fun w => G (U y) (Q p * w)) = _
      rw [show (fun w => G (U y) (Q p * w)) = fun w => G y (Q p * w) + χ p.2 * g (q p.1 * w) by
        funext w; rw [h1, hFR]]
      exact reg_add (f := fun w => G y (Q p * w)) (g := fun w => χ p.2 * g (q p.1 * w)) (loc_mul (hGs y).continuous _)
        ((continuous_const.mul (hg.1.continuous.comp (by fun_prop))).locallyIntegrable.locallyIntegrableOn _)
    rwa [e] at h2
  have mB : MeasurableSet {x : (T × ℝ) × (ℕ → ℝ) | ∀ᵐ k ∂μ, (k + (Z x + R x.1), x.1.1) ∉ S} := by
    refine measurable_null (P := (T × ℝ) × (ℕ → ℝ)) (S := (fun x => (x.2 + (Z x.1 + R x.1.1), x.1.1.1)) ⁻¹' S) ?_
    exact ((meas_add measurable_snd (meas_add (hZ.comp measurable_fst) (hR.comp measurable_fst.fst))).prodMk
      measurable_fst.fst.fst) hS
  obtain ⟨y, s4⟩ := ((Measure.ae_ae_comm mB).1 s3).exists
  have hZy : Measurable fun p : T × ℝ => Z (p, y) := hZ.comp measurable_prodMk_right
  have s5 := h (fun w => -G y w) (hG0 y).neg
    ((fun x : CylinderField × (T × ℝ) => (x.1 + (Z (x.2, y) + R x.2), x.2.1)) ⁻¹' S)
    (((meas_add measurable_fst (meas_add (hZy.comp measurable_snd) (hR.comp measurable_snd))).prodMk measurable_snd.fst) hS) s4
  have s6 : ∀ᵐ p ∂ν.prod ρ, ∀ᵐ k ∂μ, (k + R p, p.1) ∉ S := by
    filter_upwards [s5] with p hp
    filter_upwards [hp] with k hk
    have e : k + addq (fun w => -G y w) (Q p) + (Z (p, y) + R p) = k + R p := by
      have := addq_neg (hGs y).continuous (Q p)
      calc _ = k + (addq (fun w => -G y w) (Q p) + addq (G y) (Q p)) + R p := by
            change k + _ + (addq (G y) (Q p) + R p) = _
            abel
        _ = _ := by rw [this, add_zero]
    intro hm
    apply hk
    change (k + addq (fun w => -G y w) (Q p) + (Z (p, y) + R p), p.1) ∈ S
    rwa [e]
  filter_upwards [Measure.ae_ae_of_ae_prod s6] with t ht
  have hpos : ∃ s : ℝ, s ∈ Metric.ball (1 / 2 : ℝ) (1 / 8) ∧ ∀ᵐ k ∂μ, (k + R (t, s), t) ∉ S := by
    have h1 : ∀ᵐ s ∂volume.restrict (Metric.ball (1 / 2 : ℝ) (1 / 8)), ∀ᵐ k ∂μ, (k + R (t, s), t) ∉ S :=
      ae_mono (Measure.restrict_mono (fun s hs => by
        have := abs_lt.1 (by simpa [Real.dist_eq] using hs)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩) le_rfl) ht
    have : (ae (volume.restrict (Metric.ball (1 / 2 : ℝ) (1 / 8)))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]
      exact (Metric.measure_ball_pos volume _ (by norm_num)).ne'
    exact ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and h1).exists
  obtain ⟨s, hs, hk⟩ := hpos
  have e : R (t, s) = addq g (q t) := by
    have : χ s = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
    simp only [R, this, one_mul]
    rfl
  rwa [e] at hk

end CriticalFK.P1433
