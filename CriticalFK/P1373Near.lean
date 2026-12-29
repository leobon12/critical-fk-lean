import CriticalFK.P1373Chart

/-! P1373: for two nested records with windows `O ≤ S`, the difference of the harmonic
means is bounded near the pole when a punctured neighbourhood of the pole is in `O`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1373
open S10 P801 P1209
open P1183 (punct bk bk_inv)
open P25 (dn dn_pos dn_lim Fr kap covJ rd)
open P1187 (up errF errFL)
open P1249 (lossB)

/-- The variance in the half-plane grows with the window. -/
theorem covJ_mono (b : ℂ) {A B : Window} (h : A ≤ B) {δ : ℝ} (hδ : 0 < δ) (y : ℂ) :
    covJ δ hδ (up b A) y y ≤ covJ δ hδ (up b B) y y := by
  have adm : LQGMetric.ZBAdmissible upperHalfPlaneOpens :=
    LQGMetric.zbAdmissible_of_subset_H subset_rfl
  refine (Lib.N30_5FinMkCov.green_mono (W := ⟨H \ up b A, (P1187.up_rel b A).2⟩)
    (W' := ⟨H \ up b B, (P1187.up_rel b B).2⟩)
    (zbAdmissible_mono (D := upperHalfPlaneOpens) (fun z hz => hz.1) adm) (fun z hz => ?_)
    (bumpTestH δ hδ y)).2
  change z ∈ H \ up b A at hz
  change z ∈ H \ up b B
  rw [P1187.compl_up] at hz ⊢
  exact ⟨hz.1, h hz.2⟩

/-- The loss is bounded near the origin of the chart, for any two windows in the disc of
which the smaller one contains a punctured disc. -/
theorem loss_le {n : ℕ} {A C : Window} (hA : A ≤ dsk n) {r : ℝ} (hr : 0 < r) (hrn : r ≤ n)
    (hb : ball 0 r \ {0} ⊆ points C) {y : ℂ} (hy : ‖y - lft n‖ < r / 2) {δ : ℝ} (hδ : 0 < δ)
    (hδr : δ < r / 2) (hF : Fr (2 * δ) (up (lft n) (punct ⟨ball 0 r, isOpen_ball⟩)) y) :
    rd δ hδ (up (lft n) A) (up (lft n) C) y ≤ lossB n r := by
  refine le_trans ?_ (P1249.loss_le (A := dsk n) (O := ⟨ball 0 r, isOpen_ball⟩) le_rfl
    (fun z hz => ball_subset_ball hrn hz) hr subset_rfl hy hδ hδr hF)
  unfold rd
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact sub_le_sub (covJ_mono _ hA hδ y) (covJ_mono _ (A := punct ⟨ball 0 r, isOpen_ball⟩)
    (fun z hz => hb ⟨hz.1, hz.2⟩) hδ y)

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {S O : Ω → Window} {G : Set Ω} {X M₂ M : PlaneTest → Ω → ℝ}
  {v₂ v : Ω → ℂ → ℝ} {r₂ r : Ω × ℂ → ℝ}

/-- The error in the disc of radius `2 ρ` around the pole, divided by `ρ²`. -/
def AP (k n : ℕ) (G : Set Ω) (S O : Ω → Window) (r₂ r : Ω × ℂ → ℝ)
    (η ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (ENNReal.ofReal (ρ ^ 2))⁻¹ * ∫⁻ y, (ball (lft n) (2 * ρ)).indicator 1 y *
    errFL η 1 (up (lft n) (WA k n S ω)) (up (lft n) (WC k n G S O ω))
      (fun y => dif k n r₂ r (ω, y)) y

/-- **Fubini and Fatou**: these averages have finite limes inferior. -/
theorem ae_liminf (D : Dat 𝒢 𝒥 P S O G X M₂ M v₂ v r₂ r) (k n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, liminf (fun i => AP k n G S O r₂ r η (dn i) ω) atTop < ⊤ := by
  have h := D.le1.trans D.le2
  have mA := (P1187.measurable_up (lft n)).comp (measurable_WA k n D.mS)
  have mC := (P1187.measurable_up (lft n)).comp
    (measurable_WC k n D.mG (D.mS.mono D.le1 le_rfl) D.mO)
  have mA' : Measurable[mΩ, hittingSigma] (up (lft n) ∘ WA k n S) := mA.mono h le_rfl
  have mC' : Measurable[mΩ, hittingSigma] (up (lft n) ∘ WC k n G S O) := mC.mono D.le2 le_rfl
  have md := measurable_dif k n D.mr₂ D.mr
  have mw : ∀ ρ : ℝ, Measurable fun p : Ω × ℂ => (ball (lft n) (2 * ρ)).indicator
      (1 : ℂ → ℝ≥0∞) p.2 := fun ρ =>
    (measurable_one.indicator measurableSet_ball).comp measurable_snd
  have me : ∀ j, Measurable fun p : Ω × ℂ => errF (dn j) (dn_pos j) η 1
      ((up (lft n) ∘ WA k n S) p.1) ((up (lft n) ∘ WC k n G S O) p.1)
        (fun y => dif k n r₂ r (p.1, y)) p.2 := fun j =>
    P1187.measurable_errF mA' (fun ω => P1187.up_rel _ _) mC' (fun ω => P1187.up_rel _ _) md
      (dn_pos j) η 1
  have hk : kap η 1 ≠ ⊤ := by
    unfold kap
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have mAP : ∀ i, Measurable (AP k n G S O r₂ r η (dn i)) := fun i => by
    have h1 := (mw (dn i)).mul (Measurable.liminf me)
    exact Measurable.const_mul (h1.lintegral_prod_right') _
  set Q : ℝ≥0∞ := kap η 1 * ENNReal.ofReal (4 * Real.pi) with hQ
  have hb : ∀ i, ∫⁻ ω, AP k n G S O r₂ r η (dn i) ω ∂P ≤ Q := fun i => by
    have hd := dn_pos i
    have hp : ENNReal.ofReal (dn i ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h1 := P25.fub (P := P) (mw (dn i)) me hk fun j y =>
      P1187.side_one (nested D k n) D.le1 mA (fun ω => P1187.up_rel _ _) mC
        (fun ω => P1187.up_rel _ _) md D.le2 hη 1 (dn_pos j)
        (q := fun _ => (ball (lft n) (2 * dn i)).indicator (1 : ℂ → ℝ≥0∞) y)
        measurable_const y
    have h2 : ∫⁻ _ : Ω, (∫⁻ y, (ball (lft n) (2 * dn i)).indicator (1 : ℂ → ℝ≥0∞) y) ∂P =
        ENNReal.ofReal (dn i ^ 2) * ENNReal.ofReal (4 * Real.pi) := by
      rw [lintegral_const, measure_univ, mul_one, lintegral_indicator_one measurableSet_ball,
        Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [NNReal.coe_real_pi]; ring
    unfold AP
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hp)]
    refine (mul_le_mul_right (h1.trans_eq (by rw [h2])) _).trans_eq ?_
    rw [hQ, mul_left_comm, ← mul_assoc (ENNReal.ofReal (dn i ^ 2))⁻¹,
      ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top, one_mul]
  refine ae_lt_top (Measurable.liminf mAP) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top : Q ≠ ⊤) ?_)
  refine (lintegral_liminf_le mAP).trans (liminf_le_of_le (by isBoundedDefault) fun b h => ?_)
  obtain ⟨i, hi⟩ := h.exists
  exact hi.trans (hb i)

/-- **The bound near the pole** for two nested records, simultaneously in all charts. -/
theorem dat_bdd (D : Dat 𝒢 𝒥 P S O G X M₂ M v₂ v r₂ r) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ k n : ℕ, img (rationalPoint k) (S ω) ≤ dsk n →
      ∀ q : ℝ, 0 < q → ball 0 q \ {0} ⊆ points (img (rationalPoint k) (O ω)) →
        ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v ω y - v₂ ω y| ≤ B := by
  have hs := ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun N : ℕ =>
    ae_liminf D k n (η := (N : ℝ) + 1) (by positivity)
  filter_upwards [hs, D.sub, D.mean₂, D.mean] with ω hs hsub hm₂ hm hG k n hk q₀ hq₀ hqO₀
  obtain ⟨hh, -, hr⟩ := hm hG
  obtain ⟨hh₂, -, hr₂⟩ := hm₂
  have hOS := hsub hG
  set a : ℂ := rationalPoint k with ha
  set b : ℂ := lft n with hb
  have eA : WA k n S ω = img a (S ω) := ite_eq_left hk
  have eC : WC k n G S O ω = img a (O ω) := ite_eq_left ⟨hG, hk⟩
  have hn : (0 : ℝ) < n := by
    have h1 : ((q₀ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) q₀ \ {0} := by
      refine ⟨?_, by simpa using hq₀.ne'⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have h2 := hk (img_mono a hOS (hqO₀ h1))
    exact (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 h2)
  set q : ℝ := min q₀ n with hqd
  have hq : 0 < q := lt_min hq₀ hn
  have hqn : q ≤ n := min_le_right _ _
  have hqO : ball 0 q \ {0} ⊆ points (img a (O ω)) :=
    (sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))).trans hqO₀
  obtain ⟨N, hN⟩ := exists_nat_ge (lossB n q)
  have hloss : lossB n q ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  set f : ℂ → ℝ := fun y => v ω (bk a (y - b)) - v₂ ω (bk a (y - b)) with hf
  have hin : ∀ y ∈ ball b (q / 2) \ {b}, y - b ∈ ball (0 : ℂ) q \ {0} := fun y hy => by
    refine ⟨?_, sub_ne_zero.2 hy.2⟩
    have := mem_ball_iff_norm.1 hy.1
    rw [mem_ball_zero_iff]; linarith
  have hharm : InnerProductSpace.HarmonicOnNhd f (ball b (q / 2) \ {b}) := by
    have h0 : ∀ {u : ℂ → ℝ}, Harmonic (points (O ω)) u →
        InnerProductSpace.HarmonicOnNhd (fun y => u (bk a (y - b))) (ball b (q / 2) \ {b}) :=
      fun {u} hu => LQGMetric.harmonicOnNhd_comp_holo (f := fun y => bk a (y - b)) (O ω).isOpen
        (isOpen_ball.sdiff isClosed_singleton : IsOpen (ball b (q / 2) \ {b})) hu
        (fun y hy => (((differentiableAt_id.sub_const b).inv (hin y hy).2).add_const
          a).differentiableWithinAt)
        fun y hy => (hqO (hin y hy)).2
    exact fun y hy => (h0 hh y hy).sub (h0 (fun z hz => hh₂ z (hOS hz)) y hy)
  have herr : ∀ y ∈ ball b (q / 2) \ {b}, ENNReal.ofReal |f y| ≤
      errFL ((N : ℝ) + 1) 1 (up b (WA k n S ω)) (up b (WC k n G S O ω))
        (fun y => dif k n r₂ r (ω, y)) y := fun y hy => by
    have hyO := hqO (hin y hy)
    have e : f y = (fun y => dif k n r₂ r (ω, y)) y := by
      have e1 := hr _ hyO.2
      have e2 := hr₂ _ (hOS hyO.2)
      simp only at e1 e2
      simp only [hf, dif]
      rw [← ha, ← hb, e1, e2]
    rw [e, eA, eC]
    refine P1249.abs_le_err (w := fun y => dif k n r₂ r (ω, y)) ?_
    have hyn : ‖y - b‖ < n := by
      have := mem_ball_zero_iff.1 (hin y hy).1
      linarith
    have hyH : y ∈ H := by
      have h2 := (abs_lt.1 ((Complex.abs_im_le_norm (y - b)).trans_lt hyn)).1
      rw [hb, lft] at h2
      show 0 < y.im
      simp at h2; linarith
    have hyC : y ∈ H \ up b (img a (O ω)) := by
      rw [P1187.compl_up]; exact ⟨hyH, hyO⟩
    have hyB : y ∈ H \ up b (punct ⟨ball 0 q, isOpen_ball⟩) := by
      rw [P1187.compl_up]; exact ⟨hyH, hin y hy⟩
    have hd := (tendsto_nhdsWithin_iff.1 dn_lim).1.eventually_lt_const (half_pos hq)
    filter_upwards [dn_lim.eventually (P25.eventually_Fr (P1187.up_rel b _).2 hyC),
      dn_lim.eventually (P25.eventually_Fr (P1187.up_rel b _).2 hyB), hd] with j h1 h1' h2
    exact ⟨h1, (loss_le hk hq hqn hqO (mem_ball_iff_norm.1 hy.1) (dn_pos j) h2
      h1').trans hloss⟩
  obtain ⟨K, hK0, hK⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hs k n N)
  have hfr := frequently_lt_of_liminf_lt (by isBoundedDefault) hK.1
  have hd2 : ∀ᶠ i in atTop, 2 * dn i < q / 2 := by
    have := ((tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const (half_pos hq)
  obtain ⟨ρ, B, hρ, hB⟩ := P1249.bdd_near (K := K) (half_pos hq) hharm dn_pos
    (tendsto_nhdsWithin_iff.1 dn_lim).1 ((hfr.and_eventually hd2).mono fun i hi => by
      have hd := dn_pos i
      have hp : ENNReal.ofReal (dn i ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have h1 : ∫⁻ y in ball b (2 * dn i), ENNReal.ofReal |f y| ≤
          ∫⁻ y, (ball b (2 * dn i)).indicator 1 y * errFL ((N : ℝ) + 1) 1
            (up b (WA k n S ω)) (up b (WC k n G S O ω))
              (fun y => dif k n r₂ r (ω, y)) y := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton b)] with y hy
        by_cases hyb : y ∈ ball b (2 * dn i)
        · rw [indicator_of_mem hyb, indicator_of_mem hyb, Pi.one_apply, one_mul]
          exact herr y ⟨ball_subset_ball hi.2.le hyb, hy⟩
        · rw [indicator_of_notMem hyb]; exact zero_le
      refine h1.trans ?_
      have h2 := mul_le_mul_right hi.1.le (ENNReal.ofReal (dn i ^ 2))
      unfold AP at h2
      rw [← mul_assoc, ENNReal.mul_inv_cancel hp ENNReal.ofReal_ne_top, one_mul] at h2
      rw [mul_comm K, ENNReal.ofReal_mul (sq_nonneg _)]
      exact h2)
  refine ⟨‖a‖ + ρ⁻¹, B, fun z hz => ?_⟩
  have h1 : ρ⁻¹ < ‖z - a‖ := by
    have := norm_sub_norm_le z a
    linarith
  have h0 : 0 < ‖z - a‖ := (inv_pos.2 hρ).trans h1
  have h2 := hB ((z - a)⁻¹ + b) (by
      rw [add_sub_cancel_right, norm_inv]; exact inv_pos.2 h0) (by
      rw [add_sub_cancel_right, norm_inv]; exact inv_lt_of_inv_lt₀ hρ h1)
  simpa only [hf, add_sub_cancel_right, bk_inv] using h2

end CriticalFK.P1373
