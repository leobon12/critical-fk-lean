import CriticalFK.P1249Max
import CriticalFK.P1249Loss

/-! P1249: the harmonic mean of the finer record is bounded near the pole when both
sides contain it, for the data `P1209.SideData` of one side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1249
open S10 P801 P1209
open P1183 (punct bk mv mv_side zero_mem_iff bk_inv)
open P25 (dn dn_pos dn_lim Fr kap)
open P1187 (up errF errFL)

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W W₂ : Ω → S10.Wall} {s s₂ : Side} {A₀ G : Set Ω}
  {X X₂ M : PlaneTest → Ω → ℝ} {c : Ω → ℝ} {v : Ω → ℂ → ℝ} {r : Ω × ℂ → ℝ}

/-- The error in the disc of radius `2 ρ` around the pole, divided by `ρ²`. -/
def AP (k n : ℕ) (A₀ G : Set Ω) (W W₂ : Ω → S10.Wall) (s s₂ : Side) (c : Ω → ℝ) (r : Ω × ℂ → ℝ)
    (η ρ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (ENNReal.ofReal (ρ ^ 2))⁻¹ * ∫⁻ y, (ball (lft n) (2 * ρ)).indicator 1 y *
    errFL η 1 (up (lft n) (WA k n A₀ W s ω)) (up (lft n) (WC k n A₀ G W W₂ s s₂ ω))
      (fun y => dif k n c r (ω, y)) y

/-- **Fubini and Fatou**: these averages have finite limes inferior. -/
theorem ae_liminf (D : SideData 𝒢 𝒥 P W W₂ s s₂ A₀ G X X₂ M c v r) (k n : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᵐ ω ∂P, liminf (fun i => AP k n A₀ G W W₂ s s₂ c r η (dn i) ω) atTop < ⊤ := by
  have h := D.le1.trans D.le2
  have mA := (P1187.measurable_up (lft n)).comp (measurable_WA k n s D.mW D.mA)
  have mC := (P1187.measurable_up (lft n)).comp (measurable_WC k n s s₂ (D.mW.mono D.le1 le_rfl)
    D.mW₂ (D.le1 _ D.mA) D.mG)
  have mA' : Measurable[mΩ, hittingSigma] (up (lft n) ∘ WA k n A₀ W s) := mA.mono h le_rfl
  have mC' : Measurable[mΩ, hittingSigma] (up (lft n) ∘ WC k n A₀ G W W₂ s s₂) :=
    mC.mono D.le2 le_rfl
  have md := measurable_dif k n (D.mc.mono h le_rfl) D.mr
  have mw : ∀ ρ : ℝ, Measurable fun p : Ω × ℂ => (ball (lft n) (2 * ρ)).indicator
      (1 : ℂ → ℝ≥0∞) p.2 := fun ρ =>
    (measurable_one.indicator measurableSet_ball).comp measurable_snd
  have me : ∀ j, Measurable fun p : Ω × ℂ => errF (dn j) (dn_pos j) η 1
      ((up (lft n) ∘ WA k n A₀ W s) p.1) ((up (lft n) ∘ WC k n A₀ G W W₂ s s₂) p.1)
        (fun y => dif k n c r (p.1, y)) p.2 := fun j =>
    P1187.measurable_errF mA' (fun ω => P1187.up_rel _ _) mC' (fun ω => P1187.up_rel _ _) md
      (dn_pos j) η 1
  have hk : kap η 1 ≠ ⊤ := by
    unfold kap
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have mAP : ∀ i, Measurable (AP k n A₀ G W W₂ s s₂ c r η (dn i)) := fun i => by
    have h1 := (mw (dn i)).mul (Measurable.liminf me)
    exact Measurable.const_mul (h1.lintegral_prod_right') _
  set Q : ℝ≥0∞ := kap η 1 * ENNReal.ofReal (4 * Real.pi) with hQ
  have hb : ∀ i, ∫⁻ ω, AP k n A₀ G W W₂ s s₂ c r η (dn i) ω ∂P ≤ Q := fun i => by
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

/-- Where the loss is at most `η²` for small bumps, the error contains `|w|`. -/
theorem abs_le_err {S C : Set ℂ} {η : ℝ} {w : ℂ → ℝ} {y : ℂ}
    (h : ∀ᶠ j in atTop, Fr (2 * dn j) C y ∧ P25.rd (dn j) (dn_pos j) S C y ≤ η ^ 2) :
    ENNReal.ofReal |w y| ≤ errFL η 1 S C w y := by
  refine le_liminf_of_le (by isBoundedDefault) (h.mono fun j hj => ?_)
  unfold errF
  rw [indicator_of_mem (show y ∈ {y | Fr (2 * dn j) C y ∧
    P25.rd (dn j) (dn_pos j) S C y ≤ η ^ 2} from hj)]
  exact le_self_add

theorem zero_mem {W : S10.Wall} (hW : W.Valid) {s : Side} (a : ℂ) (h : pole ∈ W.side s) :
    (0 : ℂ) ∈ points (sid a W s) := by
  rw [sid, P206.points_side, mem_preimage, mv_side a hW]
  exact (zero_mem_iff a _).2 h

/-- **The bound near the pole** for the data of a side. -/
theorem side_bdd (D : SideData 𝒢 𝒥 P W W₂ s s₂ A₀ G X X₂ M c v r) :
    ∀ᵐ ω ∂P, ω ∈ G → pole ∈ (W ω).side s → pole ∈ (W₂ ω).side s₂ →
      ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v ω y| ≤ B := by
  have hs := ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun N : ℕ =>
    ae_liminf D k n (η := (N : ℝ) + 1) (by positivity)
  filter_upwards [hs, D.valid, D.valid₂, D.mean] with ω hs hv hv₂ hm hG hp hp₂
  have hW := hv (D.sub hG)
  obtain ⟨hh, -, hr⟩ := hm hG
  obtain ⟨k, n, hk⟩ := exists_index hW s
  set a : ℂ := rationalPoint k with ha
  set b : ℂ := lft n with hb
  set O : Window := sid a (W ω) s ⊓ sid a (W₂ ω) s₂ with hO
  have mt : Match a (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂) O :=
    (match_sid a hW s).inf (match_sid a (hv₂ hG) s₂)
  have eA : WA k n A₀ W s ω = sid a (W ω) s := ite_eq_left ⟨D.sub hG, hk⟩
  have eC : WC k n A₀ G W W₂ s s₂ ω = punct O := by rw [WC, ite_eq_left hG, eA]
  obtain ⟨q, hq, hqO⟩ := Metric.isOpen_iff.1 O.isOpen 0 ⟨zero_mem hW a hp, zero_mem (hv₂ hG) a hp₂⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (lossB n q)
  have hloss : lossB n q ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  set f : ℂ → ℝ := fun y => v ω (bk a (y - b)) - c ω with hf
  have hin : ∀ y ∈ ball b (q / 2) \ {b}, y - b ≠ 0 ∧ y - b ∈ points O := fun y hy => by
    refine ⟨sub_ne_zero.2 hy.2, hqO ?_⟩
    have := mem_ball_iff_norm.1 hy.1
    rw [mem_ball_zero_iff]; linarith
  have hharm : InnerProductSpace.HarmonicOnNhd f (ball b (q / 2) \ {b}) := by
    have h0 := LQGMetric.harmonicOnNhd_comp_holo (f := fun y => bk a (y - b))
      (sideWindow (W ω) s ⊓ sideWindow (W₂ ω) s₂).isOpen
      (isOpen_ball.sdiff isClosed_singleton : IsOpen (ball b (q / 2) \ {b})) hh
      (fun y hy => (((differentiableAt_id.sub_const b).inv (hin y hy).1).add_const
        a).differentiableWithinAt)
      fun y hy => (mt _ (hin y hy).1).1 (hin y hy).2
    exact fun y hy => (h0 y hy).sub (InnerProductSpace.harmonicAt_const _)
  have herr : ∀ y ∈ ball b (q / 2) \ {b}, ENNReal.ofReal |f y| ≤
      errFL ((N : ℝ) + 1) 1 (up b (WA k n A₀ W s ω)) (up b (WC k n A₀ G W W₂ s s₂ ω))
        (fun y => dif k n c r (ω, y)) y := fun y hy => by
    have e : f y = (fun y => dif k n c r (ω, y)) y := by
      simp only [hf, dif]
      rw [hr _ ((mt _ (hin y hy).1).1 (hin y hy).2)]
    rw [e, eA, eC]
    refine abs_le_err (w := fun y => dif k n c r (ω, y)) ?_
    have hyn : ‖y - b‖ < n := by
      have := hk (hin y hy).2.1
      simpa [dsk] using this
    have hyH : y ∈ H := by
      have h2 := (abs_lt.1 ((Complex.abs_im_le_norm (y - b)).trans_lt hyn)).1
      rw [hb, lft] at h2
      show 0 < y.im
      simp at h2; linarith
    have hyC : y ∈ H \ up b (punct O) := by
      rw [P1187.compl_up]; exact ⟨hyH, (hin y hy).2, (hin y hy).1⟩
    have hd := (tendsto_nhdsWithin_iff.1 dn_lim).1.eventually_lt_const (half_pos hq)
    filter_upwards [dn_lim.eventually (P25.eventually_Fr (P1187.up_rel b _).2 hyC), hd]
      with j h1 h2
    exact ⟨h1, (loss_le hk inf_le_left hq hqO (mem_ball_iff_norm.1 hy.1) (dn_pos j) h2
      h1).trans hloss⟩
  obtain ⟨K, hK0, hK⟩ := ENNReal.lt_iff_exists_real_btwn.1 (hs k n N)
  have hfr := frequently_lt_of_liminf_lt (by isBoundedDefault) hK.1
  have hd2 : ∀ᶠ i in atTop, 2 * dn i < q / 2 := by
    have := ((tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const (half_pos hq)
  obtain ⟨ρ, B, hρ, hB⟩ := bdd_near (K := K) (half_pos hq) hharm dn_pos
    (tendsto_nhdsWithin_iff.1 dn_lim).1 ((hfr.and_eventually hd2).mono fun i hi => by
      have hd := dn_pos i
      have hp : ENNReal.ofReal (dn i ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have h1 : ∫⁻ y in ball b (2 * dn i), ENNReal.ofReal |f y| ≤
          ∫⁻ y, (ball b (2 * dn i)).indicator 1 y * errFL ((N : ℝ) + 1) 1
            (up b (WA k n A₀ W s ω)) (up b (WC k n A₀ G W W₂ s s₂ ω))
              (fun y => dif k n c r (ω, y)) y := by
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
  refine ⟨‖a‖ + ρ⁻¹, B + |c ω|, fun z hz => ?_⟩
  have h1 : ρ⁻¹ < ‖z - a‖ := by
    have := norm_sub_norm_le z a
    linarith
  have h0 : 0 < ‖z - a‖ := (inv_pos.2 hρ).trans h1
  have h2 := hB ((z - a)⁻¹ + b) (by
      rw [add_sub_cancel_right, norm_inv]; exact inv_pos.2 h0) (by
      rw [add_sub_cancel_right, norm_inv]; exact inv_lt_of_inv_lt₀ hρ h1)
  simp only [hf, add_sub_cancel_right, bk_inv] at h2
  have h3 := abs_add_le (v ω z - c ω) (c ω)
  rw [sub_add_cancel] at h3
  linarith

end CriticalFK.P1249
