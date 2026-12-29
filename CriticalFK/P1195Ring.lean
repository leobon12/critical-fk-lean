import CriticalFK.P1195Prof
import CriticalFK.P1194Trace

/-! P1195: the modes of all collars, for a field on an annulus below the unit circle, and the
profiles which a disc automorphism makes from a given smooth profile. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Real ContDiff
namespace CriticalFK.P1195
open S10 P205 P1194 P1168 IGBlueprint.Lib.N36_3 QuantumZipper LQGMetric IGBlueprint.QMarkov IGBlueprint.Lib.N79_1Cmn

/-- The annulus `r < |z| < 1`. -/
def ann (r : ℝ) : Window := ⟨{z | r < ‖z‖ ∧ ‖z‖ < 1}, (isOpen_lt continuous_const continuous_norm).inter
  (isOpen_lt continuous_norm continuous_const)⟩

theorem mem_ann {r : ℝ} {z : ℂ} : z ∈ points (ann r) ↔ r < ‖z‖ ∧ ‖z‖ < 1 := Iff.rfl

/-- The modes in the annulus. -/
def modeA (r : ℝ) (L k : ℕ) (q : Freq) (b : Bool) : Test (ann r) := asTest (ann r) (modeF L k q b)

/-- The collars go into the annulus. -/
theorem collar_ann {r : ℝ} (hr : r < 1) (L : ℕ) : ∀ᶠ k in atTop, collar L k ⊆ points (ann r) := by
  filter_upwards [deep (b := 2 * ((L : ℝ) + 1)) hr] with k hk z hz
  exact ⟨hk z hz.2, mem_ball_zero_iff.1 (collar_ball L k hz)⟩

theorem ann_test {r : ℝ} {L k : ℕ} (hk : collar L k ⊆ points (ann r)) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ z ∉ collar L k, f z = 0) : ⇑(asTest (ann r) f) = f := by
  have hs : tsupport f ⊆ collar L k :=
    closure_minimal (fun z h => by_contra fun h' => h (h0 z h')) (collar_compact L k).isClosed
  exact asTest_coe hf ((collar_compact L k).of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hk)

theorem modeA_coe {r : ℝ} {L k : ℕ} (hk : collar L k ⊆ points (ann r)) (q : Freq) (b : Bool) :
    ⇑(modeA r L k q b) = modeF L k q b :=
  ann_test hk (modeF_smooth L k q b) fun _ hz => modeF_off hz q b

/-- All modes of all collars are small, up to a power of the frequency. -/
def EvA (r : ℝ) (X : Fld (ann r)) : Prop :=
  ∀ L j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ (q : Freq) (b : Bool),
    |X (modeA r L k q b)| ≤ ((j : ℝ) + 1)⁻¹ * wt q ^ 3

theorem measurable_evA (r : ℝ) : MeasurableSet {X : Fld (ann r) | EvA r X} := by
  unfold EvA
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun L => MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun b => ?_
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_distOn_apply _)) measurable_const

/-- **All smooth profiles at once**, in the annulus. -/
theorem ring_limit {r : ℝ} (hr : r < 1) {X : Fld (ann r)} (hX : EvA r X) {L : ℕ}
    {H : (Fin 3 → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (hs : tsupport H ⊆ box)
    (hL : ∀ x, H x ≠ 0 → side L * x 0 ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1))
    {Φ : ℕ → Test (ann r)}
    (hΦ : ∀ᶠ k in atTop, ∀ z, Φ k z = (sleeveWidth k)⁻¹ * H (pos L k z)) :
    Tendsto (fun k => X (Φ k)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hser⟩ := box_series (F := fun x => (H x : ℂ)) (Complex.ofRealCLM.contDiff.comp hH)
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
    ((closure_mono (s := Function.support fun x => (H x : ℂ)) (t := Function.support H)
      fun x hx h => hx (by simp only [h, Complex.ofReal_zero])).trans hs)
  have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let tA : ℕ → Freq → Test (ann r) := fun k q =>
    (C q).re • modeA r L k q false - (C q).im • modeA r L k q true
  have htA {k : ℕ} (hk : collar L k ⊆ points (ann r)) (q : Freq) : ⇑(tA k q) = ⇑(term L k C q) := by
    funext z
    show (C q).re * modeA r L k q false z - (C q).im * modeA r L k q true z =
      (C q).re * modeD L k q false z - (C q).im * modeD L k q true z
    rw [modeA_coe hk, modeA_coe hk, modeD_coe, modeD_coe]
  have hfield (k : ℕ) (hkA : collar L k ⊆ points (ann r))
      (hk : ∀ z, Φ k z = (sleeveWidth k)⁻¹ * H (pos L k z)) :
      HasSum (fun q => X (tA k q)) (X (Φ k)) := by
    choose K hK using fun j => term_growth L k j
    refine hasSum_field X (tA k) (Φ k) (collar_compact L k) hkA (fun q z hz => ?_)
      (fun z => ?_) (fun j q => K j * (wt q ^ j * ‖C q‖)) (fun j => (hC j).mul_left _)
      (fun j q z => by rw [htA hkA]; exact hK j C q z)
    · rw [htA hkA, term_apply, amp_off hz, zero_mul]
    · have hx0 : side L * pos L k z 0 = depth k z := mul_div_cancel₀ _ (side_pos L).ne'
      simp only [htA hkA, term_apply]
      by_cases hz : z ∈ collar L k
      · have h1 := (Complex.hasSum_re (hser _ (pos_box hz))).mul_left (amp L k z)
        rw [h1.tsum_eq, hk z, Complex.ofReal_re]
        by_cases h0 : H (pos L k z) = 0
        · rw [h0, mul_zero, mul_zero]
        · have h2 := hL _ h0
          rw [hx0] at h2
          rw [amp, chi_one h2, mul_one]
      · have h0 : H (pos L k z) = 0 := by
          by_contra h0
          have h2 := hL _ h0
          rw [hx0] at h2
          exact hz ⟨(inv_anti₀ hLp (by linarith)).trans h2.1, by linarith [h2.2]⟩
        simp only [hk z, h0, mul_zero, amp_off hz, zero_mul, tsum_zero]
  have hS := (hC 3).mul_left 2
  set S := ∑' q, 2 * (wt q ^ 3 * ‖C q‖) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun q => by have := wt_pos q; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (S / ε)
  obtain ⟨N, hN⟩ := hX L j
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hΦ.and (collar_ann hr L))
  refine ⟨max N N', fun k hk => ?_⟩
  have hk' := hN' k ((le_max_right _ _).trans hk)
  rw [dist_zero_right, ← (hfield k hk'.2 hk'.1).tsum_eq]
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine (tsum_of_norm_bounded (hS.mul_left (((j : ℝ) + 1)⁻¹)).hasSum fun q => ?_).trans_lt ?_
  · have h5 : X (tA k q) = (C q).re * X (modeA r L k q false) -
        (C q).im * X (modeA r L k q true) := by
      show X ((C q).re • modeA r L k q false - (C q).im • modeA r L k q true) = _
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hb (b : Bool) := hN k ((le_max_left _ _).trans hk) q b
    rw [h5, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h6 := mul_le_mul (Complex.abs_re_le_norm (C q)) (hb false) (abs_nonneg _) (norm_nonneg _)
    have h7 := mul_le_mul (Complex.abs_im_le_norm (C q)) (hb true) (abs_nonneg _) (norm_nonneg _)
    linarith
  · rw [tsum_mul_left, ← hSdef, inv_mul_lt_iff₀ hj0]
    have := (div_lt_iff₀ hε).1 hj
    linarith

/-- The factor of a disc automorphism. -/
def fac (a z : ℂ) : ℝ := (1 - ‖a‖ ^ 2) / nu a z ^ 2

/-- **The profile in the chart which is moved by a disc automorphism.** -/
theorem mob_profile {l a : ℂ} (hl : ‖l‖ = 1) (ha : ‖a‖ < 1) {H : ℝ × ℂ → ℝ} (hH : Shape H)
    (hHs : ContDiff ℝ ∞ H) :
    ∃ (L : ℕ) (G : (Fin 3 → ℝ) → ℝ), ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ tsupport G ⊆ box ∧
      (∀ x, G x ≠ 0 → side L * x 0 ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1)) ∧
      ∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 →
        pr H k (l * diskMob a z) * ‖deriv (fun y => l * diskMob a y) z‖ ^ 2 =
          (sleeveWidth k)⁻¹ * G (pos L k z) := by
  obtain ⟨p, b, M, hp, hb, hM, hsup, -⟩ := hH.bounds
  let O : Set ℂ := {z | 1 - (starRingEnd ℂ) a * z ≠ 0 ∧ ‖z‖ < 2}
  have hO : IsOpen O := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  have hKO : closedBall (0 : ℂ) 1 ⊆ O := fun z hz => by
    have h1 := mem_closedBall_zero_iff.1 hz
    exact ⟨norm_pos_iff.1 (nu_pos ha h1), by linarith⟩
  obtain ⟨η, h2, h3, h4⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℂ) hO.isClosed_compl isClosed_closedBall
    (disjoint_left.2 fun z hz hz' => hz (hKO hz'))
  have hη : ContDiff ℝ ∞ η := η.contMDiff.contDiff
  have hsO : tsupport η ⊆ O := fun z hz => by
    by_contra hn
    exact notMem_tsupport_iff_eventuallyEq.2 (h2.filter_mono (nhds_le_nhdsSet hn)) hz
  have hcomp : IsCompact (tsupport η) := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    (isClosed_tsupport _) fun z hz => mem_closedBall_zero_iff.2 (hsO hz).2.le
  have h0a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hnu {z : ℂ} (hz : z ∈ O) : 0 < nu a z := norm_pos_iff.2 hz.1
  have hfp {z : ℂ} (hz : z ∈ O) : 0 < fac a z := div_pos h0a (pow_pos (hnu hz) 2)
  have hfs {z : ℂ} (hz : z ∈ O) : ContDiffAt ℝ ∞ (fac a) z := by
    have h5 : ContDiffAt ℝ ∞ (nu a) z :=
      (contDiffAt_norm ℝ hz.1).comp z (f := fun z : ℂ => 1 - (starRingEnd ℂ) a * z)
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
    exact contDiffAt_const.div (h5.pow 2) (pow_pos (hnu hz) 2).ne'
  have hms {z : ℂ} (hz : z ∈ O) : ContDiffAt ℝ ∞ (fun z => l * diskMob a z) z := by
    have e : (fun z => l * diskMob a z) =
        fun z : ℂ => l * ((z - a) * (1 - (starRingEnd ℂ) a * z)⁻¹) := by
      funext y
      rw [diskMob, div_eq_mul_inv]
    rw [e]
    exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv hz.1))
  have hgc : ContinuousOn (fac a) (tsupport η) := fun z hz =>
    (hfs (hsO hz)).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hgc
  obtain ⟨M₂, hM₂⟩ := hcomp.exists_bound_of_continuousOn
    (hgc.inv₀ fun z hz => (hfp (hsO hz)).ne')
  obtain ⟨L, hL⟩ := exists_nat_ge (max (M₁ / p) (b * M₂))
  have hL1 : M₁ / p ≤ L := (le_max_left _ _).trans hL
  have hL2 : b * M₂ ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let G : (Fin 3 → ℝ) → ℝ := fun x => η (pt3 L x) *
    (H (side L * x 0 * fac a (pt3 L x), l * diskMob a (pt3 L x)) * fac a (pt3 L x) ^ 2)
  have hne (x) (hx : G x ≠ 0) : pt3 L x ∈ tsupport η ∧
      side L * x 0 ∈ Icc (((L : ℝ) + 1)⁻¹) ((L : ℝ) + 1) := by
    have e1 : pt3 L x ∈ tsupport η :=
      subset_tsupport _ fun h => hx (by simp only [G, h, zero_mul])
    have e2 := hsup (side L * x 0 * fac a (pt3 L x), l * diskMob a (pt3 L x)) fun h =>
      hx (by simp only [G, h, zero_mul, mul_zero])
    have e3 := hfp (hsO e1)
    have e4 := hM₁ _ e1
    have e5 := hM₂ _ e1
    rw [Real.norm_of_nonneg e3.le] at e4
    rw [Pi.inv_apply, Real.norm_of_nonneg (inv_pos.2 e3).le] at e5
    simp only at e2
    set γ := fac a (pt3 L x)
    set s := side L * x 0
    have hs : 0 < s := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) e3.le
      linarith [e2.1]
    refine ⟨e1, ?_, ?_⟩
    · have h5 : p ≤ s * M₁ := e2.1.trans (mul_le_mul_of_nonneg_left e4 hs.le)
      have h6 : M₁ ≤ L * p := (div_le_iff₀ hp).1 hL1
      rw [inv_le_iff_one_le_mul₀ hL0]
      by_contra h7
      have h8 : s * M₁ ≤ s * (L * p) := mul_le_mul_of_nonneg_left h6 hs.le
      have h9 : p * 1 ≤ p * (s * L) := by nlinarith
      have h10 := le_of_mul_le_mul_left h9 hp
      nlinarith
    · have h5 : s = s * γ * γ⁻¹ := by field_simp
      rw [h5]
      have h6 : s * γ * γ⁻¹ ≤ b * γ⁻¹ := mul_le_mul_of_nonneg_right e2.2 (inv_pos.2 e3).le
      have h7 : b * γ⁻¹ ≤ b * M₂ := mul_le_mul_of_nonneg_left e5 hb.le
      linarith
  have hbd (x) (hx : G x ≠ 0) : x ∈ closedBall (0 : Fin 3 → ℝ) (1 / 4) := by
    obtain ⟨e1, e2⟩ := hne x hx
    have hS := side_pos L
    have hS8 := eight_le_side L
    have hn : ‖pt3 L x‖ ≤ 2 := (hsO e1).2.le
    have hre : (pt3 L x).re = side L * x 1 := by simp [pt3]
    have him : (pt3 L x).im = side L * x 2 := by simp [pt3]
    have key {y : ℝ} (hy : |side L * y| ≤ 2) : |y| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hS] at hy
      nlinarith [abs_nonneg y]
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · have h0 : 0 < side L * x 0 := lt_of_lt_of_le (by positivity) e2.1
      have h1 : |side L * x 0| ≤ (L : ℝ) + 1 := by rw [abs_of_pos h0]; exact e2.2
      rw [abs_mul, abs_of_pos hS] at h1
      have h7 : 8 * ((L : ℝ) + 1) * |x 0| ≤ (L : ℝ) + 1 := h1
      show |x 0| ≤ 1 / 4
      nlinarith [abs_nonneg (x 0)]
    · exact key (y := x 1) (by rw [← hre]; exact (Complex.abs_re_le_norm _).trans hn)
    · exact key (y := x 2) (by rw [← him]; exact (Complex.abs_im_le_norm _).trans hn)
  have hts : tsupport G ⊆ closedBall 0 (1 / 4) :=
    closure_minimal (fun x hx => hbd x hx) isClosed_closedBall
  refine ⟨L, G, contDiff_iff_contDiffAt.2 fun x => ?_,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans fun x hx i => ?_, fun x hx => (hne x hx).2, fun k z hz => ?_⟩
  · by_cases hx : pt3 L x ∈ tsupport η
    · have hg := hsO hx
      have hq := (pt3_smooth L).contDiffAt (x := x)
      have h0 : ContDiffAt ℝ ∞ (fun x : Fin 3 → ℝ => x 0) x := (contDiff_apply ℝ ℝ 0).contDiffAt
      have hf1 : ContDiffAt ℝ ∞ (fun x => fac a (pt3 L x)) x := (hfs hg).comp x hq
      have hm1 : ContDiffAt ℝ ∞ (fun x => l * diskMob a (pt3 L x)) x :=
        ContDiffAt.comp x (g := fun z => l * diskMob a z) (hms hg) hq
      exact (hη.contDiffAt.comp x hq).mul ((hHs.contDiffAt.comp x
        (((contDiffAt_const.mul h0).mul hf1).prodMk hm1)).mul (hf1.pow 2))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(pt3_smooth L).continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport η).isOpen_compl.mem_nhds hx)] with y hy
      simp only [G, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · have h := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx)
    rw [Real.norm_eq_abs] at h
    linarith
  · have hx0 : side L * pos L k z 0 = depth k z := mul_div_cancel₀ _ (side_pos L).ne'
    have hn := nu_pos ha hz.le
    have hη1 : η z = 1 := h3.self_of_nhdsSet z (mem_closedBall_zero_iff.2 hz.le)
    have hdep : depth k (l * diskMob a z) = depth k z * fac a z := by
      have h5 := nu_sq_sub a z
      unfold depth fac
      rw [norm_mob hl, div_pow]
      have h6 : 1 - rho a z ^ 2 / nu a z ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / nu a z ^ 2 := by
        rw [← h5]; field_simp
      rw [h6]; ring
    simp only [G, pt3_pos, hx0, hη1, one_mul]
    rw [norm_deriv_mob hl ha hz.le, pr, hdep]
    unfold fac
    ring

end CriticalFK.P1195
