import CriticalFK.P99Affine
import CriticalFK.P40ScaleCont
import CriticalFK.P100Cov
import CriticalFK.P88Fields
import CriticalFK.S11DefsExperiment
import MoT.S03S2AB

/-! P231: `S11.NoPointPart` does not see the chart: if a field has no part concentrated at a
point, its image under an automorphism of the disk has none at the image point. The cut-off
tests are only asymptotically dilations of one test, so Banach–Steinhaus is used
(`P99.tendsto_pair`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint MoT
open scoped NNReal ENNReal Classical Distributions
namespace CriticalFK.P231
open S11 MoT.Sk03
open S04 (DiskAut autMap)

abbrev Sm : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem asTest_of {U : Window} {f : ℂ → ℝ} (φ : Test U) (h : ∀ z, φ z = f z) : asTest U f = φ := by
  have h1 := Classical.epsilon_spec (p := fun φ : Test U => ∀ z, φ z = f z) ⟨φ, h⟩
  exact DFunLike.ext _ _ fun z => (h1 z).trans (h z).symm

theorem pts : points dWin = Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N21_1Pair.points_diskWin

/-- A holomorphic germ which does not vanish extends to a smooth function which keeps away
from zero. -/
theorem exists_germ {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (points dWin)) {z₀ : ℂ}
    (hz : z₀ ∈ points dWin) (h0 : q z₀ ≠ 0) : ∃ κ : ℂ → ℂ, ContDiff ℝ Sm κ ∧
      (∃ r > 0, ∀ v, ‖v‖ < r → z₀ + v ∈ points dWin ∧ κ v = q (z₀ + v)) ∧
      ∃ c > 0, ∀ v, c ≤ ‖κ v‖ := by
  have hO : IsOpen (points dWin) := dWin.isOpen
  have hn : 0 < ‖q z₀‖ := norm_pos_iff.2 h0
  have h1 : ∀ᶠ w in 𝓝 z₀, w ∈ points dWin ∧ ‖q w - q z₀‖ < ‖q z₀‖ / 2 := by
    have := (hq.differentiableAt (hO.mem_nhds hz)).continuousAt
    have h2 : ∀ᶠ w in 𝓝 z₀, ‖q w - q z₀‖ < ‖q z₀‖ / 2 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 this _ (half_pos hn)
    exact Filter.Eventually.and (hO.mem_nhds hz) h2
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hv : ∀ v : ℂ, ‖v‖ < R → z₀ + v ∈ Metric.ball z₀ R := fun v h => by
    simpa [dist_eq_norm] using h
  let η : ContDiffBump (0 : ℂ) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let κ : ℂ → ℂ := fun v => q z₀ + (η v : ℂ) * (q (z₀ + v) - q z₀)
  refine ⟨κ, ?_, ⟨R / 4, by positivity, fun v h => ⟨(hB _ (hv v (by linarith))).1, ?_⟩⟩,
    ‖q z₀‖ / 2, by positivity, fun v => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases h : ‖v‖ < R
    · have h3 : ContDiffAt ℝ Sm q (z₀ + v) := by
        have : ContDiffOn ℂ Sm q (points dWin) := hq.contDiffOn hO
        exact (this.contDiffAt (hO.mem_nhds (hB _ (hv v h)).1)).restrict_scalars ℝ
      have h4 : ContDiffAt ℝ Sm (fun v : ℂ => q (z₀ + v)) v :=
        ContDiffAt.comp v h3 (contDiffAt_const.add contDiffAt_id)
      exact contDiffAt_const.add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp v η.contDiff.contDiffAt).mul
          (h4.sub contDiffAt_const))
    · have h3 : ∀ᶠ w : ℂ in 𝓝 v, κ w = q z₀ := by
        have : ∀ᶠ w : ℂ in 𝓝 v, R / 2 < ‖w‖ :=
          continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
        filter_upwards [this] with w hw
        have : η w = 0 := η.zero_of_le_dist (by simpa [dist_eq_norm] using hw.le)
        simp [κ, this]
      exact (contDiffAt_const (c := q z₀)).congr_of_eventuallyEq h3
  · have : η v = 1 := η.one_of_mem_closedBall (by simpa [dist_eq_norm] using h.le)
    simp [κ, this]
  · have h3 : ‖(η v : ℂ) * (q (z₀ + v) - q z₀)‖ ≤ ‖q z₀‖ / 2 := by
      by_cases h : ‖v‖ < R
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg η.nonneg]
        calc _ ≤ 1 * ‖q (z₀ + v) - q z₀‖ := mul_le_mul_of_nonneg_right η.le_one (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact (hB _ (hv v h)).2.le
      · have : η v = 0 := η.zero_of_le_dist (by
          have : R / 2 ≤ ‖v‖ := by linarith
          simpa [dist_eq_norm] using this)
        rw [this, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    have h4 := norm_sub_le_norm_add (q z₀) ((η v : ℂ) * (q (z₀ + v) - q z₀))
    show _ ≤ ‖q z₀ + _‖
    linarith

/-! ### The field seen at scale ε near a point -/

/-- The window in which the dilated tests live. -/
def bigBall (R : ℝ) : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

def zoom (k : Fld dWin) (z₀ : ℂ) (R ε : ℝ) : Fld (bigBall R) :=
  (ε ^ 2) • pullAdd (bigBall R) (simil (ε : ℂ) z₀) (fun _ => 0) k

theorem zoom_apply (k : Fld dWin) {z₀ : ℂ} {R ε : ℝ} (hε : 0 < ε)
    (hm : ∀ u ∈ points (bigBall R), simil (ε : ℂ) z₀ u ∈ points dWin)
    (ζ : Test (bigBall R)) (θ : Test dWin)
    (h : ∀ w, θ w = ζ ((ε : ℂ)⁻¹ * (w - z₀))) : zoom k z₀ R ε ζ = k θ := by
  have h0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hc : Conf (simil (ε : ℂ) z₀) (bigBall R) dWin := S03S2A.simil_conf h0 z₀ hm
  have hp : Lib.N21_2Fin.IsPush (simil (ε : ℂ) z₀) (bigBall R) ζ ((ε ^ 2)⁻¹ • θ : Test dWin) := by
    refine ⟨fun y hy => ?_, fun u _ => ?_⟩
    · show (ε ^ 2)⁻¹ * θ y = 0
      have h1 : ζ ((ε : ℂ)⁻¹ * (y - z₀)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun ht => hy ⟨_, ζ.tsupport_subset ht, ?_⟩
        unfold simil; field_simp; ring
      rw [h, h1, mul_zero]
    · show (ε ^ 2)⁻¹ * θ _ * _ = _
      have e : (ε : ℂ)⁻¹ * (simil (ε : ℂ) z₀ u - z₀) = u := by unfold simil; field_simp; ring
      rw [h, e, (S03S2A.simil_deriv (ε : ℂ) z₀ u).deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      field_simp
  have h1 := hp.apply hc.diff hc.inj hc.maps (g := fun _ => 0) continuousOn_const k
  show ε ^ 2 * pullAdd _ _ _ k ζ = _
  rw [h1]
  simp only [zero_mul, integral_zero, add_zero, map_smul, smul_eq_mul]
  field_simp

theorem small_maps {z₀ : ℂ} (hz : z₀ ∈ points dWin) (R : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ u ∈ points (bigBall R), simil (ε : ℂ) z₀ u ∈ points dWin := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 dWin.isOpen z₀ hz
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (|R| + 1) < r := by
    have : Tendsto (fun ε : ℝ => ε * (|R| + 1)) (𝓝[>] 0) (𝓝 (0 * (|R| + 1))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hr)
  filter_upwards [h1, self_mem_nhdsWithin] with ε h2 (h3 : 0 < ε) u hu
  refine hB ?_
  have hu : ‖u‖ < R := by simpa [points, bigBall] using hu
  rw [Metric.mem_ball, dist_eq_norm]
  unfold simil
  rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]
  exact (mul_le_mul_of_nonneg_left (hu.le.trans ((le_abs_self R).trans (by linarith))) h3.le).trans_lt h2

/-- A test which is one near a point of the disk. -/
theorem exists_one {z₀ : ℂ} (hz : z₀ ∈ points dWin) :
    ∃ η : Test dWin, ∃ r > 0, ∀ w, ‖w - z₀‖ < r → η w = 1 := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 dWin.isOpen z₀ hz
  let η : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨⟨η, η.contDiff, η.hasCompactSupport, ?_⟩, r / 4, by positivity, fun w hw => ?_⟩
  · rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hB
  · exact η.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw.le)

theorem conv_zoom {k : Fld dWin} {z₀ : ℂ} (hz : z₀ ∈ points dWin) (h : NoPointPart k z₀) (R : ℝ)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) :
    P99.Conv (fun n => zoom k z₀ R (ε n)) 0 := by
  intro ζ
  obtain ⟨η, r, hr, h1⟩ := exists_one hz
  have h2 := (h η ζ ζ.contDiff ζ.hasCompactSupport).comp hε
  show Tendsto _ _ (𝓝 0)
  refine h2.congr' ?_
  have h3 : ∀ᶠ e : ℝ in 𝓝[>] 0, e * (|R| + 1) < r := by
    have : Tendsto (fun ε : ℝ => ε * (|R| + 1)) (𝓝[>] 0) (𝓝 (0 * (|R| + 1))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hr)
  filter_upwards [hε.eventually (small_maps hz R), hε.eventually h3,
    hε.eventually self_mem_nhdsWithin] with n h4 h5 (h6 : 0 < ε n)
  have hs : ContDiff ℝ Sm fun z : ℂ => ζ (((ε n)⁻¹ : ℝ) • (z - z₀)) * η z := by
    have a : ContDiff ℝ Sm fun z : ℂ => ((ε n)⁻¹ : ℝ) • (z - z₀) := by fun_prop
    exact (ζ.contDiff.comp a).mul η.contDiff
  let θ : Test dWin := ⟨_, hs, η.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right).trans η.tsupport_subset⟩
  have h7 : ∀ w, θ w = ζ ((((ε n : ℝ) : ℂ))⁻¹ * (w - z₀)) := fun w => by
    show ζ (((ε n)⁻¹ : ℝ) • (w - z₀)) * η w = _
    rw [Complex.real_smul, Complex.ofReal_inv]
    by_cases hw : ‖w - z₀‖ < r
    · rw [h1 w hw, mul_one]
    · have : ζ ((((ε n : ℝ) : ℂ))⁻¹ * (w - z₀)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun ht => hw ?_
        have h8 : ‖(((ε n : ℝ) : ℂ))⁻¹ * (w - z₀)‖ < R := by
          simpa [points, bigBall] using ζ.tsupport_subset ht
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h6,
          inv_mul_lt_iff₀ h6] at h8
        refine h8.trans (lt_of_le_of_lt ?_ h5)
        exact mul_le_mul_of_nonneg_left ((le_abs_self R).trans (by linarith)) h6.le
      rw [this, zero_mul]
  show k (asTest dWin _) = zoom k z₀ R (ε n) ζ
  rw [zoom_apply k h6 h4 ζ θ h7]
  exact congrArg k (asTest_of θ fun _ => rfl)

/-! ### The change of chart -/

theorem exists_factor (A : DiskAut) {z₁ : ℂ} (hz : z₁ ∈ points dWin) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (points dWin) ∧ q (autMap A z₁) ≠ 0 ∧
      ∀ w, (w - autMap A z₁) * q w = autMap (P88.autI A) w - z₁ := by
  have hB := P88.conf_aut (P88.autI A)
  have h0 : autMap A z₁ ∈ points dWin := (P88.conf_aut A).maps hz
  have e : autMap (P88.autI A) (autMap A z₁) = z₁ := P100.aut_left A (P88.mem_disk.1 hz).le
  refine ⟨dslope (autMap (P88.autI A)) (autMap A z₁),
    (Complex.differentiableOn_dslope (dWin.isOpen.mem_nhds h0)).2 hB.diff, ?_, fun w => ?_⟩
  · rw [dslope_same]
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hB.diff hB.inj h0
  · have := sub_smul_dslope (autMap (P88.autI A)) (autMap A z₁) w
    rw [e] at this; exact this

/-- The cut-off test. -/
theorem exists_cut (φ : Test dWin) {χ : ℂ → ℝ} (hχ : smooth χ) (z₁ : ℂ) (ε : ℝ) :
    ∃ θ : Test dWin, ∀ z, θ z = χ ((ε⁻¹ : ℝ) • (z - z₁)) * φ z := by
  have a : ContDiff ℝ Sm fun z : ℂ => (ε⁻¹ : ℝ) • (z - z₁) := by fun_prop
  exact ⟨⟨_, (ContDiff.comp hχ a).mul φ.contDiff, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right).trans φ.tsupport_subset⟩, fun _ => rfl⟩

theorem tendsto_push (A : DiskAut) {k : Fld dWin} {z₁ : ℂ} (hz : z₁ ∈ points dWin)
    (h : NoPointPart k (autMap A z₁)) (ψ : Test dWin) {χ : ℂ → ℝ} (hχ : smooth χ)
    (hc : HasCompactSupport χ) {Θ : ℝ → Test dWin}
    (hΘ : ∀ ε, ∀ w, Θ ε w = χ ((ε⁻¹ : ℝ) • (autMap (P88.autI A) w - z₁)) * ψ w) :
    Tendsto (fun ε => k (Θ ε)) (𝓝[>] 0) (𝓝 0) := by
  set z₀ := autMap A z₁ with hz₀
  have h0 : z₀ ∈ points dWin := (P88.conf_aut A).maps hz
  obtain ⟨q, hq, hq0, hqe⟩ := exists_factor A hz
  obtain ⟨κ, hκ, ⟨r, hr, hκr⟩, c, hcp, hκc⟩ := exists_germ hq h0 hq0
  obtain ⟨R, hRp, hR⟩ : ∃ R > 0, ∀ u, R ≤ ‖u‖ → χ u = 0 := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
    refine ⟨max R 1, by positivity, fun u hu => image_eq_zero_of_notMem_tsupport fun ht => ?_⟩
    have := mem_ball_zero_iff.1 (hR ht)
    exact absurd ((le_max_left R 1).trans hu) (not_le.2 this)
  -- the jointly smooth family
  let F : ℝ → ℂ → ℝ := fun ε u => χ (u * κ ((ε : ℂ) * u)) * ψ (z₀ + (ε : ℂ) * u)
  have hF : ContDiff ℝ Sm (Function.uncurry F) := by
    have a1 : ContDiff ℝ Sm fun p : ℝ × ℂ => (p.1 : ℂ) * p.2 :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
    exact (ContDiff.comp hχ (contDiff_snd.mul (hκ.comp a1))).mul
      (ψ.contDiff.comp (contDiff_const.add a1))
  let K : Compacts ℂ := ⟨Metric.closedBall 0 (R / c), isCompact_closedBall _ _⟩
  have hs : ∀ x : ℝ, ContDiff ℝ Sm (F x) := fun x => hF.comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ x : ℝ, ∀ y ∉ (K : Set ℂ), F x y = 0 := by
    intro x y hy
    have hy : R / c < ‖y‖ := by simpa [K] using hy
    show χ _ * _ = 0
    rw [hR, zero_mul]
    rw [norm_mul]
    calc R = R / c * c := by field_simp
      _ ≤ _ := mul_le_mul hy.le (hκc _) hcp.le (norm_nonneg _)
  have hG := LQGMetric.continuous_testFamK K F hs hK fun i =>
    P40.Scale.continuous_iteratedFDeriv_snd_gen hF i
  have hKU : (K : Set ℂ) ⊆ points (bigBall (R / c + 1)) := fun u hu => by
    have hu : ‖u‖ ≤ R / c := by simpa [K] using hu
    simpa [points, bigBall] using lt_of_le_of_lt hu (lt_add_one _)
  -- the pushed test is a member of the family
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ z, ‖z - z₁‖ < δ → ‖autMap A z - z₀‖ < r := by
    have h1 := ((P88.conf_aut A).diff.differentiableAt (dWin.isOpen.mem_nhds hz)).continuousAt
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 r hr
    exact ⟨δ, hδ, fun z h3 => by simpa [dist_eq_norm] using h2 (by simpa [dist_eq_norm] using h3)⟩
  have hfam : ∀ ε : ℝ, 0 < ε → ε * R < r * c → ε * R < δ → ∀ w,
      Θ ε w = F ε ((ε : ℂ)⁻¹ * (w - z₀)) := by
    intro ε hε h1 h2 w
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have e : (ε : ℂ) * ((ε : ℂ)⁻¹ * (w - z₀)) = w - z₀ := by field_simp
    rw [hΘ]
    show _ = χ (_ * κ ((ε : ℂ) * _)) * ψ (z₀ + (ε : ℂ) * _)
    rw [e, add_sub_cancel]
    by_cases hw : w ∈ points dWin
    swap
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hw (ψ.tsupport_subset ht), mul_zero, mul_zero]
    congr 1
    by_cases hd : ‖w - z₀‖ < r
    · have := (hκr _ hd).2
      rw [add_sub_cancel] at this
      rw [this, mul_assoc, hqe, Complex.real_smul, Complex.ofReal_inv]
    · rw [not_lt] at hd
      rw [hR, hR]
      · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, mul_assoc,
          le_inv_mul_iff₀ hε]
        exact h1.le.trans (mul_le_mul hd (hκc _) hcp.le (norm_nonneg _))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε), le_inv_mul_iff₀ hε]
        refine h2.le.trans (not_lt.1 fun h3 => ?_)
        have := hδr _ h3
        rw [P100.aut_right A (P88.mem_disk.1 hw).le] at this
        exact absurd this (not_lt.2 hd)
  -- Banach–Steinhaus along sequences
  refine tendsto_of_seq_tendsto fun ε hε => ?_
  have h1 := P99.tendsto_pair hKU (conv_zoom h0 h (R / c + 1) hε)
    ((hG.tendsto 0).comp (tendsto_nhdsWithin_iff.1 hε).1)
  refine Tendsto.congr' ?_ h1
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ e : ℝ in 𝓝[>] 0, e * a < b := fun a b hb => by
    have : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝 (0 * a)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds hb)
  filter_upwards [hε.eventually (small_maps h0 (R / c + 1)), hε.eventually (small R _ (mul_pos hr hcp)),
    hε.eventually (small R _ hδ), hε.eventually self_mem_nhdsWithin] with n h4 h5 h6 (h7 : 0 < ε n)
  exact zoom_apply k h7 h4 _ (Θ (ε n)) (hfam _ h7 h5 h6)

/-- **No part at a point, in another chart.** -/
theorem noPoint_move (A : DiskAut) {k : Fld dWin} {z₁ : ℂ} (hz : z₁ ∈ points dWin)
    (h : NoPointPart k (autMap A z₁)) {a : ℂ → ℝ} (ha : ContinuousOn a (points dWin)) :
    NoPointPart (pullAdd dWin (autMap A) a k) z₁ := by
  intro φ χ hχ hc
  have hA := P88.conf_aut A
  choose θ hθ using fun ε : ℝ => exists_cut φ hχ z₁ ε
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hA.diff hA.inj hA.maps φ
  choose Θ hΘ hΘs using fun ε => Lib.N21_2Fin.exists_push hA.diff hA.inj hA.maps (θ ε)
  have hv : ∀ ε w, Θ ε w = χ ((ε⁻¹ : ℝ) • (autMap (P88.autI A) w - z₁)) * ψ w := by
    intro ε w
    by_cases hw : w ∈ points dWin
    · set z := autMap (P88.autI A) w with hzz
      have hz' : z ∈ points dWin := (P88.conf_aut _).maps hw
      have e : autMap A z = w := P100.aut_right A (P88.mem_disk.1 hw).le
      have hd : ‖deriv (autMap A) z‖ ^ 2 ≠ 0 := by
        have := QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hA.diff hA.inj hz'
        positivity
      have h1 := (hΘ ε).val z hz'
      have h2 := hψ.val z hz'
      rw [e] at h1 h2
      refine mul_right_cancel₀ hd ?_
      rw [h1, hθ, mul_assoc, h2]
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hw ((Θ ε).tsupport_subset ht),
        image_eq_zero_of_notMem_tsupport fun ht => hw (ψ.tsupport_subset ht), mul_zero]
  have h1 := tendsto_push A hz h ψ hχ hc hv
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hc
  have h2 : Tendsto (fun ε : ℝ => ∫ z, a z * θ ε z) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    have hi : Integrable fun z => a z * φ z :=
      Lib.N21_2Fin.integrable_mul_test ha φ
    refine tendsto_integral_filter_of_dominated_convergence (fun z => M * ‖a z * φ z‖) ?_ ?_
      (hi.norm.const_mul M) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact (Lib.N21_2Fin.integrable_mul_test ha (θ ε)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ae_of_all _ fun z => ?_
      rw [hθ, mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · have h3 : ∀ᵐ z : ℂ, z ≠ z₁ := by
        refine measure_eq_zero_iff_ae_notMem.1 (measure_singleton z₁)
      filter_upwards [h3] with z hz3
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
      have hp : 0 < ‖z - z₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hz3)
      have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * R < ‖z - z₁‖ := by
        have : Tendsto (fun ε : ℝ => ε * R) (𝓝[>] 0) (𝓝 (0 * R)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
        rw [zero_mul] at this
        exact this.eventually (gt_mem_nhds hp)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h4, self_mem_nhdsWithin] with ε h5 (h6 : 0 < ε)
      have h8 : χ ((ε⁻¹ : ℝ) • (z - z₁)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun ht => ?_
        have h7 := mem_ball_zero_iff.1 (hR ht)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h6), inv_mul_lt_iff₀ h6] at h7
        exact lt_asymm h5 h7
      rw [hθ, h8, zero_mul, mul_zero]
  rw [integral_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun ε => ?_
  rw [asTest_of (θ ε) (hθ ε)]
  exact ((hΘ ε).apply hA.diff hA.inj hA.maps ha k).symm

end CriticalFK.P231
