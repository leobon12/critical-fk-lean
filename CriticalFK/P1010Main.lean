import CriticalFK.P971Plan
import InteractingSLE.Spec.Supplement.GW2OlmDil
import IGBlueprint.Lib.N51_3FinPop

/-! Transitions between the Loewner charts of two targets on a common prefix:
the reciprocal coordinates differ by a positive affine map with controlled translation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P1010
open S05 P474 P971
open P112 (Marks)
open P106 (Gen drv dom)
open P114 (Ma)
open QuantumZipper (H fwdMap fwdHull)
open QuantumZipper.CA (realMobius)

variable {d e : MarkedD} {g h : Geometry}

/-- The Loewner coordinate of a point of the disk. -/
def crd (d : MarkedD) (g : Geometry) (u : ℝ) (q : ℂ) : ℂ := fwdMap (drv g) u (probe d q)

theorem probe_ma (hd : Marks d) {w : ℂ} (hw : w ∈ H) : probe d (Ma d w) = w :=
  P100.inverse_pt hd hw

theorem live (hd : Marks d) (hg : Gen g) {s : ℝ≥0} {q : ℂ} (hq : q ∈ targetComponent d g s) :
    probe d q ∈ dom g s ∧ Ma d (probe d q) = q := by
  rw [P114.target_ma hd hg] at hq
  obtain ⟨w, hw, rfl⟩ := hq
  rw [probe_ma hd hw.1]
  exact ⟨hw, rfl⟩

theorem target_open (hd : Marks d) (hg : Gen g) (s : ℝ≥0) : IsOpen (targetComponent d g s) :=
  (P103.comp_facts (P114.trk hg.tame s) (P112.target_spec hd hg.tame s).1).1

/-- The Loewner coordinate is a half-plane chart of the target component. -/
theorem crd_conf (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    SupercriticalConformalCovariance.IsConformalBijection (crd d g s)
      (targetComponent d g s) H := by
  have hd' : DifferentiableOn ℂ (Ma d) H := fun w hw =>
    (P114.ma_diff hd (le_of_lt hw)).differentiableWithinAt
  obtain ⟨i1, _, i3, _⟩ := P110.inv_facts QuantumZipper.isOpen_H hd' (P114.ma_bij hd)
  have hsub : targetComponent d g s ⊆ Metric.ball 0 1 := by
    rw [P114.target_ma hd hg]
    rintro _ ⟨w, hw, rfl⟩
    exact (P114.ma_bij hd).mapsTo hw.1
  have hpd : DifferentiableOn ℂ (probe d) (targetComponent d g s) := by
    refine (i1.mono hsub).congr fun q hq => ?_
    obtain ⟨h1, h2⟩ := live hd hg hq
    rw [← i3 _ h1.1, h2]
  have hpb : BijOn (probe d) (targetComponent d g s) (dom g s) := by
    refine ⟨fun q hq => (live hd hg hq).1, fun q hq q' hq' he => ?_, fun w hw => ?_⟩
    · rw [← (live hd hg hq).2, he, (live hd hg hq').2]
    · refine ⟨Ma d w, ?_, probe_ma hd hw.1⟩
      rw [P114.target_ma hd hg]; exact mem_image_of_mem _ hw
  exact ⟨(QuantumZipper.FwdHolo.differentiableOn_fwdMap hg.drv_cont s.coe_nonneg).comp hpd
    hpb.mapsTo, (P106.fwd_bij hg s).comp hpb⟩

/-- Points which die soon after `r` have a small coordinate at `r`. -/
theorem small (hd : Marks d) (hg : Gen g) (r : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ≥0, r < t → (t : ℝ) < r + η →
      ∀ q ∈ targetComponent d g r, q ∉ targetComponent d g t → ‖crd d g r q‖ < δ := by
  have hc : Continuous (fun u => drv g ((r : ℝ) + u) - drv g r) :=
    (hg.drv_cont.comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨η, hη, hs⟩ := IGBlueprint.Lib.N51_3Fin.hull_small hc (by simp) hδ
  refine ⟨η, hη, fun t hrt ht q hq hqt => ?_⟩
  have hrt' : (r : ℝ) < t := hrt
  obtain ⟨h1, h2⟩ := live hd hg hq
  have h3 : probe d q ∈ fwdHull (drv g) t := by
    by_contra hn
    exact hqt (h2 ▸ (P114.mem_dom_iff hd hg t h1.1).2 hn)
  have h4 : probe d q ∈ fwdHull (drv g) (r + (t - r)) \ fwdHull (drv g) r := by
    rw [add_sub_cancel]; exact ⟨h3, h1.2⟩
  rw [QuantumZipper.fwdHull_add_diff hg.drv_cont r.coe_nonneg (sub_nonneg.2 hrt'.le)] at h4
  exact hs _ (sub_pos.2 hrt') (by linarith) _ h4.2

/-- The target component strictly shrinks. -/
theorem shrink (hd : Marks d) (hg : Gen g) {r t : ℝ≥0} (hrt : r < t) :
    ∃ q ∈ targetComponent d g r, q ∉ targetComponent d g t := by
  have hrt' : (r : ℝ) < t := hrt
  have hne := InteractingSLE.fwdHull_ne_of_lt hg.drv_cont hg.drv_zero r.coe_nonneg hrt'
  obtain ⟨w, hw, hn⟩ : ∃ w ∈ fwdHull (drv g) t, w ∉ fwdHull (drv g) r := by
    by_contra hcon
    push Not at hcon
    exact hne (Subset.antisymm (InteractingSLE.fwdHull_mono' hrt'.le) hcon)
  exact ⟨Ma d w, (P114.mem_dom_iff hd hg r hw.1).2 hn,
    fun hk => (P114.mem_dom_iff hd hg t hw.1).1 hk hw⟩

variable {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}

/-- Before the end of the prefix there are points near the tip in both charts. -/
theorem tiny (hp : ClockPrefix d e g h s φ) (hg : Gen g) (hh : Gen h) {r : ℝ≥0} (hr : r < s)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ targetComponent d g r, ‖crd d g r q‖ < δ ∧ ‖crd e h (φ r) q‖ < δ := by
  obtain ⟨η, hη, h1⟩ := small hp.marks hg r hδ
  obtain ⟨θ, hθ, h2⟩ := small hp.marks' hh (φ r) hδ
  have hc : Tendsto φ (𝓝[>] r) (𝓝 (φ r)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact (hp.cont r ⟨zero_le, hr.le⟩).mono fun x hx => ⟨zero_le, hx.2.le⟩
  have hc' : Tendsto (fun t => (φ t : ℝ)) (𝓝[>] r) (𝓝 (φ r : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hc
  have hi : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] r) (𝓝 (r : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] r).NeBot := nhdsGT_neBot_of_exists_gt ⟨s, hr⟩
  have hI : ∀ᶠ t in 𝓝[>] r, t ∈ Ioo r s := Ioo_mem_nhdsGT hr
  obtain ⟨t, ⟨ht1, ht2⟩, ht3, ht4⟩ := (hI.and
    ((hi.eventually_lt_const (show (r : ℝ) < r + η by linarith)).and
      (hc'.eventually_lt_const (show (φ r : ℝ) < φ r + θ by linarith)))).exists
  obtain ⟨q, hq, hqt⟩ := shrink hp.marks hg ht1
  refine ⟨q, hq, h1 t ht1 ht3 q hq hqt, h2 (φ t) ?_ ht4 q ?_ ?_⟩
  · exact hp.mono ⟨zero_le, hr.le⟩ ⟨zero_le, ht2.le⟩ ht1
  · rwa [← hp.target r hr.le]
  · rwa [← hp.target t ht2.le]

/-- The transition of the reciprocal coordinates is positive affine. -/
theorem affine (hp : ClockPrefix d e g h s φ) (hg : Gen g) (hh : Gen h) {r : ℝ≥0} (hr : r < s) :
    ∃ a b : ℝ, 0 < a ∧ ∀ q ∈ targetComponent d g r,
      reciprocal e h (φ r) q = (a : ℂ) * reciprocal d g r q + (b : ℂ) := by
  have hψ := crd_conf hp.marks hg r
  have hχ := crd_conf hp.marks' hh (φ r)
  rw [← hp.target r hr.le] at hχ
  obtain ⟨A, B, E, F, hdet, hM⟩ := InteractingSLE.HChart.exists_realMobius
    (⟨_, hψ⟩ : InteractingSLE.HChart (targetComponent d g r))
    (target_open hp.marks hg r) ⟨_, hχ⟩
  have hM' : ∀ q ∈ targetComponent d g r,
      crd e h (φ r) q = realMobius A B E F (crd d g r q) := fun q hq => hM hq
  choose z hz hz1 hz2 using fun n : ℕ =>
    tiny hp hg hh hr (δ := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hB : B = 0 := by
    refine InteractingSLE.Theorem14.GW2Olm.realMobius_b_eq_zero_of_tendsto hdet
      (l := atTop) (w := fun n => crd d g r (z n))
      (Eventually.of_forall fun n => hψ.2.mapsTo (hz n))
      (squeeze_zero_norm (fun n => (hz1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat) ?_
    refine Tendsto.congr (fun n => hM' _ (hz n)) ?_
    exact squeeze_zero_norm (fun n => (hz2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  subst hB
  have hAF : 0 < A * F := by simpa using hdet
  have hA : A ≠ 0 := left_ne_zero_of_mul hAF.ne'
  refine ⟨F / A, E / A, ?_, fun q hq => ?_⟩
  · rw [show F / A = A * F / (A * A) by field_simp]
    exact div_pos hAF (mul_self_pos.2 hA)
  · have hw : crd d g r q ≠ 0 := fun h0 => by
      have := hψ.2.mapsTo hq
      rw [h0] at this
      exact lt_irrefl (0 : ℝ) this
    have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA
    change (crd e h (φ r) q)⁻¹ = (F / A : ℝ) * (crd d g r q)⁻¹ + (E / A : ℝ)
    rw [hM' q hq, realMobius]
    push_cast
    rw [add_zero, inv_div]
    field_simp
    ring

/-- The reciprocal coordinate of a surviving point has negative imaginary part. -/
theorem recip_im (hd : Marks d) (hg : Gen g) {r : ℝ≥0} {q : ℂ} (hq : q ∈ targetComponent d g r) :
    (reciprocal d g r q).im < 0 := by
  have h1 : 0 < (crd d g r q).im := (crd_conf hd hg r).2.mapsTo hq
  have h2 : crd d g r q ≠ 0 := fun h0 => by rw [h0] at h1; exact lt_irrefl (0 : ℝ) h1
  change ((crd d g r q)⁻¹).im < 0
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 h1) (Complex.normSq_pos.2 h2)

theorem target_anti (hd : Marks d) (hg : Gen g) {r t : ℝ≥0} (hrt : r ≤ t) :
    targetComponent d g t ⊆ targetComponent d g r := by
  rw [P114.target_ma hd hg, P114.target_ma hd hg]
  exact image_mono fun w hw =>
    ⟨hw.1, fun hn => hw.2 (InteractingSLE.fwdHull_mono' (NNReal.coe_le_coe.2 hrt) hn)⟩

/-- The reciprocal coordinate of a surviving point is continuous in time. -/
theorem recip_cont (hd : Marks d) (hg : Gen g) {t : ℝ≥0} {q : ℂ} (hq : q ∈ targetComponent d g t) :
    ContinuousOn (fun r : ℝ≥0 => reciprocal d g r q) (Icc 0 t) := by
  have h1 := QuantumZipper.FwdHolo.continuousOn_fwdMap_time hg.drv_cont t.coe_nonneg
    (live hd hg hq).1
  have h2 : ContinuousOn (fun r : ℝ≥0 => crd d g r q) (Icc 0 t) :=
    h1.comp NNReal.continuous_coe.continuousOn fun r hr => ⟨r.coe_nonneg, hr.2⟩
  refine h2.inv₀ fun r hr h0 => ?_
  have h3 : 0 < (crd d g r q).im :=
    (crd_conf hd hg r).2.mapsTo (target_anti hd hg hr.2 hq)
  rw [h0] at h3
  exact lt_irrefl (0 : ℝ) h3

theorem target_nonempty (hd : Marks d) (hg : Gen g) (t : ℝ≥0) :
    (targetComponent d g t).Nonempty := by
  obtain ⟨w, hw, _⟩ := P106.dom_comp hg t
  rw [P114.target_ma hd hg]
  exact ⟨_, mem_image_of_mem _ hw⟩

/-- **Chart transitions on a common prefix.** -/
theorem Gap1_of : CriticalFK.P971.Gap1 := by
  intro d e g h s φ hp _ hg hh
  obtain ⟨p, hs⟩ := target_nonempty hp.marks hg s
  have hs' : p ∈ targetComponent e h (φ s) := by rwa [← hp.target s le_rfl]
  have hφ : MapsTo φ (Icc 0 s) (Icc 0 (φ s)) := fun r hr =>
    ⟨zero_le, hp.mono.monotoneOn hr ⟨zero_le, le_rfl⟩ hr.2⟩
  have hX := recip_cont hp.marks hg hs
  have hY : ContinuousOn (fun r : ℝ≥0 => reciprocal e h (φ r) p) (Icc 0 s) :=
    (recip_cont hp.marks' hh hs').comp hp.cont hφ
  have hYi : ∀ r ∈ Icc 0 s, (reciprocal e h (φ r) p).im ≠ 0 := fun r hr =>
    (recip_im hp.marks' hh (target_anti hp.marks' hh (hφ hr).2 hs')).ne
  have hc : ContinuousOn (fun r : ℝ≥0 => (reciprocal e h (φ r) p).re *
      (reciprocal d g r p).im / (reciprocal e h (φ r) p).im - (reciprocal d g r p).re)
      (Icc 0 s) :=
    (((Complex.continuous_re.comp_continuousOn hY).mul
      (Complex.continuous_im.comp_continuousOn hX)).div
      (Complex.continuous_im.comp_continuousOn hY) hYi).sub
      (Complex.continuous_re.comp_continuousOn hX)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩), fun r hr => ?_⟩
  obtain ⟨a, b, ha, hab⟩ := affine hp hg hh hr
  refine ⟨a, b, ha, ?_, hab⟩
  have h1 := hC r ⟨zero_le, hr.le⟩
  have h2 := hab p (target_anti hp.marks hg hr.le hs)
  have h3 := (recip_im hp.marks hg (target_anti hp.marks hg hr.le hs)).ne
  rw [h2] at h1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero, Real.norm_eq_abs] at h1
  have h4 : (a * (reciprocal d g r p).re + b) * (reciprocal d g r p).im /
      (a * (reciprocal d g r p).im) - (reciprocal d g r p).re = b / a := by
    field_simp
    ring
  rw [h4, abs_div, abs_of_pos ha, div_le_iff₀ ha] at h1
  linarith

end CriticalFK.P1010
