import CriticalFK.P144Lamination
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The minimum classes of an excursion fill the round disk (p. 58, "All points of
the prime disk already belong to the union of hulls"), and the hull relation is closed. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P144.Lam

variable {e : ℝ → ℝ} {L : ℝ}

theorem compact_lk (he : Exc e L) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L ∧ Lk e p.1 p.2} := by
  let E : ℝ → ℝ := IccExtend he.pos.le ((Icc 0 L).domRestrict e)
  have hE : Continuous E := (continuousOn_iff_continuous_domRestrict.mp he.cont).Icc_extend'
  have hEe : ∀ r ∈ Icc 0 L, E r = e r := fun r hr => by simp [E, IccExtend_of_mem _ _ hr]
  have hmem : ∀ u w : ℝ, u ∈ Icc 0 L → w ∈ Icc 0 L → ∀ r ∈ Icc (min u w) (max u w), r ∈ Icc 0 L :=
    fun u w hu hw r hr => ⟨(le_min hu.1 hw.1).trans hr.1, hr.2.trans (max_le hu.2 hw.2)⟩
  have hs : {p : ℝ × ℝ | p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L ∧ Lk e p.1 p.2} =
      (Icc 0 L ×ˢ Icc 0 L) ∩ ({p | E p.1 = E p.2} ∩
        ⋂ t ∈ Icc (0 : ℝ) 1, {p | E p.1 ≤ E (AffineMap.lineMap p.1 p.2 t)}) := by
    ext ⟨u, w⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter, Lk]
    constructor
    · rintro ⟨hu, hw, h1, h2⟩
      refine ⟨⟨hu, hw⟩, by rw [hEe u hu, hEe w hw]; exact h1, fun t ht => ?_⟩
      have hr : AffineMap.lineMap u w t ∈ Icc (min u w) (max u w) := by
        have : AffineMap.lineMap u w t ∈ segment ℝ u w := by
          rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩
        rwa [segment_eq_uIcc] at this
      rw [hEe u hu, hEe _ (hmem u w hu hw _ hr)]
      exact h2 _ hr
    · rintro ⟨⟨hu, hw⟩, h1, h2⟩
      refine ⟨hu, hw, by rw [← hEe u hu, ← hEe w hw]; exact h1, fun r hr => ?_⟩
      have : r ∈ segment ℝ u w := by rw [segment_eq_uIcc]; exact hr
      rw [segment_eq_image_lineMap] at this
      obtain ⟨t, ht, rfl⟩ := this
      rw [← hEe u hu, ← hEe _ (hmem u w hu hw _ hr)]
      exact h2 t ht
  rw [hs]
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  apply (isClosed_eq (by fun_prop) (by fun_prop)).inter
  refine isClosed_biInter fun t _ => isClosed_le (by fun_prop) ?_
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

/-- The relation "in the hull of the class of". -/
theorem closed_hull (he : Exc e L) :
    IsClosed {p : ℂ × ℝ | p.2 ∈ Icc 0 L ∧ p.1 ∈ hull e L p.2} := by
  have h := closed_hull_relation (continuous_pt (L := L)) (compact_lk he)
  convert (isClosed_Icc.preimage (continuous_snd (X := ℂ) (Y := ℝ))).inter h using 1
  ext ⟨z, u⟩
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, hull, lab]
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨hu, by simpa only [hu, true_and] using h⟩
  · rintro ⟨hu, h⟩
    exact ⟨hu, by simpa only [hu, true_and] using h⟩

theorem compact_class_hull (he : Exc e L) {u : ℝ} (hu : u ∈ Icc 0 L) :
    IsCompact (hull e L u) := by
  apply (Metric.isCompact_of_isClosed_isBounded _
    (Metric.isBounded_closedBall.subset (hull_subset u)))
  have := (closed_hull he).preimage (f := fun z : ℂ => (z, u)) (by fun_prop)
  convert this using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, hu, true_and]

theorem chord {p q : ℝ} (hq : 0 ≤ Real.sin q) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : Real.cos p * z.re + Real.sin p * z.im = Real.cos q) :
    z ∈ segment ℝ (Complex.exp ((p - q : ℝ) * Complex.I))
      (Complex.exp ((p + q : ℝ) * Complex.I)) := by
  set y := -Real.sin p * z.re + Real.cos p * z.im with hy
  have hp := Real.sin_sq_add_cos_sq p
  have hq2 := Real.sin_sq_add_cos_sq q
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h1
    nlinarith [norm_nonneg z]
  have hy2 : y ^ 2 + Real.cos q ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← h, hy]
    linear_combination (z.re ^ 2 + z.im ^ 2) * hp
  have hyq : |y| ≤ Real.sin q := abs_le_of_sq_le_sq (by nlinarith) hq
  have hre : z.re = Real.cos p * Real.cos q - Real.sin p * y := by
    rw [← h, hy]; linear_combination (-z.re) * hp
  have him : z.im = Real.sin p * Real.cos q + Real.cos p * y := by
    rw [← h, hy]; linear_combination (-z.im) * hp
  obtain ⟨hy1, hy3⟩ := abs_le.mp hyq
  have ht : ∃ t ∈ Icc (0 : ℝ) 1, y = (2 * t - 1) * Real.sin q := by
    rcases hq.eq_or_lt with h0 | h0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [← h0] at hy1 hy3 ⊢; linarith⟩
    · refine ⟨(y / Real.sin q + 1) / 2, ⟨?_, ?_⟩, by field_simp; ring⟩
      · have : -1 ≤ y / Real.sin q := by rw [le_div_iff₀ h0]; linarith
        linarith
      · have : y / Real.sin q ≤ 1 := by rw [div_le_one h0]; exact hy3
        linarith
  obtain ⟨t, ht, hyt⟩ := ht
  refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_sub, Real.cos_add]
    rw [hre, hyt]; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_sub, Real.sin_add]
    rw [him, hyt]; ring

/-- Polar form of a linear functional, with a phase near a given angle. -/
theorem polar_functional (g : ℂ →L[ℝ] ℝ) (x : ℝ) :
    ∃ R p : ℝ, 0 ≤ R ∧ |x - p| ≤ Real.pi ∧
      ∀ z : ℂ, g z = R * (Real.cos p * z.re + Real.sin p * z.im) := by
  let c : ℂ := ⟨g 1, g Complex.I⟩
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x - c.arg) (-Real.pi)
  refine ⟨‖c‖, c.arg + k * (2 * Real.pi), norm_nonneg _, ?_, ?_⟩
  · rw [zsmul_eq_mul] at hk
    exact abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  · intro z
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have h1 : ‖c‖ * Real.cos c.arg = g 1 := Complex.norm_mul_cos_arg c
    have h2 : ‖c‖ * Real.sin c.arg = g Complex.I := Complex.norm_mul_sin_arg c
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul, ← h1, ← h2]
    simp only [smul_eq_mul]
    ring

theorem mem_hull_circle (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z ∈ convexHull ℝ (pt L '' Icc 0 L) := by
  have h : z ∈ convexHull ℝ (Metric.sphere (0 : ℂ) 1) := by
    rw [convexHull_sphere_eq_closedBall (0 : ℂ) zero_le_one]
    simpa using hz
  refine convexHull_mono ?_ h
  intro w hw
  have hn : ‖w‖ = 1 := by simpa using hw
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos w.arg 0
  rw [zsmul_eq_mul, zero_add] at hk
  have hpi := Real.pi_pos
  refine ⟨(w.arg - k * (2 * Real.pi)) * L / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · have := hk.1; positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith [hk.2]
  · have he : 2 * Real.pi * ((w.arg - k * (2 * Real.pi)) * L / (2 * Real.pi)) / L =
        w.arg - k * (2 * Real.pi) := by field_simp
    rw [pt, he]
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hn, Complex.ofReal_one, one_mul] at h1
    refine Eq.trans ?_ h1
    push_cast
    rw [sub_mul, Complex.exp_sub]
    have : (k * (2 * Real.pi) * Complex.I : ℂ) = k * (2 * Real.pi * Complex.I) := by ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Every point of the closed disk lies in the hull of a class. -/
theorem cover (he : Exc e L) {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ u ∈ Icc 0 L, z ∈ hull e L u := by
  let P : Set (ℝ × ℝ) := {p | (p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L ∧ Lk e p.1 p.2) ∧ p.1 ≤ p.2 ∧
    z ∈ convexHull ℝ (pt L '' Icc p.1 p.2)}
  have hP : IsCompact P := by
    have hR : IsCompact {q : (ℝ × ℝ) × ℝ | (q.1.1 ∈ Icc 0 L ∧ q.1.2 ∈ Icc 0 L) ∧
        q.1.1 ≤ q.2 ∧ q.2 ≤ q.1.2} := by
      apply ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc (a := 0) (b := L))
        ).of_isClosed_subset
      · exact ((isClosed_Icc.preimage continuous_fst.fst).inter
          (isClosed_Icc.preimage continuous_fst.snd)).inter
          ((isClosed_le continuous_fst.fst continuous_snd).inter
            (isClosed_le continuous_snd continuous_fst.snd))
      · rintro q ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨h1, h2⟩, h1.1.trans h3, h4.trans h2.2⟩
    have hc := (closed_hull_relation (continuous_pt (L := L)) hR).preimage
      (f := fun p : ℝ × ℝ => (z, p)) (by fun_prop)
    have hP' : P = {p : ℝ × ℝ | p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L ∧ Lk e p.1 p.2} ∩
        ({p | p.1 ≤ p.2} ∩ (fun p : ℝ × ℝ => (z, p)) ⁻¹' {p : ℂ × (ℝ × ℝ) | p.1 ∈ convexHull ℝ
          (pt L '' {w | (p.2, w) ∈ {q : (ℝ × ℝ) × ℝ | (q.1.1 ∈ Icc 0 L ∧ q.1.2 ∈ Icc 0 L) ∧
        q.1.1 ≤ q.2 ∧ q.2 ≤ q.1.2}})}) := by
      ext p
      simp only [P, mem_inter_iff, mem_ofPred_eq, mem_preimage]
      refine and_congr_right fun h => and_congr_right fun _ => ?_
      have : {w | (p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L) ∧ p.1 ≤ w ∧ w ≤ p.2} = Icc p.1 p.2 := by
        ext w; simp only [mem_ofPred_eq, h.1, h.2.1, and_self, true_and, mem_Icc]
      rw [this]
    rw [hP']
    exact (compact_lk he).inter_right ((isClosed_le (by fun_prop) (by fun_prop)).inter hc)
  have hne : P.Nonempty := by
    refine ⟨(0, L), ⟨⟨le_rfl, he.pos.le⟩, ⟨he.pos.le, le_rfl⟩, ?_⟩, he.pos.le,
      mem_hull_circle he.pos hz⟩
    exact lk_of_le he.pos.le (by rw [he.zero, he.last]) fun r hr => by
      rw [he.zero]; exact he.nonneg r hr
  obtain ⟨⟨s, t⟩, ⟨⟨hs, ht, hst⟩, hle, hzh⟩, hmin⟩ := hP.exists_isMinOn hne
    (f := fun p : ℝ × ℝ => p.2 - p.1) (by fun_prop)
  dsimp only at hs ht hst hle hzh
  refine ⟨s, hs, ?_⟩
  by_contra hn
  obtain ⟨g, α, hg, hα⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (compact_class_hull he hs).isClosed hn
  have hlow : ∀ r ∈ Icc s t, e s ≤ e r := fun r hr =>
    hst.2 r (by rwa [min_eq_left hle, max_eq_right hle])
  have hclass : ∀ r ∈ Icc s t, e r = e s → g (pt L r) < α := by
    intro r hr h
    apply hg _ (subset_convexHull ℝ _ ⟨r, ⟨⟨hs.1.trans hr.1, hr.2.trans ht.2⟩, ?_⟩, rfl⟩)
    exact lk_of_le hr.1 h.symm fun q hq => hlow q ⟨hq.1, hq.2.trans hr.2⟩
  obtain ⟨w, hw, hgw⟩ : ∃ w ∈ Icc s t, g z ≤ g (pt L w) := by
    by_contra hc
    push Not at hc
    have : convexHull ℝ (pt L '' Icc s t) ⊆ {y | g y < g z} := by
      apply convexHull_min _ (convex_halfSpace_lt g.toLinearMap.isLinear _)
      rintro _ ⟨r, hr, rfl⟩
      exact hc r hr
    exact lt_irrefl (g z) (show g z < g z from this hzh)
  obtain ⟨R, p, hR, hp, hgp⟩ := polar_functional g (2 * Real.pi * w / L)
  have hgpt : ∀ r, g (pt L r) = R * Real.cos (2 * Real.pi * r / L - p) := fun r => by
    rw [hgp, ← fn_pt, fn_apply]
  have hgs := hclass s ⟨le_rfl, hle⟩ rfl
  have hgt := hclass t ⟨hle, le_rfl⟩ hst.1.symm
  have hR0 : 0 < R := by
    rcases hR.eq_or_lt with h | h
    · rw [hgpt, ← h] at hgs
      rw [hgp, ← h] at hα
      linarith
    · exact h
  set b := Real.cos p * z.re + Real.sin p * z.im with hb
  have hb1 : |b| ≤ 1 := by
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h1
    have hp2 := Real.sin_sq_add_cos_sq p
    have : b ^ 2 ≤ 1 ^ 2 := by
      have : b ^ 2 + (Real.cos p * z.im - Real.sin p * z.re) ^ 2 = z.re * z.re + z.im * z.im := by
        rw [hb]; linear_combination (z.re ^ 2 + z.im ^ 2) * hp2
      nlinarith [norm_nonneg z, sq_nonneg (Real.cos p * z.im - Real.sin p * z.re)]
    exact abs_le_of_sq_le_sq this zero_le_one
  set q := Real.arccos b with hq
  have hcq : Real.cos q = b := Real.cos_arccos (abs_le.mp hb1).1 (abs_le.mp hb1).2
  have hq0 : 0 ≤ q := Real.arccos_nonneg b
  have hqpi : q ≤ Real.pi := Real.arccos_le_pi b
  have hgz : g z = R * b := hgp z
  have hpi := Real.pi_pos
  have hL := he.pos
  have hin : ∀ r, |2 * Real.pi * r / L - p| ≤ q → g z ≤ g (pt L r) := by
    intro r hr
    rw [hgz, hgpt, ← hcq, ← Real.cos_abs (2 * Real.pi * r / L - p)]
    exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hqpi hr)
      hR0.le
  have hwq : |2 * Real.pi * w / L - p| ≤ q := by
    by_contra hh
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi hq0 hp (not_le.mp hh)
    rw [Real.cos_abs, hcq] at h1
    rw [hgz, hgpt] at hgw
    nlinarith
  let l := (p - q) * L / (2 * Real.pi)
  let m := (p + q) * L / (2 * Real.pi)
  have hl : 2 * Real.pi * l / L = p - q := by simp only [l]; field_simp
  have hm : 2 * Real.pi * m / L = p + q := by simp only [m]; field_simp
  have hmono : ∀ x y : ℝ, 2 * Real.pi * x / L ≤ 2 * Real.pi * y / L ↔ x ≤ y := by
    intro x y
    rw [div_le_div_iff_of_pos_right hL, mul_le_mul_iff_right₀ (by positivity)]
  have hJ : ∀ r, r ∈ Icc l m ↔ |2 * Real.pi * r / L - p| ≤ q := by
    intro r
    rw [mem_Icc, ← hmono l r, ← hmono r m, hl, hm, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hwJ := (hJ w).mpr hwq
  have hsJ : s ∉ Icc l m := fun h => by linarith [hin s ((hJ s).mp h)]
  have htJ : t ∉ Icc l m := fun h => by linarith [hin t ((hJ t).mp h)]
  have hsl : s < l := by
    by_contra h
    exact hsJ ⟨not_lt.mp h, hw.1.trans hwJ.2⟩
  have hmt : m < t := by
    by_contra h
    exact htJ ⟨hwJ.1.trans hw.2, not_lt.mp h⟩
  have hJst : Icc l m ⊆ Icc s t := Icc_subset_Icc hsl.le hmt.le
  have hup : ∀ r ∈ Icc l m, e s < e r := by
    intro r hr
    refine lt_of_le_of_ne (hlow r (hJst hr)) fun h => ?_
    linarith [hclass r (hJst hr) h.symm, hin r ((hJ r).mp hr)]
  obtain ⟨k, hk, hkmin⟩ := isCompact_Icc.exists_isMinOn ⟨w, hwJ⟩
    (he.cont.mono (hJst.trans (Icc_subset_Icc hs.1 ht.2)))
  have hkmin' : ∀ r ∈ Icc l m, e k ≤ e r := fun r hr => hkmin hr
  have hek := hup k hk
  obtain ⟨a, b', ha, haw, hwb, hbL, hea, heb, hab⟩ := component he
    (c := (e s + e k) / 2) (s := w) (by linarith [he.nonneg s hs])
    ⟨hs.1.trans hw.1, hw.2.trans ht.2⟩ (by linarith [hkmin' w hwJ])
  have hal : a < l := by
    by_contra h
    linarith [hkmin' a ⟨not_lt.mp h, haw.le.trans hwJ.2⟩]
  have hmb : m < b' := by
    by_contra h
    linarith [hkmin' b' ⟨hwJ.1.trans hwb.le, not_lt.mp h⟩]
  have hsa : s < a := by
    rcases lt_trichotomy s a with h | h | h
    · exact h
    · rw [h] at hek; rw [h] at hea; linarith
    · linarith [hab s ⟨h, hw.1.trans_lt hwb⟩]
  have hbt : b' < t := by
    have hest := hst.1
    rcases lt_trichotomy b' t with h | h | h
    · exact h
    · rw [h] at heb; linarith
    · linarith [hab t ⟨haw.trans_le hw.2, h⟩]
  have hmem : (a, b') ∈ P := by
    refine ⟨⟨⟨ha, by linarith⟩, ⟨by linarith, hbL⟩, ?_⟩, (haw.trans hwb).le, ?_⟩
    · refine lk_of_le (haw.trans hwb).le (hea.trans heb.symm) fun r hr => ?_
      change r ∈ Icc a b' at hr
      show e a ≤ e r
      rcases hr.1.eq_or_lt with h | h
      · rw [h]
      · rcases hr.2.eq_or_lt with h' | h'
        · rw [h', hea, heb]
        · rw [hea]; exact (hab r ⟨h, h'⟩).le
    · have hz' := chord (p := p) (q := q) (Real.sin_nonneg_of_nonneg_of_le_pi hq0 hqpi) hz
        (hb.symm.trans hcq.symm)
      have hlm : l ≤ m := hwJ.1.trans hwJ.2
      rw [← hl, ← hm] at hz'
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (mem_image_of_mem (pt L) (show l ∈ Icc a b' from
          ⟨hal.le, hlm.trans hmb.le⟩)))
        (subset_convexHull ℝ _ (mem_image_of_mem (pt L) (show m ∈ Icc a b' from
          ⟨hal.le.trans hlm, hmb.le⟩))) hz'
  have := hmin hmem
  simp only [mem_ofPred_eq] at this
  linarith

end CriticalFK.P144.Lam
