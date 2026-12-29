import CriticalFK.P25Push
import IGBlueprint.Lib.N5_3FinShore
import MoT.S26FA
import MoT.S12GA
import MoT.S26TR7C
import Mathlib.Analysis.Complex.CauchyIntegral

/-! P201: a chart which preserves the left boundary ray and moves the arguments towards this ray
does not decrease the ratios of the points of the ray (Cauchy's theorem on thin rectangles). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
namespace CriticalFK.P201
open CriticalFK.P25

/-- A function with real values on an interval and a nonnegative imaginary part above it. -/
theorem re_mono {G : ℂ → ℂ} {x y h₀ : ℝ} (hxy : x ≤ y) (h0 : 0 < h₀)
    (hc : ContinuousOn G (Icc x y ×ℂ Icc 0 h₀)) (hd : DifferentiableOn ℂ G (Ioo x y ×ℂ Ioo 0 h₀))
    (h1 : ∀ t ∈ Icc x y, (G t).im = 0) (h2 : ∀ z ∈ Icc x y ×ℂ Icc 0 h₀, 0 ≤ (G z).im) :
    (G x).re ≤ (G y).re := by
  by_contra hcon
  push Not at hcon
  have mem : ∀ {t s : ℝ}, t ∈ Icc x y → s ∈ Icc 0 h₀ → (t + s * Complex.I : ℂ) ∈ Icc x y ×ℂ Icc 0 h₀ :=
    fun ht hs => ⟨by simpa using ht, by simpa using hs⟩
  have cv : ∀ t ∈ Icc x y, ContinuousOn (fun s : ℝ => G (t + s * Complex.I)) (Icc 0 h₀) := fun t ht =>
    hc.comp (by fun_prop) fun s hs => mem ht hs
  have hdf : ContinuousOn (fun s : ℝ => (G (y + s * Complex.I)).re - (G (x + s * Complex.I)).re) (Icc 0 h₀) :=
    (Complex.continuous_re.comp_continuousOn (cv y (right_mem_Icc.2 hxy))).sub
      (Complex.continuous_re.comp_continuousOn (cv x (left_mem_Icc.2 hxy)))
  have hz : (0 : ℝ) ∈ Icc 0 h₀ := left_mem_Icc.2 h0.le
  have hneg : (G (y + (0 : ℝ) * Complex.I)).re - (G (x + (0 : ℝ) * Complex.I)).re < 0 := by
    simpa using hcon
  have hev := (hdf 0 hz).eventually (gt_mem_nhds hneg)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set h := min (ε / 2) h₀ with hh
  have hh0 : 0 < h := lt_min (by positivity) h0
  have hhh : h ≤ h₀ := min_le_right _ _
  have hsub : Icc 0 h ⊆ Icc 0 h₀ := Icc_subset_Icc_right hhh
  have key := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G (x : ℂ)
    (y + h * Complex.I) (hc.mono (by
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
      rw [uIcc_of_le hxy, uIcc_of_le hh0.le]
      exact fun z hz => ⟨hz.1, hsub hz.2⟩)) (hd.mono (by
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
      rw [min_eq_left hxy, max_eq_right hxy, min_eq_left hh0.le, max_eq_right hh0.le]
      exact fun z hz => ⟨hz.1, Ioo_subset_Ioo_right hhh hz.2⟩))
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add,
    Complex.ofReal_zero, zero_mul, smul_eq_mul] at key
  have iv : ∀ t ∈ Icc x y, IntervalIntegrable (fun s : ℝ => G (t + s * Complex.I)) volume 0 h := fun t ht =>
    ((cv t ht).mono hsub).intervalIntegrable_of_Icc hh0.le
  have ih : ∀ s ∈ Icc 0 h₀, IntervalIntegrable (fun t : ℝ => G (t + s * Complex.I)) volume x y := fun s hs =>
    (hc.comp (by fun_prop) fun t ht => mem ht hs).intervalIntegrable_of_Icc hxy
  have ih0 : IntervalIntegrable (fun t : ℝ => G t) volume x y := by simpa using ih 0 hz
  have him := congrArg Complex.im key
  have e : ∀ {f : ℝ → ℂ} {a b : ℝ}, IntervalIntegrable f volume a b →
      (∫ s in a..b, f s).im = ∫ s in a..b, (f s).im := fun {f a b} hf =>
    (Complex.imCLM.intervalIntegral_comp_comm hf).symm
  have e' : ∀ {f : ℝ → ℂ} {a b : ℝ}, IntervalIntegrable f volume a b →
      (∫ s in a..b, f s).re = ∫ s in a..b, (f s).re := fun {f a b} hf =>
    (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  have hyy := right_mem_Icc.2 hxy
  have hxx := left_mem_Icc.2 hxy
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.zero_im] at him
  rw [e ih0, e (ih h (hsub (right_mem_Icc.2 hh0.le))), e' (iv y hyy), e' (iv x hxx)] at him
  have z1 : ∫ t in x..y, (G t).im = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => h1 t (by rwa [uIcc_of_le hxy] at ht))]
    simp
  have z2 : 0 ≤ ∫ t in x..y, (G (t + h * Complex.I)).im :=
    intervalIntegral.integral_nonneg hxy fun t ht => h2 _ (mem ht (hsub (right_mem_Icc.2 hh0.le)))
  have r : ∀ t ∈ Icc x y, IntervalIntegrable (fun s : ℝ => (G (t + s * Complex.I)).re) volume 0 h := fun t ht =>
    ((Complex.continuous_re.comp_continuousOn (cv t ht)).mono hsub).intervalIntegrable_of_Icc hh0.le
  have z3 : 0 < ∫ s in (0 : ℝ)..h, ((G (x + s * Complex.I)).re - (G (y + s * Complex.I)).re) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ((r x hxx).sub (r y hyy)) (fun s hs => ?_) hh0
    have : s ∈ ball (0 : ℝ) ε ∩ Icc 0 h₀ := ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs.1]
      linarith [hs.2, min_le_left (ε / 2) h₀], hsub (Ioo_subset_Icc_self hs)⟩
    have h5 : (G (y + s * Complex.I)).re - (G (x + s * Complex.I)).re < 0 := hb this
    linarith
  rw [intervalIntegral.integral_sub (r x hxx) (r y hyy)] at z3
  linarith

/-- The real part of the Cayley map on the boundary. -/
theorem cay_re (x : ℝ) : (cayley (realPt x)).re = 1 - 2 / (x ^ 2 + 1) := by
  show ((x - Complex.I : ℂ) / (x + Complex.I)).re = _
  have h : (x : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [Complex.div_re]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.sub_im, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, Complex.normSq_apply]
  field_simp
  ring_nf

theorem cay_lt {x y : ℝ} (hy : y ≤ 0) (hx : x ≤ 0) :
    (cayley (realPt y)).re < (cayley (realPt x)).re ↔ x < y := by
  rw [cay_re, cay_re, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_left two_pos (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem shoreL {z : Sph} (hz : z ∈ shore .left) : z = pole ∨ ∃ x : ℝ, x ≤ 0 ∧ z = realPt x := by
  rcases shore_cases hz with h | ⟨x, hx, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨x, ?_, h⟩
    have : (0 : ℝ) ≤ -1 * x := hx
    linarith

theorem mem_shoreL {x : ℝ} (h : x ≤ 0) : realPt x ∈ shore .left := by
  exact MoT.S12G.ray_shore (show (0 : ℝ) ≤ -1 * x by linarith)

theorem cay_inj_left {z w : Sph} (hz : z ∈ shore .left) (hw : w ∈ shore .left)
    (h : (cayley z).re = (cayley w).re) : z = w := by
  have key : ∀ x : ℝ, (cayley (realPt x)).re ≠ (cayley pole).re := fun x => by
    rw [cay_re, show cayley pole = 1 from rfl, Complex.one_re]
    have : 0 < 2 / (x ^ 2 + 1) := by positivity
    linarith
  rcases shoreL hz with rfl | ⟨x, hx, rfl⟩ <;> rcases shoreL hw with rfl | ⟨y, hy, rfl⟩
  · rfl
  · exact absurd h.symm (key y)
  · exact absurd h (key x)
  · rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (((cay_lt hy hx).2 h1).ne')
    · rw [h1]
    · exact absurd h (((cay_lt hx hy).2 h1).ne)

/-- The points between two points of the left ray. -/
theorem chart_between {f : SphereMap} (hf : Gd f) (hs : MapsTo f (shore .left) (shore .left)) {a b p q : ℝ}
    (hab : a < b) (hb : b < 0) (hp : p < 0) (hq : q < 0) (h : f (realPt a) = realPt p ∧ f (realPt b) = realPt q) :
    ∀ t ∈ Icc a b, ∃ s ∈ uIcc p q, f (realPt t) = realPt s ∧ (t ∈ Ioo a b → s ≠ p ∧ s ≠ q) := by
  have hI : ∀ t ∈ Icc a b, realPt t ∈ shore .left := fun t ht => mem_shoreL (ht.2.trans hb.le)
  have hcl : shore .left ⊆ closure half := IGBlueprint.Lib.N5_3Fin.shore_subset
  set θ : ℝ → ℝ := fun t => (cayley (f (realPt t))).re with hθ
  have hc : ContinuousOn θ (Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => f (realPt t)) (Icc a b) :=
      hf.cont.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun t ht => hcl (hI t ht)
    exact Complex.continuous_re.comp_continuousOn
      (MoT.S26TR7.continuousOn_cayley.comp h1 fun t ht => hcl (hs (hI t ht)))
  have hi : InjOn θ (Icc a b) := fun t ht t' ht' e => by
    have h1 := cay_inj_left (hs (hI t ht)) (hs (hI t' ht')) e
    exact Complex.ofReal_injective (OnePoint.coe_injective (hf.inj (hcl (hI t ht)) (hcl (hI t' ht')) h1))
  have ha' := left_mem_Icc.2 hab.le
  have hb' := right_mem_Icc.2 hab.le
  have ea : θ a = (cayley (realPt p)).re := by simp only [hθ]; rw [h.1]
  have eb : θ b = (cayley (realPt q)).re := by simp only [hθ]; rw [h.2]
  have hfin : ∀ t ∈ Icc a b, θ t ∈ uIcc (θ a) (θ b) → ∃ s, s ≤ 0 ∧ f (realPt t) = realPt s ∧
      θ t = (cayley (realPt s)).re := fun t ht hu => by
    rcases shoreL (hs (hI t ht)) with e | ⟨s, hs0, e⟩
    · exfalso
      have e1 : θ t = 1 := by simp only [hθ]; rw [e]; rfl
      rw [e1, ea, eb, cay_re, cay_re] at hu
      have h1 : 0 < 2 / (p ^ 2 + 1) := by positivity
      have h2 : 0 < 2 / (q ^ 2 + 1) := by positivity
      rcases mem_uIcc.1 hu with h3 | h3 <;> linarith [h3.2]
    · exact ⟨s, hs0, e, by simp only [hθ]; rw [e]⟩
  have hne : ∀ t ∈ Ioo a b, ∀ s, f (realPt t) = realPt s → s ≠ p ∧ s ≠ q := fun t ht s e =>
    ⟨fun e1 => ht.1.ne' (hi (Ioo_subset_Icc_self ht) ha' (by simp only [hθ]; rw [e, h.1, e1])),
      fun e1 => ht.2.ne (hi (Ioo_subset_Icc_self ht) hb' (by simp only [hθ]; rw [e, h.2, e1]))⟩
  intro t ht
  rcases hc.strictMonoOn_of_injOn_Icc' hab.le hi with hm | hm
  · have h1 := hm.monotoneOn ha' ht ht.1
    have h2 := hm.monotoneOn ht hb' ht.2
    obtain ⟨s, h3, h4, h5⟩ := hfin t ht (mem_uIcc.2 (Or.inl ⟨h1, h2⟩))
    refine ⟨s, mem_uIcc.2 (Or.inr ⟨?_, ?_⟩), h4, fun h6 => hne t h6 s h4⟩
    · rw [h5, eb] at h2
      exact not_lt.1 fun h6 => absurd ((cay_lt hq.le h3).2 h6) (not_lt.2 h2)
    · rw [h5, ea] at h1
      exact not_lt.1 fun h6 => absurd ((cay_lt h3 hp.le).2 h6) (not_lt.2 h1)
  · have h1 := hm.antitoneOn ha' ht ht.1
    have h2 := hm.antitoneOn ht hb' ht.2
    obtain ⟨s, h3, h4, h5⟩ := hfin t ht (mem_uIcc.2 (Or.inr ⟨h2, h1⟩))
    refine ⟨s, mem_uIcc.2 (Or.inl ⟨?_, ?_⟩), h4, fun h6 => hne t h6 s h4⟩
    · rw [h5, ea] at h1
      exact not_lt.1 fun h6 => absurd ((cay_lt hp.le h3).2 h6) (not_lt.2 h1)
    · rw [h5, eb] at h2
      exact not_lt.1 fun h6 => absurd ((cay_lt h3 hq.le).2 h6) (not_lt.2 h2)

/-- **Ratios of boundary points.** -/
theorem chart_ratio {f : SphereMap} (hf : Gd f) (hs : MapsTo f (shore .left) (shore .left))
    (ha : ∀ w ∈ H, w.arg ≤ (localCoord f w).arg) {x y p q : ℝ} (hx : x < 0) (hy : y < 0)
    (hp : f (realPt x) = realPt p) (hq : f (realPt y) = realPt q) (hpq : p < q) (hq0 : q < 0) :
    x < y ∧ p / q ≤ x / y ∧ ∀ t ∈ Ioo x y, ∃ s ∈ Ioo p q, f (realPt t) = realPt s := by
  set h : ℂ → ℂ := localCoord f with hh
  have hcl : shore .left ⊆ closure half := IGBlueprint.Lib.N5_3Fin.shore_subset
  -- the coordinate on a closed rectangle
  have rect : ∀ a b, a < b → b < 0 → (∀ t ∈ Icc a b, ∃ s ∈ Icc p q, f (realPt t) = realPt s) →
      ContinuousOn h (Icc a b ×ℂ Icc 0 1) ∧ (∀ t ∈ Icc a b, ∃ s ∈ Icc p q, h t = (s : ℂ)) ∧
      ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, z ∈ H ∨ ∃ t ∈ Icc a b, z = (t : ℂ) := by
    intro a b hab hb hfin
    have h3 : ∀ t ∈ Icc a b, ∃ s ∈ Icc p q, h t = (s : ℂ) := fun t ht => by
      obtain ⟨s, h1, h2⟩ := hfin t ht
      exact ⟨s, h1, congrArg value h2⟩
    have h4 : ∀ z ∈ Icc a b ×ℂ Icc (0 : ℝ) 1, z ∈ H ∨ ∃ t ∈ Icc a b, z = (t : ℂ) := fun z hz => by
      rcases hz.2.1.lt_or_eq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨z.re, hz.1, Complex.ext rfl (by simpa using h1.symm)⟩
    refine ⟨fun z hz => ?_, h3, h4⟩
    have hzc : IGBlueprint.pt z ∈ closure half ∧ f (IGBlueprint.pt z) ≠ pole := by
      rcases h4 z hz with h1 | ⟨t, ht, rfl⟩
      · exact ⟨subset_closure ⟨z, h1, rfl⟩, by rw [(hf.coe h1).2]; exact OnePoint.coe_ne_infty _⟩
      · obtain ⟨s, -, h2⟩ := hfin t ht
        exact ⟨hcl (mem_shoreL (ht.2.trans hb.le)), by
          rw [show f (IGBlueprint.pt (t : ℂ)) = realPt s from h2]; exact OnePoint.coe_ne_infty _⟩
    refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => f (IGBlueprint.pt w))
      (IGBlueprint.Lib.N4_5.continuousAt_value hzc.2) ?_
    refine (hf.cont _ hzc.1).comp (OnePoint.continuous_coe.continuousAt.continuousWithinAt) fun w hw => ?_
    rcases h4 w hw with h1 | ⟨t, ht, rfl⟩
    · exact subset_closure ⟨w, h1, rfl⟩
    · exact hcl (mem_shoreL (ht.2.trans hb.le))
  have hdH : ∀ a b : ℝ, Ioo a b ×ℂ Ioo (0 : ℝ) 1 ⊆ H := fun a b z hz => hz.2.1
  have hp0 : p < 0 := hpq.trans hq0
  have hxy : x < y := by
    by_contra hcon
    have hne : x ≠ y := fun e => by
      rw [e, hq] at hp
      exact hpq.ne' (Complex.ofReal_injective (OnePoint.coe_injective hp))
    have hlt : y < x := lt_of_le_of_ne (not_lt.1 hcon) hne.symm
    have hb := chart_between hf hs hlt hx hq0 hp0 ⟨hq, hp⟩
    obtain ⟨h1, h2, h3⟩ := rect y x hlt hx fun t ht => by
      obtain ⟨s, e1, e2, -⟩ := hb t ht
      rw [uIcc_of_ge hpq.le] at e1
      exact ⟨s, e1, e2⟩
    have h4 := re_mono hlt.le one_pos h1 (hf.diff.mono (hdH _ _))
      (fun t ht => by obtain ⟨s, -, e⟩ := h2 t ht; rw [e, Complex.ofReal_im])
      fun z hz => by
        rcases h3 z hz with h5 | ⟨t, ht, rfl⟩
        · exact le_of_lt (hf.coe h5).1
        · obtain ⟨s, -, e⟩ := h2 t ht; rw [e, Complex.ofReal_im]
    have e1 : h y = (q : ℂ) := congrArg value hq
    have e2 : h x = (p : ℂ) := congrArg value hp
    rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re] at h4
    linarith
  have hb := chart_between hf hs hxy hy hp0 hq0 ⟨hp, hq⟩
  refine ⟨hxy, ?_, fun t ht => ?_⟩
  swap
  · obtain ⟨s, e1, e2, e3⟩ := hb t (Ioo_subset_Icc_self ht)
    rw [uIcc_of_le hpq.le] at e1
    exact ⟨s, ⟨lt_of_le_of_ne e1.1 (e3 ht).1.symm, lt_of_le_of_ne e1.2 (e3 ht).2⟩, e2⟩
  obtain ⟨h1, h2, h3⟩ := rect x y hxy hy fun t ht => by
    obtain ⟨s, e1, e2, -⟩ := hb t ht
    rw [uIcc_of_le hpq.le] at e1
    exact ⟨s, e1, e2⟩
  -- the logarithm of the quotient
  have quo : ∀ z ∈ Icc x y ×ℂ Icc (0 : ℝ) 1, z ≠ 0 ∧ h z / z ∈ Complex.slitPlane ∧ 0 ≤ (Complex.log (h z / z)).im := by
    intro z hz
    rcases h3 z hz with h5 | ⟨t, ht, rfl⟩
    · have hz0 : z ≠ 0 := fun e => by rw [e] at h5; exact lt_irrefl (0 : ℝ) h5
      have h6 : h z ∈ H := (hf.coe h5).1
      have hw0 : h z ≠ 0 := fun e => by rw [e] at h6; exact lt_irrefl (0 : ℝ) h6
      have a1 := arg_mem h5
      have a2 := arg_mem h6
      have a3 := ha z h5
      have e : (h z / z).arg = (h z).arg - z.arg := by
        have h7 := (Complex.arg_div_coe_angle hw0 hz0)
        rw [← Real.Angle.coe_sub] at h7
        exact Complex.arg_coe_angle_toReal_eq_arg _ ▸ by
          rw [h7, Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩]
      refine ⟨hz0, Complex.mem_slitPlane_iff_arg.2 ⟨by rw [e]; linarith [a1.1, a2.2], div_ne_zero hw0 hz0⟩, ?_⟩
      rw [Complex.log_im, e]; linarith
    · have ht0 : t < 0 := ht.2.trans_lt hy
      obtain ⟨s, hs1, e⟩ := h2 t ht
      have hs0 : s < 0 := hs1.2.trans_lt hq0
      have h6 : 0 < s / t := div_pos_of_neg_of_neg hs0 ht0
      rw [e, ← Complex.ofReal_div]
      exact ⟨by exact_mod_cast ht0.ne, Complex.ofReal_mem_slitPlane.2 h6, by
        rw [← Complex.ofReal_log h6.le, Complex.ofReal_im]⟩
  have hbig : ∀ z ∈ Ioo x y ×ℂ Ioo (0 : ℝ) 1, z ∈ Icc x y ×ℂ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have h4 := re_mono (G := fun z => Complex.log (h z / z)) hxy.le one_pos
    ((h1.div continuousOn_id fun z hz => (quo z hz).1).clog fun z hz => (quo z hz).2.1)
    (((hf.diff.mono (hdH _ _)).div differentiableOn_id fun z hz => (quo z (hbig z hz)).1).clog
      fun z hz => (quo z (hbig z hz)).2.1)
    (fun t ht => by
      obtain ⟨s, hs1, e⟩ := h2 t ht
      have h6 : 0 < s / t := div_pos_of_neg_of_neg (hs1.2.trans_lt hq0) (ht.2.trans_lt hy)
      show (Complex.log (h t / t)).im = 0
      rw [e, ← Complex.ofReal_div, ← Complex.ofReal_log h6.le, Complex.ofReal_im])
    fun z hz => (quo z hz).2.2
  have e1 : h x = (p : ℂ) := congrArg value hp
  have e2 : h y = (q : ℂ) := congrArg value hq
  have p1 : 0 < p / x := div_pos_of_neg_of_neg hp0 hx
  have p2 : 0 < q / y := div_pos_of_neg_of_neg hq0 hy
  simp only [e1, e2, ← Complex.ofReal_div] at h4
  rw [← Complex.ofReal_log p1.le, ← Complex.ofReal_log p2.le, Complex.ofReal_re, Complex.ofReal_re,
    Real.log_le_log_iff p1 p2] at h4
  have k : p / q * (q / y) ≤ x / y * (q / y) := by
    calc p / q * (q / y) = x / y * (p / x) := by
          rw [div_mul_div_cancel₀ hq0.ne, div_mul_div_comm, mul_comm y x, mul_div_mul_left _ _ hx.ne]
      _ ≤ x / y * (q / y) := mul_le_mul_of_nonneg_left h4 (div_nonneg_of_nonpos hx.le hy.le)
  exact le_of_mul_le_mul_right k p2

end CriticalFK.P201
