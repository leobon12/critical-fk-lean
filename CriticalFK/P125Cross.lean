import ConformalDimension.Brouwer.FixedPoint
import CriticalFK.S06DefsGeometry

/-! P125. Plane topology for the winding cost: a left-right and a bottom-top path of one box
meet (Brouwer), and four strip crossings around a square ring separate the centre from
the outside. -/

noncomputable section
open Set Topology

namespace CriticalFK.P125

/-- Clamp to the unit interval. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp_fix {s a : ℝ} (h : clamp (s - a) = s) (h0 : s = 0 → a ≤ 0) (h1 : s = 1 → 0 ≤ a) :
    a = 0 := by
  unfold clamp at h
  rcases le_total (s - a) 0 with h2 | h2
  · rw [min_eq_right (by linarith), max_eq_left h2] at h
    have := h0 h.symm
    subst h
    linarith
  · rcases le_total (s - a) 1 with h3 | h3
    · rw [min_eq_right h3, max_eq_right h2] at h
      linarith
    · rw [min_eq_left h3, max_eq_right zero_le_one] at h
      have := h1 h.symm
      subst h
      linarith

/-- **Poincaré–Miranda in the plane**, from Brouwer's theorem. -/
theorem exists_zero {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) ≤ 0) (hF1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ F (1, t))
    (hG0 : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) ≤ 0) (hG1 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ G (s, 1)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, F (s, t) = 0 ∧ G (s, t) = 0 := by
  let S : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hSv : Convex ℝ S := ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hSn : S.Nonempty := ⟨0, by simp [S, Complex.mem_reProdIm]⟩
  let H : ℂ → ℂ := fun z => (clamp (z.re - F (z.re, z.im)) : ℂ) +
    (clamp (z.im - G (z.re, z.im)) : ℂ) * Complex.I
  have hre : ∀ z, (H z).re = clamp (z.re - F (z.re, z.im)) := fun z => by simp [H]
  have him : ∀ z, (H z).im = clamp (z.im - G (z.re, z.im)) := fun z => by simp [H]
  have hp : Continuous fun z : ℂ => (z.re, z.im) := Complex.continuous_re.prodMk Complex.continuous_im
  have hH : Continuous H :=
    (Complex.continuous_ofReal.comp (continuous_clamp.comp
      (Complex.continuous_re.sub (hF.comp hp)))).add
    ((Complex.continuous_ofReal.comp (continuous_clamp.comp
      (Complex.continuous_im.sub (hG.comp hp)))).mul continuous_const)
  have hm : ∀ z, H z ∈ S := fun z => by
    rw [Complex.mem_reProdIm, hre, him]; exact ⟨clamp_mem _, clamp_mem _⟩
  obtain ⟨⟨z, hz⟩, hfix⟩ := ConformalDimension.Brouwer.brouwerFPT S hSv hSc hSn
    ⟨fun z => ⟨H z, hm z⟩, (hH.comp continuous_subtype_val).subtype_mk _⟩
  have hfix : H z = z := congrArg Subtype.val hfix
  rw [Complex.mem_reProdIm] at hz
  refine ⟨z.re, hz.1, z.im, hz.2, ?_, ?_⟩
  · refine clamp_fix (by rw [← hre, hfix]) (fun h => ?_) fun h => ?_
    · rw [h]; exact hF0 _ hz.2
    · rw [h]; exact hF1 _ hz.2
  · refine clamp_fix (by rw [← him, hfix]) (fun h => ?_) fun h => ?_
    · rw [h]; exact hG0 _ hz.1
    · rw [h]; exact hG1 _ hz.1

/-- **Crossing paths meet.** `P` runs from left of the box to right of it, below the top and
above the bottom of `Q`; `Q` runs from bottom to top between the two ends of `P`. -/
theorem crossing {P Q : ℝ → ℂ} (hP : Continuous P) (hQ : Continuous Q)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, (P 0).re ≤ (Q t).re) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).re ≤ (P 1).re)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, (Q 0).im ≤ (P s).im) (h3 : ∀ s ∈ Icc (0 : ℝ) 1, (P s).im ≤ (Q 1).im) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s = Q t := by
  obtain ⟨s, hs, t, ht, ha, hb⟩ := exists_zero
    (F := fun p => (P p.1).re - (Q p.2).re) (G := fun p => (Q p.2).im - (P p.1).im)
    ((Complex.continuous_re.comp (hP.comp continuous_fst)).sub
      (Complex.continuous_re.comp (hQ.comp continuous_snd)))
    ((Complex.continuous_im.comp (hQ.comp continuous_snd)).sub
      (Complex.continuous_im.comp (hP.comp continuous_fst)))
    (fun t ht => sub_nonpos.2 (h0 t ht)) (fun t ht => sub_nonneg.2 (h1 t ht))
    (fun s hs => sub_nonpos.2 (h2 s hs)) (fun s hs => sub_nonneg.2 (h3 s hs))
  exact ⟨s, hs, t, ht, Complex.ext (sub_eq_zero.1 ha) (sub_eq_zero.1 hb).symm⟩

/-- The first time at which one of four continuous functions reaches a level. -/
lemma first_hit {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (h0 : f 0 < c) (h1 : c ≤ f 1) :
    ∃ b ∈ Icc (0 : ℝ) 1, f b = c ∧ ∀ t ∈ Icc (0 : ℝ) b, f t ≤ c := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici c) := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  obtain ⟨b, hb, hmin⟩ := hS.exists_isLeast ⟨1, ⟨by simp, h1⟩⟩
  have hlt : ∀ t ∈ Ico (0 : ℝ) b, f t < c := fun t ht => by
    by_contra hc
    exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hb.1.2⟩, not_lt.1 hc⟩) (not_le.2 ht.2)
  have hbc : f b = c := by
    refine le_antisymm ?_ hb.2
    by_contra hc
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hb.1.1 hf.continuousOn ⟨h0.le, (not_le.1 hc).le⟩
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h; exact hc hte.le
    · exact absurd hte (hlt t ⟨ht.1, h⟩).ne
  exact ⟨b, hb.1, hbc, fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hbc]
    · exact (hlt t ⟨ht.1, h⟩).le⟩

/-- Coordinates in the frame with centre `z` and unit `ζ`. -/
def co (z ζ x : ℂ) : ℂ := (x - z) / ζ

lemma continuous_co (z ζ : ℂ) : Continuous (co z ζ) := (continuous_id.sub continuous_const).div_const _

lemma co_inj {z ζ x y : ℂ} (hζ : ζ ≠ 0) (h : co z ζ x = co z ζ y) : x = y := by
  unfold co at h
  exact sub_left_injective ((div_left_inj' hζ).1 h)

/-- `P` crosses the top strip of the square ring in the frame `(z, ζ)` from left to right. -/
structure Top (z ζ : ℂ) (P : ℝ → ℂ) : Prop where
  cont : Continuous P
  lo : ∀ t ∈ Icc (0 : ℝ) 1, 11 / 10 ≤ (co z ζ (P t)).im
  hi : ∀ t ∈ Icc (0 : ℝ) 1, (co z ζ (P t)).im ≤ 13 / 10
  start : (co z ζ (P 0)).re ≤ -(13 / 10)
  stop : 13 / 10 ≤ (co z ζ (P 1)).re

lemma co_turn (z ζ x : ℂ) : co z (-Complex.I * ζ) x = Complex.I * co z ζ x := by
  unfold co
  rw [div_mul_eq_div_div, div_neg, Complex.div_I]
  ring

/-- Neighbouring crossings meet. -/
theorem Top.meet {z ζ : ℂ} (hζ : ζ ≠ 0) {P Q : ℝ → ℂ} (hP : Top z ζ P)
    (hQ : Top z (-Complex.I * ζ) Q) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s = Q t := by
  have hre : ∀ x, (co z ζ x).re = (co z (-Complex.I * ζ) x).im := fun x => by
    rw [co_turn]; simp
  have him : ∀ x, (co z ζ x).im = -(co z (-Complex.I * ζ) x).re := fun x => by
    rw [co_turn]; simp
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨s, hs, t, ht, h⟩ := crossing (P := fun s => co z ζ (P s)) (Q := fun t => co z ζ (Q (1 - t)))
    ((continuous_co z ζ).comp hP.cont)
    ((continuous_co z ζ).comp (hQ.cont.comp (continuous_const.sub continuous_id)))
    (fun t ht => by
      have := hQ.lo _ (hr t ht); have := hP.start; simp only [hre (Q _)]; linarith)
    (fun t ht => by
      have := hQ.hi _ (hr t ht); have := hP.stop; simp only [hre (Q _)]; linarith)
    (fun s hs => by
      have := hP.lo s hs; have := hQ.stop; simp only [him (Q _), sub_zero]; linarith)
    (fun s hs => by
      have := hP.hi s hs; have := hQ.start; simp only [him (Q _), sub_self]; linarith)
  exact ⟨s, hs, 1 - t, hr t ht, co_inj hζ h⟩

/-- A path from the centre which leaves through the top side meets a top crossing. -/
lemma Top.exit {z ζ : ℂ} (hζ : ζ ≠ 0) {P q : ℝ → ℂ} (hP : Top z ζ P) (hq : Continuous q)
    (h0 : q 0 = z) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hre : ∀ t ∈ Icc (0 : ℝ) b, |(co z ζ (q t)).re| ≤ 13 / 10) (him : (co z ζ (q b)).im = 13 / 10) :
    ∃ t ∈ Icc (0 : ℝ) 1, q t ∈ P '' Icc 0 1 := by
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, t * b ∈ Icc (0 : ℝ) b := fun t ht =>
    ⟨mul_nonneg ht.1 hb.1, mul_le_of_le_one_left hb.1 ht.2⟩
  obtain ⟨s, hs, t, ht, h⟩ := crossing (P := fun s => co z ζ (P s)) (Q := fun t => co z ζ (q (t * b)))
    ((continuous_co z ζ).comp hP.cont)
    ((continuous_co z ζ).comp (hq.comp (continuous_id.mul continuous_const)))
    (fun t ht => by have := (abs_le.1 (hre _ (hr t ht))).1; have := hP.start; linarith)
    (fun t ht => by have := (abs_le.1 (hre _ (hr t ht))).2; have := hP.stop; linarith)
    (fun s hs => by
      have := hP.lo s hs
      have h1 : (co z ζ (q (0 * b))).im = 0 := by rw [zero_mul, h0]; simp [co]
      rw [h1]; linarith)
    (fun s hs => by have := hP.hi s hs; rw [one_mul, him]; exact this)
  exact ⟨t * b, ⟨(hr t ht).1, (hr t ht).2.trans hb.2⟩, s, hs, co_inj hζ h⟩

/-- **Four strip crossings separate the centre from the outside.** -/
theorem separates {z : ℂ} {r : ℝ} (hr : 0 < r) {P : Fin 4 → ℝ → ℂ}
    (hP : ∀ k : Fin 4, Top z ((-Complex.I) ^ (k : ℕ) * r) (P k)) {p : ℝ → ℂ}
    (hp : ∀ k, P k '' Icc 0 1 ⊆ p '' Icc 0 1) : S06.Separates p z (3 * r) := by
  intro q h0 h1
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let w : ℝ → ℂ := fun t => co z r (q t)
  have hw : Continuous w := (continuous_co z r).comp q.continuous
  let f : ℝ → ℝ := fun t => max |(w t).re| |(w t).im|
  have hf : Continuous f := (Complex.continuous_re.comp hw).abs.max (Complex.continuous_im.comp hw).abs
  have hf0 : f 0 < 13 / 10 := by simp [f, w, co, h0]
  have hf1 : 13 / 10 ≤ f 1 := by
    by_contra hc
    have hc := not_le.1 hc
    have e : dist (q 1) z = r * ‖w 1‖ := by
      simp only [w, co, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]
      field_simp
    have h2 := Complex.norm_le_abs_re_add_abs_im (w 1)
    have h3 : |(w 1).re| < 13 / 10 := (le_max_left _ _).trans_lt hc
    have h4 : |(w 1).im| < 13 / 10 := (le_max_right _ _).trans_lt hc
    rw [e] at h1
    nlinarith
  obtain ⟨b, hb, hbc, hle⟩ := first_hit hf hf0 hf1
  have hreb : ∀ t ∈ Icc (0 : ℝ) b, |(w t).re| ≤ 13 / 10 := fun t ht => (le_max_left _ _).trans (hle t ht)
  have himb : ∀ t ∈ Icc (0 : ℝ) b, |(w t).im| ≤ 13 / 10 := fun t ht => (le_max_right _ _).trans (hle t ht)
  have key : ∃ k : Fin 4, (∀ t ∈ Icc (0 : ℝ) b, |(co z ((-Complex.I) ^ (k : ℕ) * r) (q t)).re| ≤ 13 / 10) ∧
      (co z ((-Complex.I) ^ (k : ℕ) * r) (q b)).im = 13 / 10 := by
    have e0 : ∀ x, co z ((-Complex.I) ^ ((0 : Fin 4) : ℕ) * r) x = co z r x := fun x => by simp
    have e1 : ∀ x, co z ((-Complex.I) ^ ((1 : Fin 4) : ℕ) * r) x = Complex.I * co z r x := fun x => by
      rw [← co_turn]; simp
    have e2 : ∀ x, co z ((-Complex.I) ^ ((2 : Fin 4) : ℕ) * r) x = -co z r x := fun x => by
      have : (-Complex.I) ^ ((2 : Fin 4) : ℕ) * (r : ℂ) = -Complex.I * (-Complex.I * r) := by
        show (-Complex.I) ^ 2 * (r : ℂ) = _; ring
      rw [this, co_turn, co_turn, ← mul_assoc, Complex.I_mul_I]; ring
    have e3 : ∀ x, co z ((-Complex.I) ^ ((3 : Fin 4) : ℕ) * r) x = -(Complex.I * co z r x) := fun x => by
      have : (-Complex.I) ^ ((3 : Fin 4) : ℕ) * (r : ℂ) = -Complex.I * (-Complex.I * (-Complex.I * r)) := by
        show (-Complex.I) ^ 3 * (r : ℂ) = _; ring
      rw [this, co_turn, co_turn, co_turn]
      linear_combination (Complex.I * co z r x) * Complex.I_mul_I
    rcases max_choice |(w b).re| |(w b).im| with h | h
    · have h' : |(w b).re| = 13 / 10 := h.symm.trans hbc
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 13 / 10) |>.1 h' with h2 | h2
      · refine ⟨1, fun t ht => ?_, ?_⟩
        · rw [e1]; simpa [w] using himb t ht
        · rw [e1]; simpa [w] using h2
      · refine ⟨3, fun t ht => ?_, ?_⟩
        · rw [e3]; simpa [w] using himb t ht
        · rw [e3]
          have : (co z r (q b)).re = -(13 / 10) := h2
          simp [this]
    · have h' : |(w b).im| = 13 / 10 := h.symm.trans hbc
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 13 / 10) |>.1 h' with h2 | h2
      · refine ⟨0, fun t ht => ?_, ?_⟩
        · rw [e0]; exact hreb t ht
        · rw [e0]; exact h2
      · refine ⟨2, fun t ht => ?_, ?_⟩
        · rw [e2]; simpa [w] using hreb t ht
        · rw [e2]
          have : (co z r (q b)).im = -(13 / 10) := h2
          simp [this]
  obtain ⟨k, h2, h3⟩ := key
  have hζ : (-Complex.I) ^ (k : ℕ) * (r : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) hr'
  obtain ⟨t, ht, hx⟩ := (hP k).exit hζ q.continuous h0 hb h2 h3
  exact ⟨t, ht, hp k hx⟩

end CriticalFK.P125
