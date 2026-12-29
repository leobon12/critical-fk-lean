import CriticalFK.P30Mob

/-! P30: closed connected subsets of the circle. Four of them which meet in a cyclic pattern are
moved by an automorphism of the disc to the four arcs of a symmetric position. -/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace CriticalFK.P30

theorem cis_arg {z : ℂ} (hz : ‖z‖ = 1) : cis z.arg = z := by
  have := norm_mul_exp_arg_mul_I z; rw [hz] at this; simpa [cis] using this

theorem cis_neg_pi (t : ℝ) : cis (t - Real.pi) = -cis t := by
  rw [cis, cis]; push_cast; rw [sub_mul, Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem arg_cis {t : ℝ} (h : -Real.pi < t) (h' : t ≤ Real.pi) : (cis t).arg = t := by
  have := arg_exp_mul_I t
  rw [cis, this]; exact (toIocMod_eq_self _).2 ⟨h, by linarith⟩

/-- A connected part of the circle which contains `cis a` and `cis b` and misses a point of the
complementary arc contains the arc from `a` to `b`. -/
theorem arc_subset {C : Set ℂ} (hC : IsPreconnected C) (hs : ∀ z ∈ C, ‖z‖ = 1) {a b s : ℝ}
    (h1 : b < s) (h2 : s < a + 2 * Real.pi) (hab : a ≤ b) (ha : cis a ∈ C) (hb : cis b ∈ C)
    (hm : cis s ∉ C) : ∀ t ∈ Icc a b, cis t ∈ C := by
  let e : ℂ := cis (-(s - Real.pi))
  let α : ℂ → ℝ := fun z => (z * e).arg + (s - Real.pi)
  have hα : ∀ t : ℝ, s - 2 * Real.pi < t → t ≤ s → α (cis t) = t := fun t h3 h4 => by
    simp only [α, e]
    rw [← cis_add, arg_cis (by linarith) (by linarith)]; ring
  have hcont : ContinuousOn α C := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have hsl : z * e ∈ slitPlane := by
      rw [mem_slitPlane_iff_arg]
      have hn : ‖z * e‖ = 1 := by rw [norm_mul, hs z hz, norm_cis, one_mul]
      refine ⟨fun h => hm ?_, norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)⟩
      have h3 : z * e = cis Real.pi := by rw [← h, cis_arg hn]
      have h4 : z = cis s := by
        calc z = z * e * cis (s - Real.pi) := by
              rw [mul_assoc, ← cis_add, neg_add_cancel, cis_zero, mul_one]
          _ = cis s := by rw [h3, ← cis_add]; congr 1; ring
      rwa [h4] at hz
    exact (ContinuousAt.comp (f := fun z => z * e) (g := arg) (continuousAt_arg hsl)
      (by fun_prop)).add continuousAt_const
  intro t ht
  have h3 := (hC.image α hcont).Icc_subset ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
  rw [hα a (by linarith) (by linarith), hα b (by linarith) h1.le] at h3
  obtain ⟨z, hz, e1⟩ := h3 ht
  have h4 : z = cis t := by
    have hn : ‖z * e‖ = 1 := by rw [norm_mul, hs z hz, norm_cis, one_mul]
    have h5 : (z * e).arg = t - (s - Real.pi) := by simp only [α] at e1; linarith
    calc z = z * e * cis (s - Real.pi) := by
          rw [mul_assoc, ← cis_add, neg_add_cancel, cis_zero, mul_one]
      _ = cis t := by rw [← cis_arg hn, h5, ← cis_add]; congr 1; ring
  rwa [← h4]

/-- The part of the circle in an open half-plane is connected. -/
theorem isPreconnected_halfCircle (n : ℂ) (hn : ‖n‖ = 1) (d : ℝ) (hd : -1 ≤ d) :
    IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ d < (z * conj n).re} := by
  have hnn : n * conj n = 1 := by rw [mul_conj, normSq_eq_norm_sq, hn]; simp
  have : {z : ℂ | ‖z‖ = 1 ∧ d < (z * conj n).re} =
      (fun t => n * cis t) '' Ioo (-Real.arccos d) (Real.arccos d) := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have hz : ‖z * conj n‖ = 1 := by rw [norm_mul, h1, RCLike.norm_conj, hn, one_mul]
      have h3 : (z * conj n).re = Real.cos (z * conj n).arg := by
        conv_lhs => rw [← cis_arg hz]
        exact cis_re _
      refine ⟨(z * conj n).arg, ?_, ?_⟩
      · rw [mem_Ioo, ← abs_lt]
        rw [h3, ← Real.cos_abs] at h2
        have h4 := abs_arg_le_pi (z * conj n)
        rw [← Real.arccos_cos (abs_nonneg _) h4]
        exact Real.arccos_lt_arccos hd h2 (Real.cos_le_one _)
      · simp only; rw [cis_arg hz]; linear_combination z * hnn
    · rintro ⟨t, ht, rfl⟩
      refine ⟨by rw [norm_mul, hn, norm_cis, one_mul], ?_⟩
      have h1 : n * cis t * conj n = cis t := by linear_combination cis t * hnn
      rw [h1, cis_re, ← Real.cos_abs]
      rw [mem_Ioo, ← abs_lt] at ht
      by_cases hd1 : d ≤ 1
      · rw [← Real.cos_arccos hd hd1]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _) ht
      · rw [Real.arccos_eq_zero.2 (by linarith)] at ht
        exact absurd ht (not_lt.2 (abs_nonneg _))
  rw [this]
  exact isPreconnected_Ioo.image _ (continuous_const.mul continuous_cis).continuousOn

/-- Four closed parts of the circle in the cyclic pattern of the sides of a quadrilateral; `p 0` is
the common point of `S 0` and `S 1`, and so on. -/
structure Sides (S : Fin 4 → Set ℂ) (p : Fin 4 → ℂ) : Prop where
  closed : ∀ i, IsClosed (S i)
  conn : ∀ i, IsPreconnected (S i)
  circ : ∀ i, ∀ z ∈ S i, ‖z‖ = 1
  cover : ∀ z : ℂ, ‖z‖ = 1 → ∃ i, z ∈ S i
  meet : ∀ i, S i ∩ S (i + 1) = {p i}
  opp : ∀ i, S i ∩ S (i + 2) = ∅

namespace Sides
variable {S : Fin 4 → Set ℂ} {p : Fin 4 → ℂ}

theorem mem (h : Sides S p) (i : Fin 4) : p i ∈ S i ∧ p i ∈ S (i + 1) := by
  have : p i ∈ S i ∩ S (i + 1) := by rw [h.meet i]; rfl
  exact this

theorem norm_eq (h : Sides S p) (i : Fin 4) : ‖p i‖ = 1 := h.circ i _ (h.mem i).1

theorem notMem (h : Sides S p) (i : Fin 4) : p i ∉ S (i + 2) ∧ p i ∉ S (i + 3) := by
  constructor
  · intro h1
    have : p i ∈ S i ∩ S (i + 2) := ⟨(h.mem i).1, h1⟩
    rw [h.opp i] at this; exact this
  · intro h1
    have : p i ∈ S (i + 1) ∩ S (i + 1 + 2) := ⟨(h.mem i).2, by rwa [add_assoc]⟩
    rw [h.opp (i + 1)] at this; exact this

theorem ne (h : Sides S p) (i j : Fin 4) (hij : i ≠ j) : p i ≠ p j := by
  intro e
  have h1 := h.mem i; have h2 := h.mem j; have h3 := h.notMem i; have h4 := h.notMem j
  rw [e] at h1 h3
  fin_cases i <;> fin_cases j <;> simp_all

/-- The chord from `p 1` to `p 3` crosses the line through `p 0` and `p 2`. -/
theorem exists_cross (h : Sides S p) : ∃ κ : ℂ, ‖κ‖ < 1 ∧
    p 0 + p 2 = κ + conj κ * (p 0 * p 2) ∧ p 1 + p 3 = κ + conj κ * (p 1 * p 3) := by
  have h02 := h.ne 0 2 (by decide)
  have h13 := h.ne 1 3 (by decide)
  have hd : 0 < ‖p 2 - p 0‖ := norm_pos_iff.2 (sub_ne_zero.2 h02.symm)
  -- the unit normal of the line and the signed distance
  set n : ℂ := I * (p 2 - p 0) / (‖p 2 - p 0‖ : ℂ) with hn
  have hdc : (‖p 2 - p 0‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hd.ne'
  have hnn : ‖n‖ = 1 := by
    rw [hn, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hd.le,
      div_self hd.ne']
  set ℓ : ℂ → ℝ := fun z => ((z - p 0) * conj n).re with hℓ
  have hℓ0 : ℓ (p 0) = 0 := by simp [hℓ]
  have hℓ2 : ℓ (p 2) = 0 := by
    simp only [hℓ, hn]
    rw [map_div₀, map_mul, conj_I, conj_ofReal]
    have : (p 2 - p 0) * (-I * conj (p 2 - p 0) / (‖p 2 - p 0‖ : ℂ)) =
        ((-‖p 2 - p 0‖ : ℝ) : ℂ) * I := by
      have h3 : (p 2 - p 0) * conj (p 2 - p 0) = (‖p 2 - p 0‖ : ℂ) ^ 2 := by
        rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
      field_simp
      push_cast
      linear_combination -h3
    rw [this]; simp
  have line : ∀ z, ℓ z = 0 → ∃ s : ℝ, z = p 0 + (s : ℂ) * (p 2 - p 0) := by
    intro z hz
    refine ⟨((z - p 0) * conj (p 2 - p 0)).re / ‖p 2 - p 0‖ ^ 2, ?_⟩
    have h1 : ((z - p 0) * conj (p 2 - p 0)).im = 0 := by
      have : (z - p 0) * conj n = ((‖p 2 - p 0‖⁻¹ : ℝ) : ℂ) *
          (-I * ((z - p 0) * conj (p 2 - p 0))) := by
        rw [hn, map_div₀, map_mul, conj_I, conj_ofReal]; push_cast; field_simp
      simp only [hℓ] at hz
      rw [this, re_ofReal_mul] at hz
      have h2 := (mul_eq_zero.1 hz).resolve_left (inv_ne_zero hd.ne')
      simpa using h2
    have h2 : (z - p 0) * conj (p 2 - p 0) = (((z - p 0) * conj (p 2 - p 0)).re : ℂ) := by
      exact Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im]; exact h1)
    have h3 : (p 2 - p 0) * conj (p 2 - p 0) = (‖p 2 - p 0‖ : ℂ) ^ 2 := by
      rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
    push_cast
    rw [← h2, div_mul_eq_mul_div, mul_assoc, mul_comm (conj (p 2 - p 0)), h3,
      mul_div_assoc, div_self (pow_ne_zero 2 hdc)]
    ring
  -- a point of the circle on the line is one of the two ends
  have ends : ∀ z, ‖z‖ = 1 → ℓ z = 0 → z = p 0 ∨ z = p 2 := by
    intro z hz h0
    obtain ⟨s, hs⟩ := line z h0
    have h1 : normSq z = 1 := by rw [normSq_eq_norm_sq, hz]; norm_num
    have h2 : normSq (p 0) = 1 := by rw [normSq_eq_norm_sq, h.norm_eq]; norm_num
    have h3 : normSq (p 2) = 1 := by rw [normSq_eq_norm_sq, h.norm_eq]; norm_num
    have h4 : normSq (p 2 - p 0) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 h02.symm)).ne'
    have h5 : s * (s - 1) * normSq (p 2 - p 0) = 0 := by
      rw [hs] at h1
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re,
        sub_im] at h1 h2 h3 ⊢
      linear_combination h1 - (1 - s) * h2 - s * h3
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right h4) with h6 | h6
    · left; rw [hs, h6]; simp
    · right; rw [hs, sub_eq_zero.1 h6]; simp
  have hne1 : ℓ (p 1) ≠ 0 := fun h0 => by
    rcases ends _ (h.norm_eq 1) h0 with e | e
    · exact h.ne 1 0 (by decide) e
    · exact h.ne 1 2 (by decide) e
  have hne3 : ℓ (p 3) ≠ 0 := fun h0 => by
    rcases ends _ (h.norm_eq 3) h0 with e | e
    · exact h.ne 3 0 (by decide) e
    · exact h.ne 3 2 (by decide) e
  -- a connected part of the circle off the line does not contain both `p 1` and `p 3`
  have sep : ∀ J : Set ℂ, IsPreconnected J → (∀ z ∈ J, ‖z‖ = 1 ∧ ℓ z ≠ 0) → p 1 ∈ J → p 3 ∈ J →
      False := by
    intro J hJ hJ' h1 h3
    have h4 := isPreconnected_closed_iff.1 hJ (S 1 ∪ S 2) (S 3 ∪ S 0)
      ((h.closed 1).union (h.closed 2)) ((h.closed 3).union (h.closed 0))
      (fun z hz => by
        obtain ⟨i, hi⟩ := h.cover z (hJ' z hz).1
        fin_cases i
        · exact Or.inr (Or.inr hi)
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hi)
        · exact Or.inr (Or.inl hi))
      ⟨p 1, h1, Or.inl (h.mem 1).1⟩ ⟨p 3, h3, Or.inl (h.mem 3).1⟩
    obtain ⟨z, hz, h5, h6⟩ := h4
    have h7 := (hJ' z hz).2
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
    · have : z ∈ S 1 ∩ S (1 + 2) := ⟨h5, h6⟩
      rw [h.opp 1] at this; exact this
    · have : z ∈ S 0 ∩ S (0 + 1) := ⟨h6, h5⟩
      rw [h.meet 0] at this; exact h7 (by rw [this]; exact hℓ0)
    · have : z ∈ S 2 ∩ S (2 + 1) := ⟨h5, h6⟩
      rw [h.meet 2] at this; exact h7 (by rw [this]; exact hℓ2)
    · have : z ∈ S 0 ∩ S (0 + 2) := ⟨h6, h5⟩
      rw [h.opp 0] at this; exact this
  have hsign : ℓ (p 1) * ℓ (p 3) < 0 := by
    by_contra hc
    push Not at hc
    have hb : |(p 0 * conj n).re| ≤ 1 := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj, hnn, h.norm_eq, one_mul]
    have eℓ : ∀ z, ℓ z = (z * conj n).re - (p 0 * conj n).re := fun z => by
      simp only [hℓ]; rw [sub_mul, sub_re]
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · have h3 : ℓ (p 3) < 0 := lt_of_le_of_ne (by nlinarith) hne3
      refine sep _ (isPreconnected_halfCircle (-n) (by rwa [norm_neg]) (-(p 0 * conj n).re)
        (by linarith [(abs_le.1 hb).2])) (fun z hz => ⟨hz.1, ?_⟩) ⟨h.norm_eq 1, ?_⟩
        ⟨h.norm_eq 3, ?_⟩
      · have := hz.2; rw [map_neg, mul_neg, neg_re] at this; rw [eℓ]; intro h; linarith
      · rw [map_neg, mul_neg, neg_re]; rw [eℓ] at h1; linarith
      · rw [map_neg, mul_neg, neg_re]; rw [eℓ] at h3; linarith
    · have h3 : 0 < ℓ (p 3) := lt_of_le_of_ne (by nlinarith) (Ne.symm hne3)
      refine sep _ (isPreconnected_halfCircle n hnn (p 0 * conj n).re
        (abs_le.1 hb).1) (fun z hz => ⟨hz.1, ?_⟩) ⟨h.norm_eq 1, ?_⟩ ⟨h.norm_eq 3, ?_⟩
      · have := hz.2; rw [eℓ]; intro h; linarith
      · rw [eℓ] at h1; linarith
      · rw [eℓ] at h3; linarith
  -- the crossing point
  set s : ℝ := ℓ (p 1) / (ℓ (p 1) - ℓ (p 3)) with hs
  have hdiff : ℓ (p 1) - ℓ (p 3) ≠ 0 := fun e => by
    have : ℓ (p 1) = ℓ (p 3) := sub_eq_zero.1 e
    rw [this] at hsign; nlinarith [mul_self_nonneg (ℓ (p 3))]
  have hs01 : 0 < s ∧ s < 1 := by
    rcases lt_or_gt_of_ne hne1 with h1 | h1
    · have h3 : 0 < ℓ (p 3) := by by_contra h; push Not at h; nlinarith
      constructor
      · exact div_pos_of_neg_of_neg h1 (by linarith)
      · rw [hs, div_lt_one_of_neg (by linarith)]; linarith
    · have h3 : ℓ (p 3) < 0 := by by_contra h; push Not at h; nlinarith
      constructor
      · exact div_pos h1 (by linarith)
      · rw [hs, div_lt_one (by linarith)]; linarith
  let κ : ℂ := p 1 + (s : ℂ) * (p 3 - p 1)
  have hκℓ : ℓ κ = 0 := by
    have : ℓ κ = ℓ (p 1) + s * (ℓ (p 3) - ℓ (p 1)) := by
      simp only [hℓ, κ, mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im]
      ring
    rw [this, hs]; field_simp; ring
  refine ⟨κ, ?_, ?_, chord_eq (h.norm_eq 1) (h.norm_eq 3) rfl⟩
  · have h1 := (strictConvex_closedBall ℝ (0 : ℂ) 1) (x := p 1) (y := p 3)
      (by simp [h.norm_eq]) (by simp [h.norm_eq]) h13 (sub_pos.2 hs01.2) hs01.1 (by ring)
    have h2 : (1 - s) • p 1 + s • p 3 = κ := by
      show (1 - s) • p 1 + s • p 3 = p 1 + (s : ℂ) * (p 3 - p 1)
      rw [real_smul, real_smul]; push_cast; ring
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, h2] at h1
  · obtain ⟨r, hr⟩ := line κ hκℓ
    exact chord_eq (h.norm_eq 0) (h.norm_eq 2) hr

end Sides
end CriticalFK.P30
