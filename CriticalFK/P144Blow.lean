import CriticalFK.P144HalfDisk
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The closed half disk blown up at the tangency points: a point over a tangency
remembers the cosine of its direction of approach. On this compact space both the
label function and the map opening the tangent disks are uniformly convergent sums. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P144

/-- Tangencies `x n` with small radius `r n` and aperture length `d n`; the disks of
twice the radius are disjoint and inside the unit disk. -/
structure Comb where
  T : ℝ
  x : ℕ → ℝ
  r : ℕ → ℝ
  d : ℕ → ℝ
  act : Set ℕ
  hT : 0 < T
  hr : ∀ n ∈ act, 0 < r n
  hd : ∀ n ∈ act, 0 < d n
  hr0 : ∀ n ∉ act, r n = 0
  hd0 : ∀ n ∉ act, d n = 0
  sr : Summable r
  sd : Summable d
  inside : ∀ n ∈ act, |x n| + 4 * r n < 1
  sep : ∀ n ∈ act, ∀ m ∈ act, n ≠ m → ∀ z : ℂ,
    ‖z - x n‖ ^ 2 ≤ 4 * r n * z.im → ‖z - x m‖ ^ 2 ≤ 4 * r m * z.im → False

theorem cos_mono_aux {a b ρ σ ξ η y : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (a2 : a ≤ 1)
    (h1 : a * ρ = ξ) (h2 : b * σ = η) (n1 : ρ ^ 2 = ξ ^ 2 + y ^ 2) (n2 : σ ^ 2 = η ^ 2 + y ^ 2)
    (h0 : 0 ≤ ξ) (h : ξ < η) : a ≤ b := by
  have hη : 0 < η := by linarith
  have hσ : 0 < σ := by
    rcases hσ.eq_or_lt with h | h
    · rw [← h, mul_zero] at h2; linarith
    · exact h
  have hb : 0 < b := by
    by_contra hb
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) hσ.le
    linarith
  rcases hρ.eq_or_lt with h' | hρ
  · rw [← h'] at n1
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg ξ, sq_nonneg y]
    rw [hy, add_zero] at n2
    have hs : σ = η := by
      have := abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp n2)
      rwa [abs_of_pos hσ, abs_of_pos hη] at this
    rw [hs] at h2
    have : b = 1 := mul_right_cancel₀ hη.ne' (by linarith)
    linarith
  · have h3 : ξ ^ 2 ≤ η ^ 2 := by nlinarith
    have h4 : ξ ^ 2 * σ ^ 2 ≤ η ^ 2 * ρ ^ 2 := by
      rw [n1, n2]
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg y)
      linarith
    have h5 : a ^ 2 * (ρ ^ 2 * σ ^ 2) ≤ b ^ 2 * (ρ ^ 2 * σ ^ 2) := by
      calc _ = ξ ^ 2 * σ ^ 2 := by rw [← h1]; ring
        _ ≤ η ^ 2 * ρ ^ 2 := h4
        _ = _ := by rw [← h2]; ring
    exact (abs_le_of_sq_le_sq' (le_of_mul_le_mul_right h5 (by positivity)) hb.le).2

/-- The cosine of the direction from a point of the line increases along horizontals. -/
theorem cos_mono {a b ρ σ ξ η y : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (a2 : a ≤ 1)
    (b1 : -1 ≤ b)
    (h1 : a * ρ = ξ) (h2 : b * σ = η) (n1 : ρ ^ 2 = ξ ^ 2 + y ^ 2) (n2 : σ ^ 2 = η ^ 2 + y ^ 2)
    (h : ξ < η) : a ≤ b := by
  rcases le_total 0 ξ with s | s
  · exact cos_mono_aux hρ hσ a2 h1 h2 n1 n2 s h
  · rcases le_total 0 η with t | t
    · rcases hρ.eq_or_lt with h' | hρ
      · have : ξ = 0 := by rw [← h1, ← h', mul_zero]
        exact cos_mono_aux hρ hσ a2 h1 h2 n1 n2 this.ge h
      · have ha : a ≤ 0 := by
          by_contra hc
          have := mul_pos (not_le.mp hc) hρ
          linarith
        rcases hσ.eq_or_lt with h' | hσ
        · have h0 : -η = 0 := by rw [← h2, ← h']; ring
          have := cos_mono_aux (a := -b) (b := -a) (ξ := -η) (η := -ξ) (y := y) hσ hρ.le
            (by linarith) (by rw [← h2]; ring) (by rw [← h1]; ring) (by rw [n2]; ring)
            (by rw [n1]; ring) h0.ge (by linarith)
          linarith
        · have hb : 0 ≤ b := by
            by_contra hc
            have := mul_neg_of_neg_of_pos (not_le.mp hc) hσ
            linarith
          linarith
    · have := cos_mono_aux (a := -b) (b := -a) (ξ := -η) (η := -ξ) (y := y) hσ hρ
        (by linarith) (by rw [← h2]; ring) (by rw [← h1]; ring) (by rw [n2]; ring)
        (by rw [n1]; ring) (by linarith) (by linarith)
      linarith

namespace Comb
variable (C : Comb)

theorem r_nonneg (n : ℕ) : 0 ≤ C.r n := by
  by_cases h : n ∈ C.act
  · exact (C.hr n h).le
  · rw [C.hr0 n h]

theorem d_nonneg (n : ℕ) : 0 ≤ C.d n := by
  by_cases h : n ∈ C.act
  · exact (C.hd n h).le
  · rw [C.hd0 n h]

theorem x_inj {n m : ℕ} (hn : n ∈ C.act) (hm : m ∈ C.act) (h : C.x n = C.x m) : n = m := by
  by_contra hne
  exact C.sep n hn m hm hne (C.x n) (by simp) (by simp [h])

theorem x_lt (n : ℕ) (hn : n ∈ C.act) : |C.x n| < 1 := by
  linarith [C.inside n hn, C.hr n hn]

/-- Total label length. -/
def L : ℝ := 1 + C.T + ∑' n, C.d n

theorem one_lt_L : 1 < C.L := by
  have : 0 ≤ ∑' n, C.d n := tsum_nonneg C.d_nonneg
  unfold L
  linarith [C.hT]

def Blow : Set (ℂ × (ℕ → ℝ)) := {p | p.1 ∈ HD ∧ (∀ n, p.2 n ∈ Icc (-1 : ℝ) 1) ∧
  (∀ n ∈ C.act, p.2 n * ‖p.1 - C.x n‖ = p.1.re - C.x n) ∧ ∀ n ∉ C.act, p.2 n = 0}

theorem compact_blow : IsCompact C.Blow := by
  apply (HD_compact.prod (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ).of_isClosed_subset
  · have hc (n : ℕ) : Continuous fun p : ℂ × (ℕ → ℝ) => p.2 n :=
      (continuous_apply n).comp continuous_snd
    have he : C.Blow = Prod.fst ⁻¹' HD ∩ ((⋂ n, {p : ℂ × (ℕ → ℝ) | p.2 n ∈ Icc (-1 : ℝ) 1}) ∩
        ((⋂ n, ⋂ _ : n ∈ C.act, {p : ℂ × (ℕ → ℝ) | p.2 n * ‖p.1 - C.x n‖ = p.1.re - C.x n}) ∩
          ⋂ n, ⋂ _ : n ∉ C.act, {p : ℂ × (ℕ → ℝ) | p.2 n = 0})) := by
      ext p; simp [Blow]
    rw [he]
    refine (HD_compact.isClosed.preimage continuous_fst).inter (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun n => isClosed_Icc.preimage (hc n)
    · refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq ?_ ?_
      · exact (hc n).mul (by fun_prop)
      · exact (Complex.continuous_re.comp continuous_fst).sub continuous_const
    · exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq (hc n) continuous_const
  · intro p hp
    exact ⟨hp.1, fun n _ => hp.2.1 n⟩

/-- Direction cosines of an ordinary point. -/
def kap (z : ℂ) (n : ℕ) : ℝ := if n ∈ C.act then (z.re - C.x n) / ‖z - C.x n‖ else 0

theorem lift_mem {z : ℂ} (hz : z ∈ HD) : (z, C.kap z) ∈ C.Blow := by
  have habs (n : ℕ) : |z.re - C.x n| ≤ ‖z - C.x n‖ := by
    simpa using Complex.abs_re_le_norm (z - C.x n)
  refine ⟨hz, fun n => ?_, fun n hn => ?_, fun n hn => ite_eq_right hn⟩
  · by_cases hn : n ∈ C.act
    · simp only [kap, ite_eq_left hn]
      rw [mem_Icc, ← abs_le, abs_div, abs_norm]
      exact div_le_one_of_le₀ (habs n) (norm_nonneg _)
    · simp [kap, hn]
  · simp only [kap, ite_eq_left hn]
    rcases eq_or_ne ‖z - C.x n‖ 0 with h | h
    · have := habs n
      rw [h] at this ⊢
      simp only [mul_zero]
      exact (abs_nonpos_iff.mp this).symm
    · exact div_mul_cancel₀ _ h

theorem eq_kap {p : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) {n : ℕ} (h : n ∈ C.act → p.1 ≠ C.x n) :
    p.2 n = C.kap p.1 n := by
  by_cases hn : n ∈ C.act
  · have : ‖p.1 - C.x n‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h hn))
    simp only [kap, ite_eq_left hn]
    rw [eq_div_iff this]
    exact hp.2.2.1 n hn
  · rw [hp.2.2.2 n hn, kap, ite_eq_right hn]

theorem eq_lift {p : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) (h : ∀ n ∈ C.act, p.1 ≠ C.x n) :
    p = (p.1, C.kap p.1) :=
  Prod.ext rfl (funext fun n => C.eq_kap hp (h n))

theorem ne_of_im {z : ℂ} (h : 0 < z.im) (n : ℕ) : z ≠ C.x n := by
  intro he; rw [he] at h; simp at h

theorem ne_of_norm {z : ℂ} (h : ‖z‖ = 1) (n : ℕ) (hn : n ∈ C.act) : z ≠ C.x n := by
  intro he
  have := C.x_lt n hn
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-! ### The label function -/

def U (p : ℂ × (ℕ → ℝ)) : ℝ := 1 + (p.1.re + 1) * C.T / 2 + ∑' n, C.d n * ((1 + p.2 n) / 2)

theorem term_bound {p : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) (n : ℕ) :
    0 ≤ C.d n * ((1 + p.2 n) / 2) ∧ C.d n * ((1 + p.2 n) / 2) ≤ C.d n := by
  have h := hp.2.1 n
  have hd := C.d_nonneg n
  exact ⟨mul_nonneg hd (by linarith [h.1]), mul_le_of_le_one_right hd (by linarith [h.2])⟩

theorem summable_label {p : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) :
    Summable fun n => C.d n * ((1 + p.2 n) / 2) :=
  C.sd.of_nonneg_of_le (fun n => (C.term_bound hp n).1) fun n => (C.term_bound hp n).2

theorem continuousOn_U : ContinuousOn C.U C.Blow := by
  apply ContinuousOn.add (Continuous.continuousOn (by fun_prop))
  apply continuousOn_tsum (u := C.d) (fun n => Continuous.continuousOn (by fun_prop)) C.sd
  intro n p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (C.term_bound hp n).1]
  exact (C.term_bound hp n).2

theorem kap_mono {p q : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) (hq : q ∈ C.Blow)
    (him : p.1.im = q.1.im) (hre : p.1.re < q.1.re) (n : ℕ) : p.2 n ≤ q.2 n := by
  by_cases hn : n ∈ C.act
  · have h1 := hp.2.2.1 n hn
    have h2 := hq.2.2.1 n hn
    have n1 := Complex.sq_norm (p.1 - C.x n)
    have n2 := Complex.sq_norm (q.1 - C.x n)
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at n1 n2
    have p1 := norm_nonneg (p.1 - C.x n)
    have p2 := norm_nonneg (q.1 - C.x n)
    have b1 := hp.2.1 n
    have b2 := hq.2.1 n
    rw [him] at n1
    exact cos_mono (y := q.1.im) p1 p2 b1.2 b2.1 h1 h2 (by rw [n1]; ring) (by rw [n2]; ring)
      (by linarith)
  · rw [hp.2.2.2 n hn, hq.2.2.2 n hn]

theorem U_lt {p q : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) (hq : q ∈ C.Blow)
    (him : p.1.im = q.1.im) (hre : p.1.re < q.1.re) : C.U p < C.U q := by
  have h1 : ∑' n, C.d n * ((1 + p.2 n) / 2) ≤ ∑' n, C.d n * ((1 + q.2 n) / 2) := by
    refine (C.summable_label hp).tsum_le_tsum (fun n => ?_) (C.summable_label hq)
    exact mul_le_mul_of_nonneg_left (by linarith [C.kap_mono hp hq him hre n]) (C.d_nonneg n)
  have h2 : (p.1.re + 1) * C.T / 2 < (q.1.re + 1) * C.T / 2 := by nlinarith [C.hT]
  unfold U
  linarith

theorem U_lt_same {p q : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) (hq : q ∈ C.Blow)
    (h : p.1 = q.1) {n : ℕ} (hn : n ∈ C.act) (hlt : p.2 n < q.2 n) : C.U p < C.U q := by
  have hz : p.1 = C.x n := by
    by_contra hne
    have h1 := C.eq_kap hp (n := n) fun _ => hne
    have h2 := C.eq_kap hq (n := n) fun _ => h ▸ hne
    rw [h1, h2, h] at hlt
    exact lt_irrefl _ hlt
  have hother : ∀ m, m ≠ n → p.2 m = q.2 m := by
    intro m hm
    have hne : m ∈ C.act → p.1 ≠ C.x m := fun hma he => hm (C.x_inj hma hn (by
      have := he.symm.trans hz
      exact_mod_cast this))
    rw [C.eq_kap hp hne, C.eq_kap hq (h ▸ hne), h]
  have h1 : ∑' n, C.d n * ((1 + p.2 n) / 2) < ∑' n, C.d n * ((1 + q.2 n) / 2) := by
    refine Summable.tsum_lt_tsum (i := n) (fun m => ?_) ?_ (C.summable_label hp)
      (C.summable_label hq)
    · by_cases hm : m = n
      · subst hm; exact mul_le_mul_of_nonneg_left (by linarith) (C.d_nonneg m)
      · rw [hother m hm]
    · exact mul_lt_mul_of_pos_left (by linarith) (C.hd n hn)
  unfold U
  rw [h]
  linarith

/-- On each horizontal line of the blown-up half disk the label determines the point. -/
theorem U_inj {p q : ℂ × (ℕ → ℝ)} (hp : p ∈ C.Blow) (hq : q ∈ C.Blow)
    (him : p.1.im = q.1.im) (h : C.U p = C.U q) : p = q := by
  have hz : p.1 = q.1 := by
    apply Complex.ext _ him
    rcases lt_trichotomy p.1.re q.1.re with hl | hl | hl
    · linarith [C.U_lt hp hq him hl]
    · exact hl
    · linarith [C.U_lt hq hp him.symm hl]
  refine Prod.ext hz (funext fun n => ?_)
  by_cases hn : n ∈ C.act
  · rcases lt_trichotomy (p.2 n) (q.2 n) with hl | hl | hl
    · linarith [C.U_lt_same hp hq hz hn hl]
    · exact hl
    · linarith [C.U_lt_same hq hp hz.symm hn hl]
  · rw [hp.2.2.2 n hn, hq.2.2.2 n hn]

end Comb
end CriticalFK.P144
