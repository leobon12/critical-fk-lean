import CriticalFK.P144Blow

/-! Opening the tangent disks: along each ray from a tangency point the part inside the
disk of radius `2r` is pushed linearly into the part outside the disk of radius `r`. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P144
namespace Comb
variable (C : Comb)

/-- Sine of the direction of approach. -/
def sn (p : ℂ × (ℕ → ℝ)) (n : ℕ) : ℝ := √(1 - p.2 n ^ 2)

/-- Unit vector of the direction of approach. -/
def dir (p : ℂ × (ℕ → ℝ)) (n : ℕ) : ℂ := ⟨p.2 n, sn p n⟩

def push (p : ℂ × (ℕ → ℝ)) (n : ℕ) : ℂ :=
  (max 0 (2 * C.r n * sn p n - ‖p.1 - C.x n‖ / 2) : ℝ) * dir p n

def F (p : ℂ × (ℕ → ℝ)) : ℂ := p.1 + ∑' n, C.push p n

variable {C}
variable {p q : ℂ × (ℕ → ℝ)}

theorem sn_nonneg (n : ℕ) : 0 ≤ sn p n := Real.sqrt_nonneg _

theorem sn_sq (hp : p ∈ C.Blow) (n : ℕ) : sn p n ^ 2 = 1 - p.2 n ^ 2 :=
  Real.sq_sqrt (by nlinarith [(hp.2.1 n).1, (hp.2.1 n).2])

theorem sn_le (n : ℕ) : sn p n ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (p.2 n)])

theorem norm_dir (hp : p ∈ C.Blow) (n : ℕ) : ‖dir p n‖ = 1 := by
  have h := Complex.sq_norm (dir p n)
  rw [Complex.normSq_apply] at h
  simp only [dir] at h ⊢
  have h2 := sn_sq hp n
  have : ‖(⟨p.2 n, sn p n⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp this

theorem push_bound (hp : p ∈ C.Blow) (n : ℕ) : ‖C.push p n‖ ≤ 2 * C.r n := by
  rw [push, norm_mul, norm_dir hp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left _ _)]
  apply max_le (by linarith [C.r_nonneg n])
  nlinarith [C.r_nonneg n, sn_le (p := p) n, norm_nonneg (p.1 - C.x n)]

theorem continuousOn_F : ContinuousOn C.F C.Blow := by
  apply ContinuousOn.add continuous_fst.continuousOn
  apply continuousOn_tsum (u := fun n => 2 * C.r n) (fun n => ?_) (C.sr.mul_left 2)
    fun n p hp => push_bound hp n
  have h1 : Continuous fun p : ℂ × (ℕ → ℝ) => p.2 n := (continuous_apply n).comp continuous_snd
  have h2 : Continuous fun p : ℂ × (ℕ → ℝ) => sn p n := by unfold sn; fun_prop
  have h3 : Continuous fun p : ℂ × (ℕ → ℝ) => dir p n := by
    have : (fun p : ℂ × (ℕ → ℝ) => dir p n) =
        fun p => ((p.2 n : ℝ) : ℂ) + (sn p n : ℝ) * Complex.I := by
      ext p
      apply Complex.ext <;> simp [dir]
    rw [this]; fun_prop
  unfold push
  fun_prop

/-- Polar form around an active point. -/
theorem polar (hp : p ∈ C.Blow) {n : ℕ} (hn : n ∈ C.act) :
    p.1 = C.x n + (‖p.1 - C.x n‖ : ℝ) * dir p n ∧ sn p n * ‖p.1 - C.x n‖ = p.1.im := by
  have h1 := hp.2.2.1 n hn
  have h2 := sn_sq hp n
  have h3 := Complex.sq_norm (p.1 - C.x n)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at h3
  have h4 : sn p n * ‖p.1 - C.x n‖ = p.1.im := by
    have hs := sn_nonneg (p := p) n
    have hρ := norm_nonneg (p.1 - C.x n)
    apply (sq_eq_sq₀ (mul_nonneg hs hρ) hp.1.2).mp
    rw [mul_pow, h2]
    have : p.2 n ^ 2 * ‖p.1 - C.x n‖ ^ 2 = (p.1.re - C.x n) ^ 2 := by rw [← mul_pow, h1]
    nlinarith
  refine ⟨?_, h4⟩
  apply Complex.ext
  · simp only [dir, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    linarith
  · simp only [dir, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]
    linarith

theorem big_of_push (hp : p ∈ C.Blow) {n : ℕ} (hn : n ∈ C.act)
    (h : ‖p.1 - C.x n‖ < 4 * C.r n * sn p n) :
    ‖p.1 - C.x n‖ ^ 2 ≤ 4 * C.r n * p.1.im := by
  rw [← (polar hp hn).2]
  nlinarith [norm_nonneg (p.1 - C.x n)]

theorem push_zero {n : ℕ} (h : n ∈ C.act → 4 * C.r n * sn p n ≤ ‖p.1 - C.x n‖) :
    C.push p n = 0 := by
  have : 2 * C.r n * sn p n - ‖p.1 - C.x n‖ / 2 ≤ 0 := by
    by_cases hn : n ∈ C.act
    · linarith [h hn]
    · rw [C.hr0 n hn]; nlinarith [norm_nonneg (p.1 - C.x n)]
  rw [push, max_eq_left this]
  simp

theorem F_id (h : ∀ n ∈ C.act, 4 * C.r n * sn p n ≤ ‖p.1 - C.x n‖) : C.F p = p.1 := by
  have : ∀ n, C.push p n = 0 := fun n => push_zero (h n)
  simp [F, this]

theorem F_push (hp : p ∈ C.Blow) {n : ℕ} (hn : n ∈ C.act)
    (h : ‖p.1 - C.x n‖ < 4 * C.r n * sn p n) :
    C.F p = C.x n + (‖p.1 - C.x n‖ / 2 + 2 * C.r n * sn p n : ℝ) * dir p n := by
  have h1 : ∀ m, m ≠ n → C.push p m = 0 := by
    intro m hm
    apply push_zero
    intro hma
    by_contra hc
    exact C.sep n hn m hma (Ne.symm hm) p.1 (big_of_push hp hn h)
      (big_of_push hp hma (not_le.mp hc))
  rw [F, tsum_eq_single n h1, push, max_eq_right (by linarith)]
  have h2 := (polar hp hn).1
  push_cast
  linear_combination h2

variable (C) in
/-- The upper half disk without the closed tangent disks. -/
def Reg : Set ℂ := {w | ‖w‖ < 1 ∧ 0 < w.im ∧ ∀ n ∈ C.act, 2 * C.r n * w.im < ‖w - C.x n‖ ^ 2}

theorem norm_ray (hp : p ∈ C.Blow) {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ‖(C.x n : ℂ) + (t : ℝ) * dir p n - C.x n‖ = t := by
  rw [add_sub_cancel_left, norm_mul, norm_dir hp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht]

theorem im_ray {n : ℕ} {t : ℝ} : ((C.x n : ℂ) + (t : ℝ) * dir p n).im = t * sn p n := by
  simp [dir]

theorem push_data (hp : p ∈ C.Blow) (hi : 0 < p.1.im) {n : ℕ} (hn : n ∈ C.act)
    (h : ‖p.1 - C.x n‖ < 4 * C.r n * sn p n) :
    0 < sn p n ∧ 0 < ‖p.1 - C.x n‖ ∧
      ‖C.F p - C.x n‖ = ‖p.1 - C.x n‖ / 2 + 2 * C.r n * sn p n ∧
      (C.F p).im = (‖p.1 - C.x n‖ / 2 + 2 * C.r n * sn p n) * sn p n := by
  have h2 := (polar hp hn).2
  have hs := sn_nonneg (p := p) n
  have hρ := norm_nonneg (p.1 - C.x n)
  have hr := C.hr n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne hs fun h0 => by rw [← h0] at h2; linarith
  · exact lt_of_le_of_ne hρ fun h0 => by rw [← h0] at h2; linarith
  · rw [F_push hp hn h, norm_ray hp (by positivity)]
  · rw [F_push hp hn h, im_ray]

theorem F_mem (hp : p ∈ C.Blow) (hi : 0 < p.1.im) (h1 : ‖p.1‖ < 1) : C.F p ∈ C.Reg := by
  by_cases hc : ∃ n ∈ C.act, ‖p.1 - C.x n‖ < 4 * C.r n * sn p n
  · obtain ⟨n, hn, h⟩ := hc
    obtain ⟨hs, hρ, e1, e2⟩ := push_data hp hi hn h
    have hr := C.hr n hn
    have hs1 := sn_le (p := p) n
    set t := ‖p.1 - C.x n‖ / 2 + 2 * C.r n * sn p n
    have ht1 : 2 * C.r n * sn p n < t := by simp only [t]; linarith
    have ht2 : t < 4 * C.r n * sn p n := by simp only [t]; linarith
    have ht0 : 0 < t := by nlinarith [mul_pos hr hs]
    refine ⟨?_, by rw [e2]; positivity, fun m hm => ?_⟩
    · have h3 : ‖C.F p‖ ≤ ‖C.F p - C.x n‖ + ‖(C.x n : ℂ)‖ := by
        simpa using norm_add_le (C.F p - C.x n) (C.x n)
      rw [e1, Complex.norm_real, Real.norm_eq_abs] at h3
      nlinarith [C.inside n hn]
    · rcases eq_or_ne m n with rfl | hmn
      · rw [e1, e2]; nlinarith
      · by_contra hc
        refine C.sep n hn m hm (Ne.symm hmn) (C.F p) (by rw [e1, e2]; nlinarith) ?_
        have : 0 < (C.F p).im := by rw [e2]; positivity
        nlinarith [C.hr m hm, mul_pos (C.hr m hm) this]
  · push Not at hc
    rw [F_id hc]
    refine ⟨h1, hi, fun n hn => ?_⟩
    have h2 := (polar hp hn).2
    have hr := C.hr n hn
    have hρ : 0 < ‖p.1 - C.x n‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0] at h2; linarith
    have := hc n hn
    calc 2 * C.r n * p.1.im < 4 * C.r n * p.1.im := by nlinarith
      _ = (4 * C.r n * sn p n) * ‖p.1 - C.x n‖ := by rw [← h2]; ring
      _ ≤ ‖p.1 - C.x n‖ ^ 2 := by nlinarith

theorem F_big (hp : p ∈ C.Blow) (hi : 0 < p.1.im) {n : ℕ} (hn : n ∈ C.act)
    (h : ‖p.1 - C.x n‖ < 4 * C.r n * sn p n) :
    ‖C.F p - C.x n‖ ^ 2 < 4 * C.r n * (C.F p).im := by
  obtain ⟨hs, hρ, e1, e2⟩ := push_data hp hi hn h
  have := mul_pos (C.hr n hn) hs
  rw [e1, e2]
  nlinarith

theorem id_big (hp : p ∈ C.Blow) {n : ℕ} (hn : n ∈ C.act)
    (h : 4 * C.r n * sn p n ≤ ‖p.1 - C.x n‖) : 4 * C.r n * p.1.im ≤ ‖p.1 - C.x n‖ ^ 2 := by
  rw [← (polar hp hn).2]
  nlinarith [norm_nonneg (p.1 - C.x n)]

theorem F_inj (hp : p ∈ C.Blow) (hq : q ∈ C.Blow) (hi : 0 < p.1.im) (hj : 0 < q.1.im)
    (h : C.F p = C.F q) : p = q := by
  have hz : p.1 = q.1 := by
    by_cases hc : ∃ n ∈ C.act, ‖p.1 - C.x n‖ < 4 * C.r n * sn p n
    · obtain ⟨n, hn, h1⟩ := hc
      have b1 := F_big hp hi hn h1
      by_cases hc' : ∃ n ∈ C.act, ‖q.1 - C.x n‖ < 4 * C.r n * sn q n
      · obtain ⟨m, hm, h2⟩ := hc'
        have b2 := F_big hq hj hm h2
        have hnm : n = m := by
          by_contra hne
          exact C.sep n hn m hm hne (C.F p) b1.le (by rw [h]; exact b2.le)
        subst hnm
        obtain ⟨hs, hρ, e1, e2⟩ := push_data hp hi hn h1
        obtain ⟨hs', hρ', e1', e2'⟩ := push_data hq hj hn h2
        have hr := C.hr n hn
        have ht : ‖p.1 - C.x n‖ / 2 + 2 * C.r n * sn p n =
            ‖q.1 - C.x n‖ / 2 + 2 * C.r n * sn q n := by rw [← e1, ← e1', h]
        have hsn : sn p n = sn q n := by
          rw [h, e2', ← ht] at e2
          exact (mul_left_cancel₀ (by positivity) e2).symm
        have hd : dir p n = dir q n := by
          have h3 := F_push hp hn h1
          rw [h, F_push hq hn h2, ← ht] at h3
          refine (mul_left_cancel₀ ?_ (add_left_cancel h3)).symm
          exact_mod_cast (show ‖p.1 - C.x n‖ / 2 + 2 * C.r n * sn p n ≠ 0 by positivity)
        have hρρ : ‖p.1 - C.x n‖ = ‖q.1 - C.x n‖ := by rw [hsn] at ht; linarith
        rw [(polar hp hn).1, (polar hq hn).1, hd, hρρ]
      · push Not at hc'
        have b2 := id_big hq hn (hc' n hn)
        rw [h, F_id hc'] at b1
        linarith
    · push Not at hc
      by_cases hc' : ∃ n ∈ C.act, ‖q.1 - C.x n‖ < 4 * C.r n * sn q n
      · obtain ⟨m, hm, h2⟩ := hc'
        have b2 := F_big hq hj hm h2
        have b1 := id_big hp hm (hc m hm)
        rw [← h, F_id hc] at b2
        linarith
      · push Not at hc'
        rwa [F_id hc, F_id hc'] at h
  rw [C.eq_lift hp fun n _ => C.ne_of_im hi n, C.eq_lift hq fun n _ => C.ne_of_im hj n, hz]

theorem F_surj {w : ℂ} (hw : w ∈ C.Reg) :
    ∃ p ∈ C.Blow, 0 < p.1.im ∧ ‖p.1‖ < 1 ∧ C.F p = w := by
  obtain ⟨h1, hi, hout⟩ := hw
  by_cases hc : ∃ n ∈ C.act, ‖w - C.x n‖ ^ 2 < 4 * C.r n * w.im
  · obtain ⟨n, hn, hb⟩ := hc
    have hr := C.hr n hn
    have hHD : w ∈ HD := ⟨h1.le, hi.le⟩
    have hl := C.lift_mem hHD
    set l : ℂ × (ℕ → ℝ) := (w, C.kap w) with hldef
    obtain ⟨p1, p2⟩ := polar hl hn
    change w = C.x n + (‖w - C.x n‖ : ℝ) * dir l n at p1
    change sn l n * ‖w - C.x n‖ = w.im at p2
    have hs0 := sn_nonneg (p := l) n
    have hs1 := sn_le (p := l) n
    have hw' := hout n hn
    have hρ : 0 < ‖w - C.x n‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0] at p2; linarith
    have hs : 0 < sn l n := lt_of_le_of_ne hs0 fun h0 => by rw [← h0] at p2; linarith
    set R := ‖w - C.x n‖ with hR
    have k1 : 2 * C.r n * sn l n < R := by rw [← p2] at hw'; nlinarith
    have k2 : R < 4 * C.r n * sn l n := by rw [← p2] at hb; nlinarith
    let t : ℝ := 2 * (R - 2 * C.r n * sn l n)
    have ht : 0 < t := by simp only [t]; linarith
    have ht4 : t < 4 * C.r n * sn l n := by simp only [t]; linarith
    let z : ℂ := C.x n + (t : ℝ) * dir l n
    have hzn : ‖z - C.x n‖ = t := norm_ray hl ht.le
    have hzi : z.im = t * sn l n := im_ray
    have hzi0 : 0 < z.im := by rw [hzi]; positivity
    have hz1 : ‖z‖ < 1 := by
      have h3 : ‖z‖ ≤ ‖z - C.x n‖ + ‖(C.x n : ℂ)‖ := by
        simpa using norm_add_le (z - C.x n) (C.x n)
      rw [hzn, Complex.norm_real, Real.norm_eq_abs] at h3
      nlinarith [C.inside n hn]
    have hm := C.lift_mem (z := z) ⟨hz1.le, hzi0.le⟩
    have hkap : C.kap z n = l.2 n := by
      simp only [kap, ite_eq_left hn]
      rw [hzn, div_eq_iff ht.ne']
      simp [z, dir]
      ring
    have hsn : sn (z, C.kap z) n = sn l n := by simp only [sn]; rw [hkap]
    have hdir : dir (z, C.kap z) n = dir l n := by
      simp only [dir]; rw [hkap, hsn]
    refine ⟨(z, C.kap z), hm, hzi0, hz1, ?_⟩
    rw [F_push hm hn (by
      show ‖z - C.x n‖ < _
      rw [hzn, hsn]; exact ht4), hdir, hsn]
    show (C.x n : ℂ) + ((‖z - C.x n‖ / 2 + 2 * C.r n * sn l n : ℝ) : ℂ) * dir l n = w
    rw [hzn, show t / 2 + 2 * C.r n * sn l n = R by simp only [t]; ring]
    exact p1.symm
  · push Not at hc
    have hm := C.lift_mem (z := w) ⟨h1.le, hi.le⟩
    refine ⟨(w, C.kap w), hm, hi, h1, F_id fun n hn => ?_⟩
    have h2 := (polar hm hn).2
    have h3 := hc n hn
    show 4 * C.r n * sn (w, C.kap w) n ≤ ‖w - C.x n‖
    change sn (w, C.kap w) n * ‖w - C.x n‖ = w.im at h2
    have hρ : 0 < ‖w - C.x n‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      rw [← h0] at h2; linarith
    rw [← h2] at h3
    by_contra hh
    nlinarith

/-! ### Boundary values -/

theorem F_outer (h : ‖p.1‖ = 1) : C.F p = p.1 := by
  apply F_id
  intro n hn
  have h3 : ‖p.1‖ ≤ ‖p.1 - C.x n‖ + ‖(C.x n : ℂ)‖ := by
    simpa using norm_add_le (p.1 - C.x n) (C.x n)
  rw [h, Complex.norm_real, Real.norm_eq_abs] at h3
  nlinarith [C.inside n hn, C.hr n hn, sn_le (p := p) n]

theorem F_tip (hp : p ∈ C.Blow) {n : ℕ} (hn : n ∈ C.act) (h : p.1 = C.x n) :
    C.F p = C.x n + (2 * C.r n * sn p n : ℝ) * dir p n := by
  have hρ : ‖p.1 - C.x n‖ = 0 := by rw [h]; simp
  rcases (sn_nonneg (p := p) n).eq_or_lt with hs | hs
  · rw [F_id, h, ← hs]
    · simp
    · intro m hm
      rcases eq_or_ne m n with rfl | hmn
      · rw [← hs, mul_zero]; exact norm_nonneg _
      · have h2 := (polar hp hm).2
        have hne : ‖p.1 - C.x m‖ ≠ 0 := by
          rw [h, norm_ne_zero_iff, sub_ne_zero]
          intro he
          exact hmn (C.x_inj hm hn (by exact_mod_cast he.symm))
        have : p.1.im = 0 := by rw [h]; simp
        rw [this] at h2
        rw [(mul_eq_zero.mp h2).resolve_right hne, mul_zero]
        exact norm_nonneg _
  · have hr := C.hr n hn
    rw [F_push hp hn (by rw [hρ]; positivity), hρ]
    norm_num

theorem F_real (hp : p ∈ C.Blow) (hi : p.1.im = 0) (h : ∀ n ∈ C.act, p.1 ≠ C.x n) :
    C.F p = p.1 := by
  apply F_id
  intro n hn
  have h2 := (polar hp hn).2
  rw [hi] at h2
  rw [(mul_eq_zero.mp h2).resolve_right (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h n hn))), mul_zero]
  exact norm_nonneg _

theorem F_boundary (hp : p ∈ C.Blow) (h : ‖p.1‖ = 1 ∨ p.1.im = 0) : C.F p ∉ C.Reg := by
  rintro ⟨h1, h2, h3⟩
  rcases h with h | h
  · rw [F_outer h] at h1; linarith
  · by_cases hc : ∃ n ∈ C.act, p.1 = C.x n
    · obtain ⟨n, hn, hx⟩ := hc
      have h4 := h3 n hn
      have hr := C.hr n hn
      have hs := sn_nonneg (p := p) n
      rw [F_tip hp hn hx, norm_ray hp (by positivity), im_ray] at h4
      nlinarith
    · push Not at hc
      rw [F_real hp h hc] at h2; linarith

end Comb
end CriticalFK.P144
