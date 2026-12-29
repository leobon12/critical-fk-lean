import CriticalFK.P144Open

/-! The label function, normalized on every horizontal chord, is a homeomorphism from the
blown-up half disk to the half disk. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P144
namespace Comb
variable (C : Comb)

def om (y : ℝ) : ℝ := √(1 - y ^ 2)
def lo (y : ℝ) : ℂ := ⟨-om y, y⟩
def hi (y : ℝ) : ℂ := ⟨om y, y⟩
def lif (z : ℂ) : ℂ × (ℕ → ℝ) := (z, C.kap z)
def Um (y : ℝ) : ℝ := C.U (C.lif (lo y))
def Up (y : ℝ) : ℝ := C.U (C.lif (hi y))

def wr (p : ℂ × (ℕ → ℝ)) : ℝ :=
  (2 * (C.U p - C.Um p.1.im) / (C.Up p.1.im - C.Um p.1.im) - 1) * om p.1.im
def W (p : ℂ × (ℕ → ℝ)) : ℂ := ⟨C.wr p, p.1.im⟩

variable {C} {p q : ℂ × (ℕ → ℝ)}

theorem om_nonneg (y : ℝ) : 0 ≤ om y := Real.sqrt_nonneg _

theorem om_continuous : Continuous om := by unfold om; fun_prop

theorem om_sq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : om y ^ 2 = 1 - y ^ 2 :=
  Real.sq_sqrt (by nlinarith [hy.1, hy.2])

theorem norm_mk {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
  have h1 := Complex.sq_norm (⟨a, b⟩ : ℂ)
  rw [Complex.normSq_mk] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h1]; linarith)

theorem norm_lo {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ‖lo y‖ = 1 :=
  norm_mk (by nlinarith [om_sq hy])

theorem norm_hi {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ‖hi y‖ = 1 :=
  norm_mk (by nlinarith [om_sq hy])

theorem lo_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : C.lif (lo y) ∈ C.Blow :=
  C.lift_mem ⟨(norm_lo hy).le, hy.1⟩

theorem hi_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : C.lif (hi y) ∈ C.Blow :=
  C.lift_mem ⟨(norm_hi hy).le, hy.1⟩

theorem sq_le_of_HD {z : ℂ} (hz : z ∈ HD) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have h1 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h1
  nlinarith [hz.1, norm_nonneg z]

theorem im_mem {z : ℂ} (hz : z ∈ HD) : z.im ∈ Icc (0 : ℝ) 1 :=
  ⟨hz.2, by nlinarith [sq_le_of_HD hz, sq_nonneg z.re, hz.2]⟩

theorem abs_re_le {z : ℂ} (hz : z ∈ HD) : |z.re| ≤ om z.im :=
  Real.abs_le_sqrt (by linarith [sq_le_of_HD hz])

theorem eq_lif_of_norm (hp : p ∈ C.Blow) (h : ‖p.1‖ = 1) : p = C.lif p.1 :=
  C.eq_lift hp (C.ne_of_norm h)

theorem Um_lt (hp : p ∈ C.Blow) (h : -om p.1.im < p.1.re) : C.Um p.1.im < C.U p :=
  C.U_lt (lo_mem (im_mem hp.1)) hp rfl h

theorem lt_Up (hp : p ∈ C.Blow) (h : p.1.re < om p.1.im) : C.U p < C.Up p.1.im :=
  C.U_lt hp (hi_mem (im_mem hp.1)) rfl h

theorem U_eq_Um (hp : p ∈ C.Blow) (h : p.1.re = -om p.1.im) : C.U p = C.Um p.1.im := by
  have hz : p.1 = lo p.1.im := Complex.ext h rfl
  have h1 := eq_lif_of_norm hp (by rw [hz]; exact norm_lo (im_mem hp.1))
  rw [h1, Um]; congr 1
  show C.lif p.1 = C.lif (lo p.1.im)
  rw [← hz]

theorem U_eq_Up (hp : p ∈ C.Blow) (h : p.1.re = om p.1.im) : C.U p = C.Up p.1.im := by
  have hz : p.1 = hi p.1.im := Complex.ext h rfl
  have h1 := eq_lif_of_norm hp (by rw [hz]; exact norm_hi (im_mem hp.1))
  rw [h1, Up]; congr 1
  show C.lif p.1 = C.lif (hi p.1.im)
  rw [← hz]

theorem Um_le (hp : p ∈ C.Blow) : C.Um p.1.im ≤ C.U p := by
  rcases (abs_le.mp (abs_re_le hp.1)).1.eq_or_lt with h | h
  · exact (U_eq_Um hp h.symm).ge
  · exact (Um_lt hp h).le

theorem le_Up (hp : p ∈ C.Blow) : C.U p ≤ C.Up p.1.im := by
  rcases (abs_le.mp (abs_re_le hp.1)).2.eq_or_lt with h | h
  · exact (U_eq_Up hp h).le
  · exact (lt_Up hp h).le

theorem Um_lt_Up {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (h : 0 < om y) : C.Um y < C.Up y :=
  C.U_lt (lo_mem hy) (hi_mem hy) rfl (show -om y < om y by linarith)

theorem abs_wr_le (hp : p ∈ C.Blow) : |C.wr p| ≤ om p.1.im := by
  rcases (om_nonneg p.1.im).eq_or_lt with h | h
  · simp [wr, ← h]
  · have h1 := Um_lt_Up (C := C) (im_mem hp.1) h
    have h2 : 0 < C.Up p.1.im - C.Um p.1.im := by linarith
    have h3 : 0 ≤ 2 * (C.U p - C.Um p.1.im) / (C.Up p.1.im - C.Um p.1.im) :=
      div_nonneg (by linarith [Um_le hp]) h2.le
    have h4 : 2 * (C.U p - C.Um p.1.im) / (C.Up p.1.im - C.Um p.1.im) ≤ 2 := by
      rw [div_le_iff₀ h2]; linarith [le_Up hp]
    rw [wr, abs_mul, abs_of_pos h]
    exact mul_le_of_le_one_left h.le (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem continuousOn_lif : ContinuousOn C.lif {z | ∀ n ∈ C.act, z ≠ C.x n} := by
  apply continuousOn_id.prodMk
  refine continuousOn_pi.mpr fun n => ?_
  by_cases hn : n ∈ C.act
  · simp only [kap, ite_eq_left hn]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz n hn))
  · simp only [kap, ite_eq_right hn]
    exact continuousOn_const

theorem continuous_lo : Continuous lo := by
  have : lo = fun y => ((-om y : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    ext y; apply Complex.ext <;> simp [lo]
  rw [this]; have := om_continuous; fun_prop

theorem continuous_hi : Continuous hi := by
  have : hi = fun y => ((om y : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    ext y; apply Complex.ext <;> simp [hi]
  rw [this]; have := om_continuous; fun_prop

theorem continuousOn_Um : ContinuousOn C.Um (Icc 0 1) :=
  C.continuousOn_U.comp (continuousOn_lif.comp continuous_lo.continuousOn
    fun _ hy n hn => C.ne_of_norm (norm_lo hy) n hn) fun _ hy => lo_mem hy

theorem continuousOn_Up : ContinuousOn C.Up (Icc 0 1) :=
  C.continuousOn_U.comp (continuousOn_lif.comp continuous_hi.continuousOn
    fun _ hy n hn => C.ne_of_norm (norm_hi hy) n hn) fun _ hy => hi_mem hy

theorem continuousOn_wr : ContinuousOn C.wr C.Blow := by
  have him : Continuous fun p : ℂ × (ℕ → ℝ) => p.1.im :=
    Complex.continuous_im.comp continuous_fst
  have h1 : ContinuousOn (fun p : ℂ × (ℕ → ℝ) => C.Um p.1.im) C.Blow :=
    continuousOn_Um.comp him.continuousOn fun p hp => im_mem hp.1
  have h2 : ContinuousOn (fun p : ℂ × (ℕ → ℝ) => C.Up p.1.im) C.Blow :=
    continuousOn_Up.comp him.continuousOn fun p hp => im_mem hp.1
  have ho : Continuous fun p : ℂ × (ℕ → ℝ) => om p.1.im := om_continuous.comp him
  intro p hp
  rcases (om_nonneg p.1.im).eq_or_lt with h | h
  · have h0 : C.wr p = 0 := by simp [wr, ← h]
    rw [ContinuousWithinAt, h0]
    apply squeeze_zero_norm' (a := fun p => om p.1.im)
    · filter_upwards [self_mem_nhdsWithin] with q hq using abs_wr_le hq
    · rw [h]; exact ho.continuousWithinAt
  · have h3 := Um_lt_Up (C := C) (im_mem hp.1) h
    refine ContinuousWithinAt.mul (ContinuousWithinAt.sub (ContinuousWithinAt.div
      (((C.continuousOn_U p hp).sub (h1 p hp)).const_mul 2) ((h2 p hp).sub (h1 p hp)) ?_)
      continuousWithinAt_const) ho.continuousWithinAt
    show C.Up p.1.im - C.Um p.1.im ≠ 0
    linarith

theorem continuousOn_W : ContinuousOn C.W C.Blow := by
  have : C.W = fun p => ((C.wr p : ℝ) : ℂ) + ((p.1.im : ℝ) : ℂ) * Complex.I := by
    ext p; apply Complex.ext <;> simp [W]
  rw [this]
  exact (Complex.continuous_ofReal.comp_continuousOn continuousOn_wr).add
    (Continuous.continuousOn (by fun_prop))

theorem mk_mem {a y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (h : |a| ≤ om y) : (⟨a, y⟩ : ℂ) ∈ HD := by
  refine ⟨?_, hy.1⟩
  have h1 := Complex.sq_norm (⟨a, y⟩ : ℂ)
  rw [Complex.normSq_mk] at h1
  have h2 : a ^ 2 ≤ om y ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rw [om_sq hy] at h2
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h1]; linarith)

theorem W_mem (hp : p ∈ C.Blow) : C.W p ∈ HD := mk_mem (im_mem hp.1) (abs_wr_le hp)

theorem W_outer (hp : p ∈ C.Blow) (h : ‖p.1‖ = 1) : C.W p = p.1 := by
  refine Complex.ext ?_ rfl
  show C.wr p = p.1.re
  have h1 := Complex.sq_norm p.1
  rw [Complex.normSq_apply, h] at h1
  have h2 : p.1.re ^ 2 = om p.1.im ^ 2 := by rw [om_sq (im_mem hp.1)]; linarith
  rcases (om_nonneg p.1.im).eq_or_lt with h0 | h0
  · rw [← h0] at h2
    have : p.1.re = 0 := by nlinarith
    simp [wr, ← h0, this]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
    · have h4 := Um_lt_Up (C := C) (im_mem hp.1) h0
      have h5 : C.Up p.1.im - C.Um p.1.im ≠ 0 := by linarith
      rw [wr, U_eq_Up hp h3, mul_div_assoc, div_self h5, h3]; ring
    · rw [wr, U_eq_Um hp h3, h3]; ring

theorem om_pos_of_lt {p : ℂ × (ℕ → ℝ)} (h : ‖p.1‖ < 1) : |p.1.re| < om p.1.im := by
  apply Real.lt_sqrt_of_sq_lt
  have h1 := Complex.sq_norm p.1
  rw [Complex.normSq_apply] at h1
  rw [sq_abs]
  nlinarith [norm_nonneg p.1]

theorem W_inner (hp : p ∈ C.Blow) (h : ‖p.1‖ < 1) : ‖C.W p‖ < 1 := by
  have h1 := om_pos_of_lt h
  have h0 : 0 < om p.1.im := (abs_nonneg _).trans_lt h1
  have h2 := Um_lt hp (abs_lt.mp h1).1
  have h3 := lt_Up hp (abs_lt.mp h1).2
  have h4 : 0 < C.Up p.1.im - C.Um p.1.im := by linarith
  have h5 : |C.wr p| < om p.1.im := by
    have h6 : 0 < 2 * (C.U p - C.Um p.1.im) / (C.Up p.1.im - C.Um p.1.im) :=
      div_pos (by linarith) h4
    have h7 : 2 * (C.U p - C.Um p.1.im) / (C.Up p.1.im - C.Um p.1.im) < 2 := by
      rw [div_lt_iff₀ h4]; linarith
    rw [wr, abs_mul, abs_of_pos h0]
    exact mul_lt_of_lt_one_left h0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h8 := Complex.sq_norm (C.W p)
  rw [W, Complex.normSq_mk] at h8
  have h9 := om_sq (im_mem hp.1)
  have h10 : C.wr p ^ 2 < om p.1.im ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos h0])
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [W, h8]; linarith)

theorem W_inj (hp : p ∈ C.Blow) (hq : q ∈ C.Blow) (h : C.W p = C.W q) : p = q := by
  have him : p.1.im = q.1.im := show (C.W p).im = (C.W q).im by rw [h]
  have hre : C.wr p = C.wr q := show (C.W p).re = (C.W q).re by rw [h]
  apply C.U_inj hp hq him
  rcases (om_nonneg p.1.im).eq_or_lt with h0 | h0
  · have h1 := abs_re_le hp.1
    have h2 := abs_re_le hq.1
    rw [← him, ← h0] at h2
    rw [← h0] at h1
    rw [U_eq_Um hp (by rw [← h0]; simpa using h1),
      U_eq_Um hq (by rw [← him, ← h0]; simpa using h2), him]
  · have h4 := Um_lt_Up (C := C) (im_mem hp.1) h0
    have h5 : C.Up p.1.im - C.Um p.1.im ≠ 0 := by linarith
    rw [wr, wr, ← him] at hre
    have h6 := mul_right_cancel₀ h0.ne' hre
    have h7 := (div_left_inj' h5).mp (sub_left_injective h6)
    linarith

/-- On the diameter the normalized label is the loop parametrization. -/
theorem U_real (hp : p ∈ C.Blow) (hi' : p.1.im = 0) :
    U C p ∈ Icc 1 C.L ∧ C.W p = loop C.L (C.U p) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : om 0 = 1 := by simp [om]
  have ab (n : ℕ) (hn : n ∈ C.act) := abs_lt.mp (C.x_lt n hn)
  have h1 : C.Um 0 = 1 := by
    have : ∀ n, C.d n * ((1 + (C.lif (lo 0)).2 n) / 2) = 0 := by
      intro n
      by_cases hn : n ∈ C.act
      · have h2 : (C.lif (lo 0)).2 n = -1 := by
          simp only [lif, kap, ite_eq_left hn]
          have h3 : lo 0 - C.x n = ((-1 - C.x n : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [lo, ho]
          have h4 : -1 - C.x n < 0 := by linarith [(ab n hn).1]
          rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h4]
          simp only [lo, ho]
          rw [div_neg, div_self h4.ne]
        rw [h2]; ring
      · rw [C.hd0 n hn, zero_mul]
    simp only [Um, U, this, tsum_zero]
    simp [lif, lo, ho]
  have h2 : C.Up 0 = C.L := by
    have : ∀ n, C.d n * ((1 + (C.lif (hi 0)).2 n) / 2) = C.d n := by
      intro n
      by_cases hn : n ∈ C.act
      · have h2 : (C.lif (hi 0)).2 n = 1 := by
          simp only [lif, kap, ite_eq_left hn]
          have h3 : hi 0 - C.x n = ((1 - C.x n : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hi, ho]
          have h4 : 0 < 1 - C.x n := by linarith [(ab n hn).2]
          rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h4]
          simp only [hi, ho]
          rw [div_self h4.ne']
        rw [h2]; ring
      · rw [C.hd0 n hn, zero_mul]
    simp only [Up, U, this, L]
    simp only [lif, hi, ho]
    ring
  have h3 := Um_le hp
  have h4 := le_Up hp
  rw [hi', h1] at h3
  rw [hi', h2] at h4
  refine ⟨⟨h3, h4⟩, ?_⟩
  rw [loop_diam h3]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    show C.wr p = _
    rw [wr, hi', h1, h2, ho, mul_one]
  · rw [Complex.ofReal_im]; exact hi'

theorem W_surj {w : ℂ} (hw : w ∈ HD) : ∃ p ∈ C.Blow, C.W p = w := by
  have hpos : ∀ w ∈ HD, 0 < w.im → ∃ p ∈ C.Blow, C.W p = w := by
    intro w hw hi0
    by_cases hn : ‖w‖ = 1
    · have := C.lift_mem hw
      exact ⟨_, this, W_outer this hn⟩
    · have hn : ‖w‖ < 1 := lt_of_le_of_ne hw.1 hn
      have hy := im_mem hw
      have h1 := om_pos_of_lt (p := C.lif w) hn
      change |w.re| < om w.im at h1
      have h0 : 0 < om w.im := (abs_nonneg _).trans_lt h1
      set y := w.im with hydef
      have hD := Um_lt_Up (C := C) hy h0
      have hc : ContinuousOn (fun t : ℝ => C.U (C.lif ⟨t, y⟩)) (Icc (-om y) (om y)) := by
        refine C.continuousOn_U.comp (continuousOn_lif.comp ?_ ?_) ?_
        · have : (fun t : ℝ => (⟨t, y⟩ : ℂ)) = fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I := by
            ext t; apply Complex.ext <;> simp
          rw [this]; fun_prop
        · intro t _ n _
          exact C.ne_of_im (z := ⟨t, y⟩) hi0 n
        · intro t ht
          exact C.lift_mem (mk_mem hy (abs_le.mpr ht))
      have hf0 : 0 ≤ (w.re / om y + 1) / 2 := by
        have : -1 ≤ w.re / om y := by rw [le_div_iff₀ h0]; linarith [(abs_lt.mp h1).1]
        linarith
      have hf1 : (w.re / om y + 1) / 2 ≤ 1 := by
        have : w.re / om y ≤ 1 := by rw [div_le_one h0]; linarith [(abs_lt.mp h1).2]
        linarith
      obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (by linarith : -om y ≤ om y) hc
        (show C.Um y + (w.re / om y + 1) / 2 * (C.Up y - C.Um y) ∈
            Icc (C.U (C.lif ⟨-om y, y⟩)) (C.U (C.lif ⟨om y, y⟩)) from
          ⟨by
            show C.Um y ≤ _
            nlinarith, by
            show _ ≤ C.Up y
            nlinarith⟩)
      refine ⟨C.lif ⟨t, y⟩, C.lift_mem (mk_mem hy (abs_le.mpr ht)), Complex.ext ?_ rfl⟩
      show C.wr (C.lif ⟨t, y⟩) = w.re
      dsimp only at htc
      rw [wr, htc]
      show (2 * (C.Um y + (w.re / om y + 1) / 2 * (C.Up y - C.Um y) - C.Um y) /
        (C.Up y - C.Um y) - 1) * om y = w.re
      have : C.Up y - C.Um y ≠ 0 := by linarith
      field_simp
      ring
  rcases hw.2.eq_or_lt with h | h
  · have hcl : IsClosed (C.W '' C.Blow) :=
      (C.compact_blow.image_of_continuousOn continuousOn_W).isClosed
    have hlim : Tendsto (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * w + (ε : ℂ) * Complex.I)
        (𝓝[>] 0) (𝓝 w) := by
      have hc : Continuous fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * w + (ε : ℂ) * Complex.I := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    have hm := HD_convex hw (show Complex.I ∈ HD from ⟨by simp, by simp⟩)
      (show (0 : ℝ) ≤ 1 - ε by linarith [hε.2]) hε.1.le (by ring)
    simp only [Complex.real_smul] at hm
    refine hpos _ hm ?_
    simp [← h, hε.1]
  · exact hpos w hw h

end Comb
end CriticalFK.P144
