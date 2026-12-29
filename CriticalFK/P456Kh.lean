import CriticalFK.P456PoiB
import CriticalFK.P456SysD

/-! # P456. The mean over the inside of a bead, given its two lengths -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsBridge IsCauchySide bridgeLaw)
open MoT.POIA (nexp)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {h h' : E → ℝ≥0∞} {G : ℝ × ℝ → ℝ≥0∞}

/-- Mean over the bridge with the two lengths. -/
def Ib (M : ℝ × ℝ → Measure SP) (h : E → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ x, h (p, x) ∂M p

/-- Mean over the inside of a bead with lengths `p`. -/
def Kh (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (M : ℝ × ℝ → Measure SP) (h : E → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  min 1 ((n3 p.1 p.2)⁻¹ * ∫⁻ m in Ioi (0 : ℝ), jc c p.1 m * (n1 m p.2 * Ib M h (m, p.2)))

lemma Kh_le (p : ℝ × ℝ) : Kh n1 n3 c M h p ≤ 1 := min_le_left _ _

lemma min_inv {a A : ℝ≥0∞} (hle : A ≤ a) (hp : a ≠ ⊤) : a * min 1 (a⁻¹ * A) = A := by
  by_cases h0 : a = 0
  · rw [h0] at hle ⊢
    rw [le_antisymm hle zero_le, zero_mul]
  · have : a⁻¹ * A ≤ 1 := by
      calc a⁻¹ * A ≤ a⁻¹ * a := by gcongr
        _ = 1 := ENNReal.inv_mul_cancel h0 hp
    rw [min_eq_right this, ← mul_assoc, ENNReal.mul_inv_cancel h0 hp, one_mul]

lemma pull_c (a : ℝ≥0∞) {w v : ℝ → ℝ≥0∞} (hw : Measurable w) (hv : Measurable v) :
    ∫⁻ m in Ioi (0 : ℝ), w m * (a * v m) = a * ∫⁻ m in Ioi (0 : ℝ), w m * v m := by
  have m7 : Measurable fun m => w m * v m := hw.mul hv
  exact (lintegral_congr fun m => mul_left_comm _ _ _).trans (lintegral_const_mul _ m7)

/-- The mean over the path is taken first. -/
lemma inner_sw {ν : Measure SP} [IsProbabilityMeasure ν] {w g : ℝ → ℝ≥0∞} {ψ : SP → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) (hψ : Measurable ψ) {n : ℝ≥0∞} :
    n * ∫⁻ x, (∫⁻ l in Ioi (0 : ℝ), w l * (g l * ψ x)) ∂ν = ∫⁻ l in Ioi (0 : ℝ), w l * (g l * (n * ∫⁻ x, ψ x ∂ν)) := by
  have m3 : Measurable fun q : SP × ℝ => w q.2 * (g q.2 * ψ q.1) := (hw.comp measurable_snd).mul ((hg.comp measurable_snd).mul (hψ.comp measurable_fst))
  have m5 : Measurable fun l : ℝ => w l * (g l * ∫⁻ x, ψ x ∂ν) := hw.mul (hg.mul measurable_const)
  rw [lintegral_lintegral_swap m3.aemeasurable]
  have e2 : ∀ l : ℝ, ∫⁻ x, w l * (g l * ψ x) ∂ν = w l * (g l * ∫⁻ x, ψ x ∂ν) := fun l => by
    have m6 : Measurable fun x => g l * ψ x := measurable_const.mul hψ
    exact (lintegral_const_mul _ m6).trans (congrArg _ (lintegral_const_mul _ hψ))
  simp only [e2]
  rw [← lintegral_const_mul _ m5]
  exact lintegral_congr fun l => by ring

section
variable (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)

include hb in
lemma meas_Ib (hh : Measurable h) : Measurable (Ib M h) := by
  let K : Kernel (ℝ × ℝ) SP := ⟨M, hb.meas⟩
  have : IsMarkovKernel K := ⟨hb.prob⟩
  exact Measurable.lintegral_kernel_prod_right' (κ := K) hh

include hb in
lemma Ib_le (hh : ∀ e, h e ≤ 1) (p : ℝ × ℝ) : Ib M h p ≤ 1 := by
  have := hb.prob p
  exact (lintegral_mono fun x => hh (p, x)).trans (by simp)

include hm hb in
lemma meas_KA (hh : Measurable h) : Measurable fun q : (ℝ × ℝ) × ℝ => jc c q.1.1 q.2 * (n1 q.2 q.1.2 * Ib M h (q.2, q.1.2)) :=
  ((meas_jc c).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))).mul
    ((hm.meas1.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2))).mul ((meas_Ib hb hh).comp (by fun_prop)))

include hm hb in
lemma meas_Kh (hh : Measurable h) : Measurable (Kh n1 n3 c M h) :=
  measurable_const.min (hm.meas3.inv.mul (meas_KA hm hb hh).lintegral_prod_right')

/-- Exchange of the two outer lengths. -/
lemma ton {f : ℝ → ℝ → ℝ → ℝ≥0∞} (hf : Measurable fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) :
    ∫⁻ p in S41.quadrant, (∫⁻ l in Ioi (0 : ℝ), f l p.1 p.2) = ∫⁻ p in S41.quadrant, ∫⁻ m in Ioi (0 : ℝ), f p.1 m p.2 := by
  have m1 : Measurable fun q : (ℝ × ℝ) × ℝ => f q.2 q.1.1 q.1.2 := hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1, q.1.2))
  have m2 : Measurable fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.2 q.1.2 := hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2))
  have m3 : Measurable fun p : ℝ × ℝ => ∫⁻ l in Ioi (0 : ℝ), f l p.1 p.2 := m1.lintegral_prod_right'
  have m4 : Measurable fun p : ℝ × ℝ => ∫⁻ m in Ioi (0 : ℝ), f p.1 m p.2 := m2.lintegral_prod_right'
  rw [vol_quad, lintegral_prod_symm' _ m3, lintegral_prod_symm' _ m4]
  refine lintegral_congr fun t => ?_
  have m5 : Measurable fun q : ℝ × ℝ => f q.2 q.1 t := hf.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.2, q.1, t))
  exact lintegral_lintegral_swap m5.aemeasurable

include hm in
lemma n3_fin : ∀ᵐ x ∂volume.restrict S41.quadrant, n3 x.1 x.2 ≠ ⊤ := by
  have h1 := rh_fin hm
  have h2 : ∀ᵐ x ∂volume.restrict S41.quadrant, (1 - nexp (lin x)) * n3 x.1 x.2 < ⊤ := by
    refine ae_lt_top' ((meas_lin1.mul hm.meas3).aemeasurable) ?_
    rw [rh, lintegral_withDensity_eq_lintegral_mul _ hm.meas3 meas_lin1] at h1
    refine ne_of_eq_of_ne (lintegral_congr fun x => ?_) h1.ne
    exact mul_comm _ _
  filter_upwards [h2, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with x hx hQ htop
  rw [htop, one_sub_nexp_lin hQ.1 hQ.2] at hx
  have h3 : 0 < 1 - Real.exp (-(1 * x.1 + 1 * x.2)) := by
    have h4 : 0 < x.1 := hQ.1
    have h5 : 0 < x.2 := hQ.2
    exact sub_pos.2 ((Real.exp_lt_exp.2 (show -(1 * x.1 + 1 * x.2) < 0 by linarith)).trans_eq Real.exp_zero)
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 h3).ne'] at hx
  exact lt_irrefl _ hx

include hm hb

/-- The identity for almost all pairs of lengths. -/
lemma Kh_pt (hh : Measurable h) (hh1 : ∀ e, h e ≤ 1) {p : ℝ × ℝ} (hp : n3 p.1 p.2 ≠ ⊤)
    (hs : n3 p.1 p.2 = ENNReal.ofReal c * ∫⁻ m in Ioi 0, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2) (g : ℝ≥0∞) :
    ∫⁻ m in Ioi (0 : ℝ), jc c p.1 m * (g * (n1 m p.2 * Ib M h (m, p.2))) = n3 p.1 p.2 * (g * Kh n1 n3 c M h p) := by
  set A := ∫⁻ m in Ioi (0 : ℝ), jc c p.1 m * (n1 m p.2 * Ib M h (m, p.2)) with hA
  have hle : A ≤ n3 p.1 p.2 := by
    rw [hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun m => ?_
    calc jc c p.1 m * (n1 m p.2 * Ib M h (m, p.2)) ≤ jc c p.1 m * (n1 m p.2 * 1) := by gcongr; exact Ib_le hb hh1 _
      _ = _ := by rw [mul_one, jc, ENNReal.ofReal_mul hm.pos.le, mul_assoc]
  have e3 : ∫⁻ m in Ioi (0 : ℝ), jc c p.1 m * (g * (n1 m p.2 * Ib M h (m, p.2))) = g * A := by
    exact pull_c g ((meas_jc c).comp (by fun_prop : Measurable fun m : ℝ => (p.1, m)))
      ((hm.meas1.comp (by fun_prop : Measurable fun m : ℝ => (m, p.2))).mul ((meas_Ib hb hh).comp (by fun_prop : Measurable fun m : ℝ => (m, p.2))))
  rw [e3]
  unfold Kh
  rw [← hA]
  have e4 : n3 p.1 p.2 * min 1 ((n3 p.1 p.2)⁻¹ * A) = A := min_inv hle hp
  calc g * A = g * (n3 p.1 p.2 * min 1 ((n3 p.1 p.2)⁻¹ * A)) := by rw [e4]
    _ = _ := by ring

/-- **The mean over the inside of a bead.** -/
theorem Kh_int (hh : Measurable h) (hh1 : ∀ e, h e ≤ 1) (hG : Measurable G) :
    ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (G (l, y.1.2) * h y)) ∂bridgeLaw n1 M = ∫⁻ p, G p * Kh n1 n3 c M h p ∂rh n3 := by
  have mI := meas_Ib hb hh
  have m1 : Measurable fun q : E × ℝ => jc c q.2 q.1.1.1 * (G (q.2, q.1.1.2) * h q.1) :=
    ((meas_jc c).comp (by fun_prop : Measurable fun q : E × ℝ => (q.2, q.1.1.1))).mul ((hG.comp (by fun_prop : Measurable fun q : E × ℝ => (q.2, q.1.1.2))).mul (hh.comp measurable_fst))
  have m2 : Measurable fun q : ℝ × ℝ × ℝ => jc c q.1 q.2.1 * (G (q.1, q.2.2) * (n1 q.2.1 q.2.2 * Ib M h (q.2.1, q.2.2))) :=
    ((meas_jc c).comp (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))).mul ((hG.comp (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => (q.1, q.2.2))).mul
      ((hm.meas1.comp (by fun_prop : Measurable fun q : ℝ × ℝ × ℝ => (q.2.1, q.2.2))).mul (mI.comp (by fun_prop))))
  rw [lint_bridge hm.meas1 hb.meas hb.prob (H := fun y => ∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (G (l, y.1.2) * h y)) m1.lintegral_prod_right']
  have e1 : ∀ p : ℝ × ℝ, n1 p.1 p.2 * ∫⁻ x, (∫⁻ l in Ioi (0 : ℝ), jc c l p.1 * (G (l, p.2) * h (p, x))) ∂M p =
      ∫⁻ l in Ioi (0 : ℝ), jc c l p.1 * (G (l, p.2) * (n1 p.1 p.2 * Ib M h (p.1, p.2))) := fun p => by
    have := hb.prob p
    exact inner_sw ((meas_jc c).comp (by fun_prop : Measurable fun l : ℝ => (l, p.1))) (hG.comp (by fun_prop : Measurable fun l : ℝ => (l, p.2)))
      (hh.comp measurable_prodMk_left)
  simp only [e1]
  rw [ton (f := fun l m t => jc c l m * (G (l, t) * (n1 m t * Ib M h (m, t)))) m2, rh]
  have mGK : Measurable fun p : ℝ × ℝ => G p * Kh n1 n3 c M h p := hG.mul (meas_Kh hm hb hh)
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ hm.meas3 mGK).symm
  refine lintegral_congr_ae ?_
  filter_upwards [n3_fin hm, hm.second] with p hp hs
  exact Kh_pt hm hb hh hh1 hp hs (G p)

/-- Determination of the mean by integrals. -/
lemma Kh_ae_of (hh : Measurable h) (hh1 : ∀ e, h e ≤ 1) {ψ : ℝ × ℝ → ℝ≥0∞} (hψ : Measurable ψ)
    (H : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G → ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (G (l, y.1.2) * h y)) ∂bridgeLaw n1 M = ∫⁻ p, G p * ψ p ∂rh n3) :
    Kh n1 n3 c M h =ᵐ[rh n3] ψ := by
  have := sig_rh hm
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (meas_Kh hm hb hh) hψ fun s hs _ => ?_
  have mG : Measurable (s.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  have h1 := (Kh_int hm hb hh hh1 mG).symm.trans (H _ mG)
  have e : ∀ f : ℝ × ℝ → ℝ≥0∞, ∫⁻ p, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) p * f p ∂rh n3 = ∫⁻ p in s, f p ∂rh n3 := fun f => by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ s <;> simp [hp]
  rwa [e, e] at h1

/-- Two functions with the same means given the lengths. -/
lemma Kh_ae (hh : Measurable h) (hh1 : ∀ e, h e ≤ 1) (hh' : Measurable h') (hh1' : ∀ e, h' e ≤ 1)
    (H : ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g → ∫⁻ y, g y.1 * h y ∂bridgeLaw n1 M = ∫⁻ y, g y.1 * h' y ∂bridgeLaw n1 M) :
    Kh n1 n3 c M h =ᵐ[rh n3] Kh n1 n3 c M h' := by
  refine Kh_ae_of hm hb hh hh1 (meas_Kh hm hb hh') fun G hG => ?_
  rw [← Kh_int hm hb hh' hh1' hG]
  have m1 : Measurable fun q : (ℝ × ℝ) × ℝ => jc c q.2 q.1.1 * G (q.2, q.1.2) :=
    ((meas_jc c).comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1))).mul (hG.comp (by fun_prop))
  have e : ∀ h : E → ℝ≥0∞, ∀ y : E, ∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (G (l, y.1.2) * h y) = (fun p : ℝ × ℝ => ∫⁻ l in Ioi (0 : ℝ), jc c l p.1 * G (l, p.2)) y.1 * h y := by
    intro h y
    have m2 : Measurable fun l : ℝ => jc c l y.1.1 * G (l, y.1.2) := 
      ((meas_jc c).comp (by fun_prop : Measurable fun l : ℝ => (l, y.1.1))).mul (hG.comp (by fun_prop : Measurable fun l : ℝ => (l, y.1.2)))
    have h3 := lintegral_mul_const (μ := volume.restrict (Ioi (0 : ℝ))) (h y) m2
    exact (lintegral_congr fun l => (mul_assoc _ _ _).symm).trans h3
  simp only [e]
  exact H _ m1.lintegral_prod_right'

end

end CriticalFK.P456
