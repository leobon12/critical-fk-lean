import InteractingSLE.Spec.Ito.ExhaustMart
import InteractingSLE.Spec.Ito.TwoPoint

/-!
# P860: a positive local martingale for `SLE₄(ρ)` at one point

`Φ = |f'|^{1/32} Y^{1/32} |Z|^{-1/4} ∏ |Q_j|^{-ρ_j/8}` as a function of the Loewner coordinates; its Itô drift vanishes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex InteractingSLE InteractingSLE.Ito

namespace CriticalFK.P860

variable {nL nR : ℕ}

/-- The logarithm of the observable. -/
def lobs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : Coord nL nR × ℝ) : ℝ :=
  1 / 32 * (p.1.2.2.2).re + 1 / 32 * Real.log (coordF 4 p).im + -(1 / 4) * Real.log ‖coordF 4 p‖
    + (∑ i, ρL i * (-(1 / 8) * Real.log ‖p.1.2.1 i‖)) + ∑ i, ρR i * (-(1 / 8) * Real.log ‖p.1.2.2.1 i‖)

/-- The observable. -/
def obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (p : Coord nL nR × ℝ) : ℝ := Real.exp (lobs ρL ρR p)

theorem hasDerivAt_lognorm {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) (h : 0 < (g t).im) :
    HasDerivAt (fun s => Real.log ‖g s‖) (g' / g t).re t := by
  have h2 := reCLM.hasFDerivAt.comp_hasDerivAt t (hg.clog_real (mem_slitPlane_of_im_pos h))
  simpa [Function.comp_def, log_re] using h2

theorem hasDerivAt_logim {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) (h : 0 < (g t).im) :
    HasDerivAt (fun s => Real.log (g s).im) (g'.im / (g t).im) t := by
  have h2 := (imCLM.hasFDerivAt.comp_hasDerivAt t hg).log (by simpa using h.ne')
  simpa [Function.comp_def] using h2

theorem contDiffAt_lognorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {g : E → ℂ} {x : E}
    (hg : ContDiffAt ℝ n g x) (h : 0 < (g x).im) : ContDiffAt ℝ n (fun y => Real.log ‖g y‖) x := by
  have h1 : ContDiffAt ℝ n (fun z => (log z).re) (g x) :=
    reCLM.contDiff.contDiffAt.comp _ ((contDiffAt_log (mem_slitPlane_of_im_pos h)).restrict_scalars ℝ)
  have h2 := h1.comp x hg
  simpa [Function.comp_def, log_re] using h2

theorem contDiffAt_lobs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {n : WithTop ℕ∞} {p : Coord nL nR × ℝ}
    (hp : p ∈ obsRegion 4) : ContDiffAt ℝ n (lobs ρL ρR) p := by
  have h1 : ContDiffAt ℝ n (fun p : Coord nL nR × ℝ => (p.1.2.2.2).re) p :=
    (reCLM.contDiff.comp contDiff_fst.snd.snd.snd).contDiffAt
  have h2 : ContDiffAt ℝ n (fun p : Coord nL nR × ℝ => Real.log (coordF 4 p).im) p :=
    (imCLM.contDiff.comp (contDiff_coordF 4)).contDiffAt.log hp.1.ne'
  have h3 := contDiffAt_lognorm (contDiff_coordF (nL := nL) (nR := nR) 4 (n := n)).contDiffAt hp.1
  have h4 : ∀ i, ContDiffAt ℝ n (fun p : Coord nL nR × ℝ => ρL i * (-(1 / 8) * Real.log ‖p.1.2.1 i‖)) p := fun i =>
    contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_lognorm (contDiff_QL i).contDiffAt (hp.2.1 i)))
  have h5 : ∀ i, ContDiffAt ℝ n (fun p : Coord nL nR × ℝ => ρR i * (-(1 / 8) * Real.log ‖p.1.2.2.1 i‖)) p := fun i =>
    contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_lognorm (contDiff_QR i).contDiffAt (hp.2.2 i)))
  exact ((((contDiffAt_const.mul h1).add (contDiffAt_const.mul h2)).add (contDiffAt_const.mul h3)).add
    (ContDiffAt.sum fun i _ => h4 i)).add (ContDiffAt.sum fun i _ => h5 i)

theorem contDiffAt_obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {n : WithTop ℕ∞} {p : Coord nL nR × ℝ}
    (hp : p ∈ obsRegion 4) : ContDiffAt ℝ n (obs ρL ρR) p := (contDiffAt_lobs ρL ρR hp).exp

theorem contDiffOn_obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (obs ρL ρR) (obsRegion 4) := fun _ hp => (contDiffAt_obs ρL ρR hp).contDiffWithinAt

theorem sqrt4 : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

theorem hasDerivAt_lobs_snd (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {p : Coord nL nR × ℝ} (hp : p ∈ obsRegion 4) :
    HasDerivAt (fun y : ℝ => lobs ρL ρR (p.1, y)) (1 / 2 * ((coordF 4 p)⁻¹).re) p.2 := by
  have h0 := hasDerivAt_coordF_snd (nL := nL) (nR := nR) 4 p.1 p.2
  have h1 := hasDerivAt_logim h0 hp.1
  have h2 := hasDerivAt_lognorm h0 hp.1
  have h := (((h1.const_mul (1 / 32)).const_add (1 / 32 * (p.1.2.2.2).re)).add (h2.const_mul (-(1 / 4)))).add_const
    (∑ i, ρL i * (-(1 / 8) * Real.log ‖p.1.2.1 i‖)) |>.add_const (∑ i, ρR i * (-(1 / 8) * Real.log ‖p.1.2.2.1 i‖))
  refine h.congr_deriv ?_
  have e : -((Real.sqrt 4 : ℝ) : ℂ) / coordF 4 (p.1, p.2) = ((-2 : ℝ) : ℂ) * (coordF 4 p)⁻¹ := by
    rw [sqrt4]; push_cast; ring_nf
  rw [e, re_ofReal_mul]
  simp
  ring

theorem partialSnd_obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {p : Coord nL nR × ℝ} (hp : p ∈ obsRegion 4) :
    partialSnd (obs ρL ρR) p = obs ρL ρR p * (1 / 2 * ((coordF 4 p)⁻¹).re) :=
  partialSnd_eq_of_hasDerivAt ((contDiffAt_obs ρL ρR (n := 1) hp).differentiableAt one_ne_zero)
    (hasDerivAt_lobs_snd ρL ρR hp).exp

theorem partialSndSnd_obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {p : Coord nL nR × ℝ} (hp : p ∈ obsRegion 4) :
    partialSndSnd (obs ρL ρR) p =
      obs ρL ρR p * ((1 / 2 * ((coordF 4 p)⁻¹).re) ^ 2 + ((coordF 4 p)⁻¹ ^ 2).re) := by
  refine partialSndSnd_eq_of_hasDerivAt (contDiffAt_obs ρL ρR hp)
    (g := fun y => obs ρL ρR (p.1, y) * (1 / 2 * ((coordF 4 ((p.1, y) : Coord nL nR × ℝ))⁻¹).re)) ?_ ?_
  · have hopen : ∀ᶠ y in 𝓝 p.2, ((p.1, y) : Coord nL nR × ℝ) ∈ obsRegion 4 := by
      have hc : Continuous fun y : ℝ => ((p.1, y) : Coord nL nR × ℝ) := continuous_const.prodMk continuous_id
      exact hc.continuousAt.preimage_mem_nhds ((isOpen_obsRegion 4).mem_nhds hp)
    exact hopen.mono fun y hy => partialSnd_obs ρL ρR hy
  · have hne : coordF 4 ((p.1, p.2) : Coord nL nR × ℝ) ≠ 0 := fun h => by
      have := hp.1; rw [show p = (p.1, p.2) from rfl, h] at this; simp at this
    have h1 := (hasDerivAt_coordF_snd (nL := nL) (nR := nR) 4 p.1 p.2).inv hne
    have h2 := (reCLM.hasFDerivAt.comp_hasDerivAt p.2 h1).const_mul (1 / 2)
    have h3 := (hasDerivAt_lobs_snd ρL ρR hp).exp.mul h2
    refine h3.congr_deriv ?_
    have e : - -((Real.sqrt 4 : ℝ) : ℂ) / coordF 4 (p.1, p.2) ^ 2 = ((2 : ℝ) : ℂ) * (coordF 4 p)⁻¹ ^ 2 := by
      rw [sqrt4]; push_cast; rw [neg_neg, inv_pow]; rfl
    simp only [reCLM_apply, Function.comp_apply, Pi.inv_apply]
    rw [e, re_ofReal_mul]
    simp only [obs]
    ring

theorem partialFst_obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {p : Coord nL nR × ℝ} (hp : p ∈ obsRegion 4)
    (v : Coord nL nR) : partialFst (obs ρL ρR) p v = obs ρL ρR p *
      (1 / 32 * v.2.2.2.re + 1 / 32 * (v.1.im / (coordF 4 p).im) + -(1 / 4) * (v.1 / coordF 4 p).re
        + (∑ i, ρL i * (-(1 / 8) * (v.2.1 i / p.1.2.1 i).re)) + ∑ i, ρR i * (-(1 / 8) * (v.2.2.1 i / p.1.2.2.1 i).re)) := by
  refine partialFst_eq_of_hasDerivAt ((contDiffAt_obs ρL ρR (n := 1) hp).differentiableAt one_ne_zero) ?_
  have hf : HasDerivAt (fun t : ℝ => coordF 4 ((p.1 + t • v, p.2) : Coord nL nR × ℝ)) v.1 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v.1).const_add (coordF 4 p)
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [coordF, Complex.real_smul]; ring
  have hf0 : coordF 4 ((p.1 + (0 : ℝ) • v, p.2) : Coord nL nR × ℝ) = coordF 4 p := by simp
  have hQL : ∀ i, HasDerivAt (fun t : ℝ => (p.1 + t • v).2.1 i) (v.2.1 i) 0 := fun i => by
    have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (v.2.1 i)).const_add (p.1.2.1 i)
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [Complex.real_smul]
  have hQR : ∀ i, HasDerivAt (fun t : ℝ => (p.1 + t • v).2.2.1 i) (v.2.2.1 i) 0 := fun i => by
    have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (v.2.2.1 i)).const_add (p.1.2.2.1 i)
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [Complex.real_smul]
  have hL : HasDerivAt (fun t : ℝ => ((p.1 + t • v).2.2.2).re) v.2.2.2.re 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2.re).const_add (p.1.2.2.2).re
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [Complex.real_smul]
  have hA := hasDerivAt_logim hf (by rw [hf0]; exact hp.1)
  have hB := hasDerivAt_lognorm hf (by rw [hf0]; exact hp.1)
  rw [hf0] at hA hB
  have hAL : ∀ i ∈ (Finset.univ : Finset (Fin nL)), HasDerivAt
      (fun t : ℝ => ρL i * (-(1 / 8) * Real.log ‖(p.1 + t • v).2.1 i‖))
        (ρL i * (-(1 / 8) * (v.2.1 i / p.1.2.1 i).re)) 0 := fun i _ => by
    have h1 := hasDerivAt_lognorm (hQL i) (by simpa using hp.2.1 i)
    have h2 : (p.1 + (0 : ℝ) • v).2.1 i = p.1.2.1 i := by simp
    rw [h2] at h1
    exact (h1.const_mul (-(1 / 8))).const_mul (ρL i)
  have hAR : ∀ i ∈ (Finset.univ : Finset (Fin nR)), HasDerivAt
      (fun t : ℝ => ρR i * (-(1 / 8) * Real.log ‖(p.1 + t • v).2.2.1 i‖))
        (ρR i * (-(1 / 8) * (v.2.2.1 i / p.1.2.2.1 i).re)) 0 := fun i _ => by
    have h1 := hasDerivAt_lognorm (hQR i) (by simpa using hp.2.2 i)
    have h2 : (p.1 + (0 : ℝ) • v).2.2.1 i = p.1.2.2.1 i := by simp
    rw [h2] at h1
    exact (h1.const_mul (-(1 / 8))).const_mul (ρR i)
  have h := ((((hL.const_mul (1 / 32)).add (hA.const_mul (1 / 32))).add (hB.const_mul (-(1 / 4)))).add
    (HasDerivAt.sum hAL)).add (HasDerivAt.sum hAR)
  have h' : HasDerivAt (fun t : ℝ => lobs ρL ρR (p.1 + t • v, p.2)) _ 0 :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [lobs, Finset.sum_apply, Pi.add_apply])
  have h2 := h'.exp
  simpa [obs] using h2

/-- **The drift of the observable vanishes.** -/
theorem itoGen_obs (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) {p : Coord nL nR × ℝ} (hp : p ∈ obsRegion 4)
    {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF 4 p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF 4 p - aR i)
    (haL : ∀ i, aL i ≠ 0) (haR : ∀ i, aR i ≠ 0) :
    itoGen (obs ρL ρR) p (coordDensity ρL ρR aL aR (coordF 4 p)) = 0 := by
  unfold itoGen
  rw [partialFst_obs ρL ρR hp, partialSndSnd_obs ρL ρR hp]
  set f := coordF 4 p with hfdef
  have hf : f ≠ 0 := fun h => by have := hp.1; rw [← hfdef, h] at this; simp at this
  have hre : ∀ {a : ℝ}, a ≠ 0 → f - a ≠ 0 → ((2 / f - ((2 / a : ℝ) : ℂ)) / (f - a)).re = -(2 / a) * (f⁻¹).re := by
    intro a ha hfa
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have e : (2 / f - ((2 / a : ℝ) : ℂ)) / (f - a) = ((-(2 / a) : ℝ) : ℂ) * f⁻¹ := by
      push_cast; field_simp; ring
    rw [e, re_ofReal_mul]
  have hQL0 : ∀ i, f - aL i ≠ 0 := fun i h => by have := hp.2.1 i; rw [hQL i, h] at this; simp at this
  have hQR0 : ∀ i, f - aR i ≠ 0 := fun i h => by have := hp.2.2 i; rw [hQR i, h] at this; simp at this
  set μ : ℝ := ∑ i, ρL i / (-aL i) + ∑ i, ρR i / (-aR i) with hμ
  have hu : f⁻¹ ^ 2 = f⁻¹ * f⁻¹ := sq _
  have e1 : ((2 / f - (μ : ℂ)) / f).re = 2 * (f⁻¹ ^ 2).re - μ * (f⁻¹).re := by
    have e : (2 / f - (μ : ℂ)) / f = ((2 : ℝ) : ℂ) * f⁻¹ ^ 2 - (μ : ℂ) * f⁻¹ := by
      field_simp; push_cast; ring
    rw [e, sub_re, re_ofReal_mul, re_ofReal_mul]
  have e2 : (2 / f - (μ : ℂ)).im / f.im = -2 * (((f⁻¹).re) ^ 2 + ((f⁻¹).im) ^ 2) := by
    have hn : (f⁻¹).re ^ 2 + (f⁻¹).im ^ 2 = (normSq f)⁻¹ := by
      rw [← normSq_inv, normSq_apply]; ring
    have e : 2 / f - (μ : ℂ) = ((2 : ℝ) : ℂ) * f⁻¹ - (μ : ℂ) := by push_cast; ring
    rw [hn, e, sub_im, im_ofReal_mul, ofReal_im, inv_im]
    have := hp.1.ne'
    rw [← hfdef] at this
    field_simp
    ring
  have e3 : (-(2 / f ^ 2)).re = -2 * (f⁻¹ ^ 2).re := by
    have e : -(2 / f ^ 2) = ((-2 : ℝ) : ℂ) * f⁻¹ ^ 2 := by field_simp; push_cast; ring
    rw [e, re_ofReal_mul]
  have eL : ∑ i, ρL i * (-(1 / 8) * ((2 / f - ((2 / aL i : ℝ) : ℂ)) / p.1.2.1 i).re) =
      (1 / 4 * (f⁻¹).re) * ∑ i, ρL i / aL i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQL i, hre (haL i) (hQL0 i)]; ring
  have eR : ∑ i, ρR i * (-(1 / 8) * ((2 / f - ((2 / aR i : ℝ) : ℂ)) / p.1.2.2.1 i).re) =
      (1 / 4 * (f⁻¹).re) * ∑ i, ρR i / aR i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQR i, hre (haR i) (hQR0 i)]; ring
  have hμ' : μ = -(∑ i, ρL i / aL i) - ∑ i, ρR i / aR i := by
    rw [hμ]; simp only [div_neg, Finset.sum_neg_distrib]; ring
  simp only [coordDensity]
  rw [e1, e2, eL, eR, e3, hμ', hu, mul_re]
  ring

end CriticalFK.P860
