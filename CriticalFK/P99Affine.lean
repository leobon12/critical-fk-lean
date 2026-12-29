import MoT.S13WA
import MoT.SrfGroup
import MoT.S35S4BB
import MoT.ForBase
import LQGMetric.Field.RandomDistComplete

/-! P99: a change of coordinates `z ↦ e^T z + k` of a field is jointly sequentially continuous in the field, the
parameters and `γ`. Banach–Steinhaus: a convergent sequence of distributions is equicontinuous on each `𝓓_K`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint MoT MoT.For
open scoped NNReal ENNReal Real Classical Distributions

namespace CriticalFK.P99

/-- Convergence of a sequence of distributions on every test. -/
def Conv {U : Window} (h : ℕ → Fld U) (h₀ : Fld U) : Prop := ∀ φ : Test U, Tendsto (fun n => h n φ) atTop (𝓝 (h₀ φ))

theorem tendsto_pair {U : Window} {K : Compacts ℂ} (hKU : (K : Set ℂ) ⊆ points U) {h : ℕ → Fld U} {h₀ : Fld U}
    (H : Conv h h₀) {G : ℕ → 𝓓^{⊤}_{K}(ℂ, ℝ)} {G₀ : 𝓓^{⊤}_{K}(ℂ, ℝ)} (HG : Tendsto G atTop (𝓝 G₀)) :
    Tendsto (fun n => h n (TestFunction.ofSupportedInCLM ℝ hKU (G n))) atTop
      (𝓝 (h₀ (TestFunction.ofSupportedInCLM ℝ hKU G₀))) := by
  let L : ℕ → 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] ℝ := fun n =>
    { toFun := fun g => h n (TestFunction.ofSupportedInCLM ℝ hKU g)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by rw [map_smul, map_smul]; rfl
      cont := (map_continuous (h n)).comp (TestFunction.ofSupportedInCLM ℝ hKU).continuous }
  have hE : UniformEquicontinuous ((↑) ∘ L : ℕ → 𝓓^{⊤}_{K}(ℂ, ℝ) → ℝ) :=
    PolynormableSpace.banach_steinhaus fun g =>
      (H (TestFunction.ofSupportedInCLM ℝ hKU g)).isVonNBounded_range ℝ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := HG.eventually (hE.equicontinuous G₀ _ (Metric.dist_mem_uniformity (half_pos hε)))
  have h2 := (Metric.tendsto_nhds.1 (H (TestFunction.ofSupportedInCLM ℝ hKU G₀))) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N, fun n hn => ?_⟩
  have h3 : dist (L n G₀) (L n (G n)) < ε / 2 := (hN n hn).1 n
  have h4 : dist (L n G₀) (h₀ (TestFunction.ofSupportedInCLM ℝ hKU G₀)) < ε / 2 := (hN n hn).2
  calc dist (L n (G n)) (h₀ (TestFunction.ofSupportedInCLM ℝ hKU G₀))
      ≤ dist (L n (G n)) (L n G₀) + dist (L n G₀) (h₀ (TestFunction.ofSupportedInCLM ℝ hKU G₀)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm (L n (G n))]; exact add_lt_add h3 h4
    _ = ε := add_halves ε

/-- A fixed chart. -/
theorem conv_chg {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {γ : ℕ → ℝ} {γ₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0)
    {h : ℕ → Fld U} {h₀ : Fld U} (H : Conv h h₀) : Conv (fun n => chg (γ n) V f (h n)) (chg γ₀ V f h₀) := by
  intro φ
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have e : ∀ (g : ℝ) (k : Fld U), chg g V f k φ = k ψ + Q g * ∫ z, Real.log ‖deriv f z‖ * φ z := fun g k => by
    rw [← integral_const_mul]
    refine (hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont g) k).trans ?_
    simp only [corr, mul_assoc]
  simp only [e]
  refine (H ψ).add (Tendsto.mul_const _ ?_)
  have : ContinuousAt Q γ₀ := by
    unfold Q
    exact (continuousAt_const.div continuousAt_id h0).add (continuousAt_id.div_const _)
  exact this.tendsto.comp hγ

/-! ## The affine family; the parameter `T + ik` is complex for the use of a library lemma -/

def ptest (φ : ℂ → ℝ) (t w : ℂ) : ℝ := Real.exp (-(2 * t.re)) * φ ((Real.exp (-t.re) : ℝ) * (w - t.im))

theorem contDiff_ptest (φ : HTest) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (ptest φ)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℂ × ℂ => ((p.1.im : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_fst)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℂ × ℂ => ((Real.exp (-p.1.re) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp h1.neg.exp
  exact (contDiff_const.mul h1).neg.exp.mul (φ.contDiff.comp (h2.mul (contDiff_snd.sub h3)))

theorem aff_left (T k : ℝ) (w : ℂ) : affChart (Real.exp T) k (((Real.exp (-T) : ℝ) : ℂ) * (w - k)) = w := by
  unfold affChart
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem aff_right (T k : ℝ) (w : ℂ) : ((Real.exp (-T) : ℝ) : ℂ) * (affChart (Real.exp T) k w - k) = w := by
  unfold affChart
  rw [add_sub_cancel_right, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem conf_exp_aff (T k : ℝ) : Conf (affChart (Real.exp T) k) hWin hWin := (S35S4B.confOnto_aff k (Real.exp_pos T)).conf

theorem deriv_aff (T k : ℝ) (z : ℂ) : deriv (affChart (Real.exp T) k) z = Real.exp T := by
  show deriv (fun z : ℂ => ((Real.exp T : ℝ) : ℂ) * z + k) z = _
  simp

theorem ptest_push (φ : HTest) (t : ℂ) : Lib.N21_2Fin.IsPush (affChart (Real.exp t.re) t.im) hWin φ (ptest φ t) := by
  refine ⟨fun y hy => ?_, fun z _ => ?_⟩
  · have h : ((Real.exp (-t.re) : ℝ) : ℂ) * (y - t.im) ∉ points hWin := fun h => hy ⟨_, h, aff_left _ _ y⟩
    show Real.exp (-(2 * t.re)) * φ (((Real.exp (-t.re) : ℝ) : ℂ) * (y - t.im)) = 0
    rw [image_eq_zero_of_notMem_tsupport fun ht => h (φ.tsupport_subset ht), mul_zero]
  · show Real.exp (-(2 * t.re)) * φ (((Real.exp (-t.re) : ℝ) : ℂ) * (affChart (Real.exp t.re) t.im z - t.im)) * _ = _
    rw [aff_right, deriv_aff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, mul_right_comm,
      ← Real.exp_add]
    simp

/-- **The affine family.** -/
theorem conv_aff {γ T k : ℕ → ℝ} {γ₀ T₀ k₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 γ₀)) (h0 : γ₀ ≠ 0) (hT : Tendsto T atTop (𝓝 T₀))
    (hk : Tendsto k atTop (𝓝 k₀)) {h : ℕ → HField} {h₀ : HField} (H : Conv h h₀) :
    Conv (fun n => chg (γ n) hWin (affChart (Real.exp (T n)) (k n)) (h n)) (chg γ₀ hWin (affChart (Real.exp T₀) k₀) h₀) := by
  intro φ
  let t : ℕ → ℂ := fun n => ⟨T n, k n⟩
  let t₀ : ℂ := ⟨T₀, k₀⟩
  have ht : Tendsto t atTop (𝓝 t₀) := by
    have : Tendsto (fun n => ((T n : ℝ) : ℂ) + (k n : ℂ) * Complex.I) atTop (𝓝 ((T₀ : ℂ) + (k₀ : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hT).add (((Complex.continuous_ofReal.tendsto _).comp hk).mul_const _)
    have e : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I) = ⟨a, b⟩ := fun a b => (Complex.mk_eq_add_mul_I a b).symm
    simpa only [e] using this
  let S := Metric.closedBall t₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts ℂ := ⟨(fun p : ℂ × ℂ => affChart (Real.exp p.1.re) p.1.im p.2) '' (S ×ˢ tsupport (φ : ℂ → ℝ)),
    ((isCompact_closedBall _ _).prod φ.hasCompactSupport.isCompact).image (by unfold affChart; fun_prop)⟩
  have hKU : (K : Set ℂ) ⊆ points hWin := by
    rintro _ ⟨⟨a, z⟩, ⟨-, hz⟩, rfl⟩
    exact (conf_exp_aff a.re a.im).maps (φ.tsupport_subset hz)
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ptest φ (x : ℂ)) := fun x =>
    (contDiff_ptest φ).comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), ptest φ (x : ℂ) y = 0 := by
    intro x y hy
    show Real.exp _ * φ (((Real.exp (-(x : ℂ).re) : ℝ) : ℂ) * (y - (x : ℂ).im)) = 0
    rw [image_eq_zero_of_notMem_tsupport fun ht => hy ⟨((x : ℂ), _), ⟨x.2, ht⟩, aff_left _ _ y⟩, mul_zero]
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ => iteratedFDeriv ℝ i (ptest φ (p.1 : ℂ)) p.2 := fun i =>
    (LQGMetric.continuous_iteratedFDeriv_snd (contDiff_ptest φ) i).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := LQGMetric.continuous_testFamK K (fun (x : S) => ptest φ (x : ℂ)) hs hK hD
  have e : ∀ (g : ℝ) (k : HField) (x : S), chg g hWin (affChart (Real.exp (x : ℂ).re) (x : ℂ).im) k φ =
      k (TestFunction.ofSupportedInCLM ℝ hKU (LQGMetric.testFamK K _ hs hK x)) + Q g * (x : ℂ).re * ∫ z, φ z := fun g k x => by
    have hf := conf_exp_aff (x : ℂ).re (x : ℂ).im
    have hp : Lib.N21_2Fin.IsPush (affChart (Real.exp (x : ℂ).re) (x : ℂ).im) hWin φ
      (TestFunction.ofSupportedInCLM ℝ hKU (LQGMetric.testFamK K _ hs hK x)) := ptest_push φ x
    refine (hp.apply hf.diff hf.inj hf.maps (hf.corr_cont g) k).trans ?_
    simp only [corr, deriv_aff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
    rw [integral_const_mul]
  -- the sequence stays in the ball
  let x₀ : S := ⟨t₀, Metric.mem_closedBall_self zero_le_one⟩
  let x : ℕ → S := fun n => if hn : t n ∈ S then ⟨t n, hn⟩ else x₀
  have hev : ∀ᶠ n in atTop, t n ∈ S := ht.eventually (Metric.closedBall_mem_nhds t₀ one_pos)
  have hxe : ∀ᶠ n in atTop, (x n : ℂ) = t n := hev.mono fun n hn => by simp only [x, dite_eq_left hn]
  have hx : Tendsto x atTop (𝓝 x₀) := tendsto_subtype_rng.2 (ht.congr' (hxe.mono fun n hn => hn.symm))
  have hQ : Tendsto (fun n => Q (γ n)) atTop (𝓝 (Q γ₀)) := by
    have : ContinuousAt Q γ₀ := by
      unfold Q
      exact (continuousAt_const.div continuousAt_id h0).add (continuousAt_id.div_const _)
    exact this.tendsto.comp hγ
  have h1 := tendsto_pair hKU H ((hc.tendsto x₀).comp hx)
  have h2 := h1.add ((hQ.mul hT).mul_const (∫ z, φ z))
  have e0 := e γ₀ h₀ x₀
  show Tendsto _ atTop (𝓝 (chg γ₀ hWin (affChart (Real.exp t₀.re) t₀.im) h₀ φ))
  rw [show chg γ₀ hWin (affChart (Real.exp t₀.re) t₀.im) h₀ φ = _ from e0]
  refine h2.congr' (hxe.mono fun n hn => ?_)
  have := e (γ n) (h n) (x n)
  rw [hn] at this
  exact this.symm

end CriticalFK.P99
