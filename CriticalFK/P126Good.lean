import CriticalFK.P126Compare
import CriticalFK.P124Base
import SmallGammaGeodesics.CC.ConfMetric
import SmallGammaGeodesics.CC.Prop21Good

/-! Good whole-plane fields: one deterministic functional reads the internal metrics of `k + f`
for all continuous `f` at once, and Weyl scaling holds for all `f` at once. Lengths of paths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06

/-- The local functionals. -/
abbrev Fun := ∀ U : TopologicalSpace.Opens ℂ, DistOn U → ℂ → ℂ → ℝ≥0∞

/-- `c ↦ e^c` in `[0,∞]`. -/
def ex (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp c)

theorem ex_add (a b : ℝ) : ex (a + b) = ex a * ex b := ofReal_exp_add a b
theorem ex_mono {a b : ℝ} (h : a ≤ b) : ex a ≤ ex b := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

structure GP (G : Fun) (k : DistC) : Prop where
  len : ∀ f : C(ℂ, ℝ), (proxy (addFun k f)).IsLength
  read : ∀ (f : C(ℂ, ℝ)) (U : TopologicalSpace.Opens ℂ) (z w : ℂ),
    G U (restrictTo U (addFun k f)) z w = (proxy (addFun k f)).internal U z w
  weyl : ∀ (f f' : C(ℂ, ℝ)) (U : Set ℂ), IsOpen U → ∀ b : ℝ, (∀ x ∈ U, xi0 * f' x ≤ xi0 * f x + b) →
    ∀ z w, (proxy (addFun k f')).internal U z w ≤ ex b * (proxy (addFun k f)).internal U z w

theorem addFun_zero (k : DistC) : addFun k 0 = k := by
  rw [addFun, LQGMetric.GM.ofCont_zero_eq, add_zero]

theorem GP.add {G : Fun} {k : DistC} (h : GP G k) (g : C(ℂ, ℝ)) : GP G (addFun k g) where
  len f := by rw [LQGMetric.DFGPS.T12.addFun_addFun']; exact h.len _
  read f U z w := by rw [LQGMetric.DFGPS.T12.addFun_addFun']; exact h.read _ U z w
  weyl f f' U hU b hb z w := by
    rw [LQGMetric.DFGPS.T12.addFun_addFun', LQGMetric.DFGPS.T12.addFun_addFun']
    refine h.weyl _ _ U hU b (fun x hx => ?_) z w
    have := hb x hx
    simp only [ContinuousMap.add_apply]; linarith

theorem GP.isLength {G : Fun} {k : DistC} (h : GP G k) : (proxy k).IsLength := by
  have := h.len 0; rwa [addFun_zero] at this

theorem GP.read0 {G : Fun} {k : DistC} (h : GP G k) (U : TopologicalSpace.Opens ℂ) (z w : ℂ) :
    G U (restrictTo U k) z w = (proxy k).internal U z w := by
  have := h.read 0 U z w; rwa [addFun_zero] at this

/-- **Almost every field is good.** -/
theorem exists_gp (hN : NormalizedProxy proxy) : ∃ G : Fun, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistC), IsGFFPlusCont h P → ∀ᵐ ω ∂P, GP G (h ω) := by
  obtain ⟨hS, hL⟩ := hN
  obtain ⟨hg0, hg2, hx, -⟩ := gamma0_spec
  obtain ⟨G, -, hG⟩ := P124.exists_universal hg0 hg2 hS hL
  refine ⟨G, fun Ω _ P _ h hh => ?_⟩
  obtain ⟨h₀, g, hh₀, -, he⟩ := LQGMetric.DFGPS.T12.isGFFPlusCont_decomp hh
  filter_upwards [hG P h₀ hh₀, SmallGammaGeodesics.CC.ae_internal_addFun_eq_weylScaleOn hS
    (SmallGammaGeodesics.CC.isGFFPlusCont_of_wp hh₀.1)] with ω h1 h2
  rw [he ω]
  refine GP.add ⟨fun f => (h1 f).1, fun f => (h1 f).2, fun f f' U hU b hb z w => ?_⟩ _
  rw [h2 U hU, h2 U hU]
  have e : ex b * weylScaleOn (xiGamma gamma0) f (proxy (h₀ ω)) U z w =
      weylScaleOn (xiGamma gamma0) (f + ContinuousMap.const ℂ (b / xi0)) (proxy (h₀ ω)) U z w := by
    rw [SmallGammaGeodesics.CC.weylScaleOn_add_const]
    have : xiGamma gamma0 * (b / xi0) = b := mul_div_cancel₀ b hx.ne'
    rw [this]; rfl
  rw [e]
  refine weylScaleOn_mono fun x hx' => ?_
  have h3 := hb x hx'
  have h4 : xi0 * (b / xi0) = b := mul_div_cancel₀ b hx.ne'
  show xi0 * f' x ≤ xi0 * (f x + b / xi0)
  rw [mul_add, h4]; exact h3

/-! ### Lengths -/

/-- The metric of the field `k`, with values in `[0,∞]`. -/
def mt (k : DistC) (x y : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((proxy k).1 (x, y))

theorem isTri_internal (M : ContMetric) (S : Set ℂ) : IsTri S (M.internal S) :=
  ⟨fun x hx => MetricGeometry.internalEDist_self (X := M.Space) ⟨x, hx, rfl⟩,
    fun x _ y _ => SmallGammaGeodesics.CC.ContMetric.internal_comm M S x y,
    fun x _ y _ z _ => SmallGammaGeodesics.CC.ContMetric.internal_triangle M S x y z⟩

theorem isTri_mt (M : ContMetric) : IsTri univ fun x y => ENNReal.ofReal (M.1 (x, y)) := by
  have n : ∀ p, 0 ≤ M.1 p := fun p => dist_nonneg (x := M.pt p.1) (y := M.pt p.2)
  refine ⟨fun x _ => ?_, fun x _ y _ => ?_, fun x _ y _ z _ => ?_⟩
  · show ENNReal.ofReal (M.1 (x, x)) = 0
    rw [M.2.self_eq_zero, ENNReal.ofReal_zero]
  · show ENNReal.ofReal (M.1 (x, y)) = ENNReal.ofReal (M.1 (y, x))
    rw [M.2.symm]
  · show ENNReal.ofReal (M.1 (x, z)) ≤ _
    rw [← ENNReal.ofReal_add (n _) (n _)]
    exact ENNReal.ofReal_le_ofReal (M.2.triangle x y z)

theorem internal_near (M : ContMetric) (hM : M.IsLength) {S : Set ℂ} (hS : IsOpen S) {y₀ : ℂ} (hy : y₀ ∈ S) :
    ∃ N ∈ 𝓝 y₀, ∀ x ∈ N, ∀ y ∈ N, M.internal S x y = ENNReal.ofReal (M.1 (x, y)) := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 hS y₀ hy
  obtain ⟨δ, hδ, h⟩ := M.2.euclidean_of_small y₀ r hr
  have hc : Tendsto (fun z => M.1 (y₀, z)) (𝓝 y₀) (𝓝 0) := by
    have := (M.1.continuous.comp (Continuous.prodMk_right y₀)).tendsto y₀
    simp only [Function.comp_apply, M.2.self_eq_zero] at this
    exact this
  refine ⟨_, hc.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 3 by positivity)), fun x hx y hy => ?_⟩
  have hx : M.1 (y₀, x) < δ / 3 := hx
  have hy : M.1 (y₀, y) < δ / 3 := hy
  have hsub : Metric.eball (M.pt x) (ENNReal.ofReal (2 * δ / 3)) ⊆ M.pt '' S := by
    intro z hz
    have h1 : M.1 (x, z) < 2 * δ / 3 := by
      rw [Metric.mem_eball, edist_comm, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hz; exact hz
    refine ⟨z, hrS ?_, rfl⟩
    have h2 := M.2.triangle y₀ x z
    exact mem_ball_iff_norm'.2 (h z (by linarith))
  have h0 : edist (M.pt x) (M.pt y) = ENNReal.ofReal (M.1 (x, y)) := edist_dist (α := M.Space) _ _
  have h2 := M.2.triangle x y₀ y
  rw [M.2.symm x y₀] at h2
  have h1 := MetricGeometry.internalEDist_eq_edist_of_ball_subset (X := M.Space) hM hsub
    (y := M.pt y) (by rw [h0]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  exact h1.trans h0

/-- **The length of a path does not see the window.** -/
theorem length_internal (M : ContMetric) (hM : M.IsLength) {S : Set ℂ} (hS : IsOpen S) {p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hpS : ∀ t ∈ Icc a b, p t ∈ S) :
    length (M.internal S) p a b = length (fun x y => ENNReal.ofReal (M.1 (x, y))) p a b := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [length_self (isTri_internal M S) (hpS a (by simp)), length_self (isTri_mt M) (mem_univ _)]
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs => by
    have := sub_pos.2 hab
    constructor <;> nlinarith [hs.1, hs.2]
  rw [← length_affine _ p hab, ← length_affine _ p hab]
  refine length_eq_of_local (isTri_internal M S) (isTri_mt M) (fun s hs => hpS _ (hm s hs)) (fun _ _ => mem_univ _) ?_
  intro t₀ ht₀
  obtain ⟨N, hN, hNe⟩ := internal_near M hM hS (hpS _ (hm t₀ ht₀))
  have hc : ContinuousOn (fun s : ℝ => p (a + s * (b - a))) (Icc 0 1) :=
    hp.comp (by fun_prop) hm
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 (hc t₀ ht₀ hN)
  refine ⟨δ, hδ, fun s t hs ht hst h1 h2 => length_congr fun u hu v hv _ => ?_⟩
  have key : ∀ w ∈ Icc s t, p (a + w * (b - a)) ∈ N := fun w hw => by
    refine hδN ⟨?_, hs.1.trans hw.1, hw.2.trans ht.2⟩
    have a1 := abs_lt.1 h1; have a2 := abs_lt.1 h2
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  exact hNe _ (key u hu) _ (key v hv)

/-- Fields which agree on a window measure the paths of the window in the same way. -/
theorem GP.length_eq {G : Fun} {k k' : DistC} (h : GP G k) (h' : GP G k') {W : TopologicalSpace.Opens ℂ}
    (e : restrictTo W k = restrictTo W k') {p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hpS : ∀ t ∈ Icc a b, p t ∈ (W : Set ℂ)) :
    length (mt k) p a b = length (mt k') p a b := by
  have h1 := length_internal _ h.isLength W.isOpen hab hp hpS
  have h2 := length_internal _ h'.isLength W.isOpen hab hp hpS
  refine h1.symm.trans (Eq.trans (length_congr fun s _ t _ _ => ?_) h2)
  rw [← h.read0, ← h'.read0, e]

/-- **Weyl scaling of lengths near a point.** -/
theorem GP.weyl_length {G : Fun} {k : DistC} (h : GP G k) (f : C(ℂ, ℝ)) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ Metric.ball z r) →
      ex (xi0 * f z - ε) * length (mt k) p a b ≤ length (mt (addFun k f)) p a b ∧
      length (mt (addFun k f)) p a b ≤ ex (xi0 * f z + ε) * length (mt k) p a b := by
  have hc : Continuous fun x => xi0 * f x := continuous_const.mul f.continuous
  obtain ⟨r, hr, hrf⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := z)) ε hε
  refine ⟨r, hr, fun p a b hab hp hpS => ?_⟩
  have h1 := length_internal _ h.isLength (Metric.isOpen_ball (x := z) (ε := r)) hab hp hpS
  have h2 := length_internal _ (h.add f).isLength (Metric.isOpen_ball (x := z) (ε := r)) hab hp hpS
  have b1 : ∀ x ∈ Metric.ball z r, xi0 * f x ≤ xi0 * (0 : C(ℂ, ℝ)) x + (xi0 * f z + ε) := fun x hx => by
    have := (abs_lt.1 (hrf hx)).2
    simp only [ContinuousMap.zero_apply, mul_zero, zero_add]; linarith
  have b2 : ∀ x ∈ Metric.ball z r, xi0 * (0 : C(ℂ, ℝ)) x ≤ xi0 * f x + (-(xi0 * f z - ε)) := fun x hx => by
    have := (abs_lt.1 (hrf hx)).1
    simp only [ContinuousMap.zero_apply, mul_zero]; linarith
  have w1 := fun x y => h.weyl _ _ _ Metric.isOpen_ball _ b1 x y
  have w2 := fun x y => h.weyl _ _ _ Metric.isOpen_ball _ b2 x y
  simp only [addFun_zero] at w1 w2
  have e1 : length (mt k) p a b = _ := h1.symm
  have e2 : length (mt (addFun k f)) p a b = _ := h2.symm
  rw [e1, e2]
  constructor
  · have := length_le_mul (a := a) (b := b) (p := p) (q := p) fun s _ t _ _ => w2 (p s) (p t)
    calc _ ≤ ex (xi0 * f z - ε) * (ex (-(xi0 * f z - ε)) * _) := mul_le_mul_right this _
      _ = _ := by rw [← mul_assoc, ← ex_add, add_neg_cancel]; simp [ex]
  · exact length_le_mul fun s _ t _ _ => w1 (p s) (p t)

end CriticalFK.P126
