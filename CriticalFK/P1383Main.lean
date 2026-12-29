import CriticalFK.P1383Conj
import CriticalFK.P1383Sign
import CriticalFK.P1440
import CriticalFK.P1441Main
import CriticalFK.P1443
import CriticalFK.P541Close
import CriticalFK.P541Affine
import CriticalFK.P703Plan

/-! P1383: density budgets on the whole sphere from budgets on compact sets of the plane, convergent tests and the
quarter-turn symmetry (pp. 147--150). The constants of C8.4b depend on the chart radius, so they say nothing uniform near
infinity; the limits of the charts on the plane are affine up to a conjugation, and this gives the rings near infinity. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P1383
open CriticalFK.S15 CriticalFK.P541

variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere}

/-- The directional readings at a point of differentiability of a limit along a subsequence. -/
theorem reader_eq (ht : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop (𝓝 c))
    {s : ℕ → ℕ} (hs : StrictMono s) {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ}
    (h : PlaneLimit (fun n => f (s n)) μ G) {z : ℂ} {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt G A z)
    (hd : (S16.differentialMatrix A).det ≠ 0) (i : Fin 4) :
    S16.directionalReader (S16.rectangleProfile f z) i = ‖A (S16.axis i)‖ ^ 2 / |(S16.differentialMatrix A).det| := by
  have hv : ‖S16.axis i‖ = 1 := P30.norm_axis i
  have hv0 : S16.axis i ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have hm : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hlow : ∀ N : ℕ, S16.linearRectangleEL A ((N : ℝ) + 1) (S16.axis i) ≤
      limsup (fun k => S16.rectangleProfile f z k N i) atTop := fun N => by
    rw [← (P1443.tendsto_E h.cont h.inj hA hd hv one_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun m => ?_)
    have := P1443.le_limsup hs h z hv0 (hm m) (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    rw [mul_one]
    exact this
  have hupp : ∀ N : ℕ, limsup (fun k => S16.rectangleProfile f z k N i) atTop ≤
      S16.linearRectangleEL A ((N : ℝ) + 3) (S16.axis i) := fun N => by
    rw [← (P1443.tendsto_E h.cont h.inj hA hd hv (P1443.thin_pos N) (by positivity)).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun m => ?_)
    have ht1 : P1443.thin N < 1 := by unfold P1443.thin; rw [div_lt_one (by positivity)]; linarith
    have ht2 : P1443.thin N * ((N : ℝ) + 3) = (N : ℝ) + 5 / 2 := by unfold P1443.thin; field_simp
    refine P1443.limsup_le ht hs h z hv0 (mul_pos (hm m) (P1443.thin_pos N))
      (mul_lt_of_lt_one_right (hm m) ht1) (by positivity) (by positivity) ?_
    rw [mul_assoc, ht2]; exact mul_lt_mul_of_pos_left (by linarith) (hm m)
  have hlim := P30.linear_limit A (S16.axis i) hd hv
  have h3 : Tendsto (fun N : ℕ => S16.linearRectangleEL A ((N : ℝ) + 3) (S16.axis i) / ENNReal.ofReal ((N : ℝ) + 1)) atTop
      (𝓝 (ENNReal.ofReal (‖A (S16.axis i)‖ ^ 2 / |(S16.differentialMatrix A).det|))) := by
    have h4 := ENNReal.Tendsto.mul (hlim.comp (tendsto_add_atTop_nat 2)) (Or.inr ENNReal.one_ne_top)
      P1443.tendsto_ratio (Or.inl one_ne_zero)
    rw [mul_one] at h4
    refine h4.congr fun N => ?_
    have e : ((N + 2 : ℕ) : ℝ) + 1 = (N : ℝ) + 3 := by push_cast; ring
    have hp : ENNReal.ofReal ((N : ℝ) + 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    change S16.linearRectangleEL A (((N + 2 : ℕ) : ℝ) + 1) _ / ENNReal.ofReal (((N + 2 : ℕ) : ℝ) + 1) * _ = _
    rw [e, ← mul_div_assoc, ENNReal.div_mul_cancel hp ENNReal.ofReal_ne_top]
  rw [S16.directionalReader, (tendsto_of_tendsto_of_tendsto_of_le_of_le hlim h3
    (fun N => ENNReal.div_le_div_right (hlow N) _) fun N => ENNReal.div_le_div_right (hupp N) _).limsup_eq,
    ENNReal.toReal_ofReal (by positivity)]

/-- The planar limit of the conjugate charts. -/
theorem planeLimit_conj {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ} (h : PlaneLimit f μ G) :
    PlaneLimit (fun n => (f n).trans P703.conjSphere) ((P703.conjSphere.trans μ).trans P703.conjSphere)
      (fun z => conj (G z)) where
  mobius := conj_mobius h.mobius
  cont := Complex.continuous_conj.comp h.cont
  inj := (starRingEnd ℂ).injective.comp h.inj
  unif := fun K hK => by
    have h1 := (CompactSpace.uniformContinuous_of_continuous P703.conjSphere.continuous).comp_tendstoUniformlyOn
      (h.unif K hK)
    refine h1.congr (Eventually.of_forall fun n z _ => ?_)
    change P703.conjSphere (μ (f n (pt z))) =
      P703.conjSphere (μ (P703.conjSphere (P703.conjSphere (f n (pt z)))))
    rw [conj_conj]
  inverse := by
    obtain ⟨k, hk⟩ := h.inverse
    refine ⟨k.comp ⟨P703.conjSphere.symm, P703.conjSphere.symm.continuous⟩, ?_⟩
    exact hk.comp P703.conjSphere.symm

theorem weakPartials_conj {G : ℂ → ℂ} (h : WeakPartials G) : WeakPartials fun z => conj (G z) := by
  intro φ i
  have hf : ∀ z, fderiv ℝ (fun z => conj (G z)) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G z) := fun z =>
    Complex.conjCLE.comp_fderiv
  have e1 : ∀ (r : ℝ) (w : ℂ), r • conj w = conj (r • w) := fun r w => by
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have h1 := congrArg conj (h φ i)
  rw [map_neg, ← integral_conj, ← integral_conj] at h1
  simp only [hf]
  simp only [e1]
  refine h1.trans ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact (e1 _ _).symm

/-- **Limits of subsequences are Möbius maps up to a conjugation.** -/
theorem mobius_limit {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere} (hb : PlaneBudgets f)
    (hi : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (ht : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop (𝓝 c))
    (hq : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile f z) i =
      S16.directionalReader (S16.rectangleProfile f z) (S16.quarterAxis i))
    {r : ℕ → ℕ} (hr : StrictMono r) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ N : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius N ∧
      (TendstoUniformly (fun n => f (r (s n))) N atTop ∨
        TendstoUniformly (fun n => (f (r (s n))).trans P703.conjSphere) N atTop) := by
  obtain ⟨s, hs, μ, G, hl⟩ := P1441.Gap2_of (fun n => f (r n)) (fun n => a (r n)) b (hb.sub hr) hi
    (fun i => (ha i).comp hr.tendsto_atTop) fun n => hm (r n)
  refine ⟨s, hs, ?_⟩
  obtain ⟨hw, hd⟩ := metric_limit (hb.sub (hr.comp hs)) hl
  have hn : ∀ᵐ z, DifferentiableAt ℝ G z ∧ (S16.differentialMatrix (fderiv ℝ G z)).det ≠ 0 ∧
      ‖fderiv ℝ G z (S16.axis 0)‖ = ‖fderiv ℝ G z (S16.axis 1)‖ ∧
      ‖fderiv ℝ G z (S16.axis 2)‖ = ‖fderiv ℝ G z (S16.axis 3)‖ := by
    filter_upwards [hd, hq] with z ⟨hz, hdet⟩ hqz
    have key := reader_eq ht (hr.comp hs) hl hz.hasFDerivAt hdet
    have eq : ∀ i, ‖fderiv ℝ G z (S16.axis i)‖ = ‖fderiv ℝ G z (S16.axis (S16.quarterAxis i))‖ := fun i => by
      have h1 := hqz i
      rw [key, key] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((div_left_inj' (abs_pos.2 hdet).ne').1 h1)
    exact ⟨hz, hdet, eq 0, eq 2⟩
  have fin : ∀ {F : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {ν : ST2.Sphere ≃ₜ ST2.Sphere} {H : ℂ → ℂ}, PlaneLimit F ν H →
      WeakPartials H → (∀ᵐ z, 0 < (S16.differentialMatrix (fderiv ℝ H z)).det ∧
        ‖fderiv ℝ H z 1‖ = ‖fderiv ℝ H z Complex.I‖ ∧
        ‖fderiv ℝ H z (S16.axis 2)‖ = ‖fderiv ℝ H z (S16.axis 3)‖) →
      ∃ N : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius N ∧ TendstoUniformly (fun n => F n) N atTop := by
    intro F ν H h1 h2 h3
    obtain ⟨α, β, hα, hH⟩ := affine_of h1.cont h1.inj h2 h3
    obtain ⟨N, hN, hu⟩ := uniform_of_affine h1 hα hH
    refine ⟨N.trans ν.symm, ?_, hu⟩
    have := P46.isMobius_symm _ (mobius_of_affine h1.mobius hα hN)
    rwa [Homeomorph.symm_symm] at this
  rcases one_sign hl.cont hl.inj with hp | hp
  · obtain ⟨N, hN, hu⟩ := fin hl hw (by
      filter_upwards [hn] with z ⟨h1, h2, h3, h4⟩
      exact ⟨lt_of_le_of_ne (hp z _ h1.hasFDerivAt) h2.symm, h3, h4⟩)
    exact ⟨N, hN, Or.inl hu⟩
  · obtain ⟨N, hN, hu⟩ := fin (planeLimit_conj hl) (weakPartials_conj hw) (by
      filter_upwards [hn] with z ⟨h1, h2, h3, h4⟩
      have hf : fderiv ℝ (fun z => conj (G z)) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G z) :=
        Complex.conjCLE.comp_fderiv
      have hnorm : ∀ w, ‖fderiv ℝ (fun z => conj (G z)) z w‖ = ‖fderiv ℝ G z w‖ := fun w => by
        rw [hf]; exact Complex.norm_conj _
      refine ⟨?_, ?_, ?_⟩
      · rw [hf, det_conj]
        exact neg_pos.2 (lt_of_le_of_ne (hp z _ h1.hasFDerivAt) h2)
      · rw [hnorm, hnorm]; exact h3
      · rw [hnorm, hnorm]; exact h4)
    exact ⟨N, hN, Or.inr hu⟩

/-- **Budgets on the whole sphere from budgets on the plane**, for one sequence of charts. -/
theorem densityBudgets_of_plane {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere} (hb : PlaneBudgets f)
    (hi : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (ht : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop (𝓝 c))
    (hq : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile f z) i =
      S16.directionalReader (S16.rectangleProfile f z) (S16.quarterAxis i)) : S16.DensityBudgets f := by
  refine ⟨fun δ hδ => ?_, fun χ hχ K _ q hq1 => ?_⟩
  · obtain ⟨c, hc, h1⟩ := hb.1 δ hδ
    have hc0 : 0 < min c 1 := lt_min hc one_pos
    have hct : min c 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    exact ⟨1, 2 / min c 1, one_pos, ENNReal.div_pos two_ne_zero hct, ENNReal.div_lt_top (by norm_num) hc0.ne',
      h1.mono fun n hn => budget_of_le hc0 hct ((min_le_left _ _).trans hn)⟩
  · have hpi := Real.pi_pos
    set c : ℝ≥0∞ := ENNReal.ofReal (((q - 1) / 3) ^ 2 / (Real.pi * ((1 + 2 * q) / 3) ^ 2)) with hc
    have h1 : 0 < (q - 1) / 3 := by linarith
    have h2 : 0 < (1 + 2 * q) / 3 := by linarith
    have hc0 : 0 < c := ENNReal.ofReal_pos.2 (by positivity)
    refine ⟨1, 2 / c, one_pos, ENNReal.div_pos two_ne_zero ENNReal.ofReal_ne_top,
      ENNReal.div_lt_top (by norm_num) hc0.ne', fun x r hr _ => ?_⟩
    have key : ∀ᶠ n in atTop, c ≤ S16.imageEL (χ.trans (f n)) (S16.planarRing x r (q * r)) := by
      by_contra hcon
      obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
      obtain ⟨s, -, N, hN, hu⟩ := mobius_limit hb hi ha hm ht hq hφ
      have hN' : ST2.IsMobius (χ.trans N) := P46.isMobius_trans N χ hN hχ
      rcases hu with hu | hu
      · have hu' : TendstoUniformly (fun n => χ.trans (f (φ (s n)))) (χ.trans N) atTop := hu.comp χ
        obtain ⟨n, hn⟩ := (rings_of_tendsto hN' hu' (x := x) hr hq1).exists
        exact hbad _ hn
      · have hu' : TendstoUniformly (fun n => χ.trans ((f (φ (s n))).trans P703.conjSphere)) (χ.trans N) atTop :=
          hu.comp χ
        obtain ⟨n, hn⟩ := (rings_of_tendsto hN' hu' (x := x) hr hq1).exists
        exact hbad _ (hn.trans_eq (imageEL_conj (χ.trans (f (φ (s n)))) _ _ _))
    exact key.mono fun n hn => budget_of_le hc0 ENNReal.ofReal_ne_top hn

section Surface
open CriticalFK.I01
variable {Ω : Type} [MeasurableSpace Ω]

/-- The same on a surface of either kind (random size, or n edges). -/
theorem surface_budgets {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (hl : HasRawELLimits x (fun _ => 1))
    (hp : ∀ᵐ ω ∂x.primary.law, PlaneBudgets (primaryCoordinate x.primary ω))
    (hr : ∀ᵐ ω ∂x.primary.law, ∀ᵐ z ∂(volume : Measure ℂ), ∀ i,
      S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) i =
        S16.directionalReader (S16.rectangleProfile (primaryCoordinate x.primary ω) z) (S16.quarterAxis i)) :
    ∀ᵐ ω ∂x.primary.law, S16.DensityBudgets (primaryCoordinate x.primary ω) := by
  filter_upwards [P703.surface_marks hx, P703.raw_tests hl, hp, hr, (P703.surface_basic hx).2.2.2.2]
    with ω h1 h2 h3 h4 h5
  exact densityBudgets_of_plane h3 h1
    (a := fun j i => x.primary.placement ω j ((x.primary.finite j ω).2.1.1.2.val i))
    h5.2.2.2.2.1 (fun j i => P703.primary_marks x.primary ω j i) h2 h4

/-- Budgets on compact sets of the plane, random size. -/
theorem plane_budgets (h : C8_4b) {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x)
    (hs : IsSharedInput (inputLaw x)) (hl : HasRawELLimits x (fun _ => 1)) :
    ∀ᵐ ω ∂x.primary.law, PlaneBudgets (primaryCoordinate x.primary ω) := by
  have h1 : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂x.primary.law, ∀ z s, P542.Allowed n z s → ∀ᶠ j in atTop,
      ENNReal.ofReal c ≤ extremalLength roundArea
        (P542.ringFam (primaryCoordinate x.primary ω j) n ⟨z, s, 1, 2⟩) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨1, one_pos, Eventually.of_forall fun ω z s hz => ?_⟩
      have := hz.2.1 (Metric.mem_closedBall_self (by linarith [hz.1]))
      simp at this
    · exact (P542.c84b_iff _).1 (h Ω x hx hs hl n (by exact_mod_cast hn))
  choose c hc h1 using h1
  filter_upwards [ae_all_iff.2 h1] with ω hω
  exact P1440.planeBudgets_of_rings fun n => ⟨c n, hc n, hω n⟩

end Surface

/-- **`P703.Gap2`** from C8.4b and the quarter-turn symmetry of the germs (`P703.Gap4`, P1385). -/
theorem Gap2_of (h : CriticalFK.I01.C8_4b) (hq : CriticalFK.P703.Gap4) : CriticalFK.P703.Gap2 :=
  fun Ω _ x hx hs hl => surface_budgets (κ := .free) hx hl (plane_budgets h hx hs hl) (hq Ω x hx hs hl)

end CriticalFK.P1383

#print axioms CriticalFK.P1383.densityBudgets_of_plane
#print axioms CriticalFK.P1383.Gap2_of
#print axioms CriticalFK.P703.Gap2
