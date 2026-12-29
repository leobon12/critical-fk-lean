import CriticalFK.P703Rect
import CriticalFK.P351Main
import CriticalFK.P30Weak2
import CriticalFK.P46ChartReads
import CriticalFK.P637DiskView
import MoT.SRO5A

/-! P703: the deterministic part of Proposition 8.5 (pp. 149-150). If the rational tests converge and
the directional readings do not change under a quarter turn at almost every point, then the
coordinates converge to the Möbius map which puts the marks at 0, 1, ∞. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P703
open CriticalFK.S15

/-- A tensor of determinant one read from four directions with quarter-turn symmetry is one. -/
theorem distortion_one {A : ℂ →L[ℝ] ℂ} (hd : 0 < (S16.differentialMatrix A).det)
    {R : ℕ → ℕ → Fin 4 → ℝ≥0∞} (h : S16.tensorReader R = S16.distortionTensor A)
    (hq : ∀ i, S16.directionalReader R i = S16.directionalReader R (S16.quarterAxis i)) :
    S16.distortionTensor A = 1 := by
  have h01 : S16.directionalReader R 0 = S16.directionalReader R 1 := by
    simpa [S16.quarterAxis] using hq 0
  have h23 : S16.directionalReader R 2 = S16.directionalReader R 3 := by
    simpa [S16.quarterAxis] using hq 2
  set q := S16.directionalReader R 1 with hqdef
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [S16.tensorReader, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h01, h23, sub_self, zero_div, ← hqdef]
    at e00 e01 e10 e11
  have hdet : (S16.distortionTensor A).det = 1 := by
    rw [S16.distortionTensor, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, abs_of_pos hd]
    simp only [Fintype.card_fin]
    field_simp
  rw [Matrix.det_fin_two, ← e00, ← e01, ← e10, ← e11] at hdet
  have hpos : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q = 1 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j
  · change S16.distortionTensor A 0 0 = _; rw [← e00, hq1]; rfl
  · change S16.distortionTensor A 0 1 = _; rw [← e01]; rfl
  · change S16.distortionTensor A 1 0 = _; rw [← e10]; rfl
  · change S16.distortionTensor A 1 1 = _; rw [← e11, hq1]; rfl

theorem normalizing_marks {b : Fin 3 → ST2.Sphere} (hb : Function.Injective b) (i : Fin 3) :
    ST2.normalizingMap b (ST2.standardMarks i) = b i :=
  (ST2.normalizingMap_spec hb).2 i

/-- A homeomorphism of the sphere which is holomorphic off the pole and its preimage and which has the
three marks at 0, 1, ∞ is the prescribed Möbius map. -/
theorem eq_prescribed (g : ST2.Sphere ≃ₜ ST2.Sphere) (b : Fin 3 → ST2.Sphere)
    (hg : ∀ z, g (pt z) ≠ pole → DifferentiableAt ℂ (S16.planarVersion g) z)
    (hb : Function.Injective b) (hm : ∀ i, g (b i) = ST2.standardMarks i) :
    g = S16.prescribedNormalization b := by
  set M := ST2.normalizingMap b with hM
  have hMm : ST2.IsMobius M := P46.normalizingMap_mobius b
  have hMb : ∀ i, M (ST2.standardMarks i) = b i := normalizing_marks hb
  let h : ST2.Sphere ≃ₜ ST2.Sphere := M.trans g
  have hh : ∀ i, h (ST2.standardMarks i) = ST2.standardMarks i := fun i => by
    change g (M _) = _; rw [hMb, hm]
  have h0 : h (pt 0) = pt 0 := hh 0
  have h1 : h (pt 1) = pt 1 := hh 1
  have hp : h pole = pole := hh 2
  have hne : ∀ w : ℂ, h (pt w) ≠ pole := fun w e =>
    OnePoint.coe_ne_infty w (h.injective (e.trans hp.symm))
  let k : ℂ → ℂ := fun w => P30.val (h (pt w))
  have hk : ∀ w, pt (k w) = h (pt w) := fun w => P30.pt_val (hne w)
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w : ℂ => h (pt w)) (P30.continuousAt_val (hne w))
      (h.continuous.comp OnePoint.continuous_coe).continuousAt
  have hki : Function.Injective k := fun u w e => OnePoint.coe_injective
    (h.injective (by have := congrArg pt e; rwa [hk, hk] at this))
  have hkd1 : ∀ w, M (pt w) ≠ pole → DifferentiableAt ℂ k w := fun w hw => by
    have d1 : DifferentiableAt ℂ (fun u : ℂ => P30.val (M (pt u))) w := P637.mobius_holo hMm hw
    have e1 : pt (P30.val (M (pt w))) = M (pt w) := P30.pt_val hw
    have d2 : DifferentiableAt ℂ (S16.planarVersion g) (P30.val (M (pt w))) :=
      hg _ (by rw [e1]; exact hne w)
    refine (d2.comp w d1).congr_of_eventuallyEq ?_
    have ho : IsOpen {u : ℂ | M (pt u) ≠ pole} :=
      isOpen_ne_fun (M.continuous.comp OnePoint.continuous_coe) continuous_const
    filter_upwards [ho.mem_nhds hw] with u hu
    change P30.val (g (M (pt u))) = P30.val (g (pt (P30.val (M (pt u)))))
    rw [P30.pt_val hu]
  have hkd : Differentiable ℂ k := fun w => by
    by_cases hw : M (pt w) = pole
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall fun u hu => hkd1 u fun e => hu ?_)
        hkc.continuousAt).differentiableAt
      exact OnePoint.coe_injective (M.injective (e.trans hw.symm))
    · exact hkd1 w hw
  have hinf : Tendsto k (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact]
    have t1 : Tendsto (fun w : ℂ => h (pt w)) (cocompact ℂ) (𝓝 pole) := by
      have t2 := h.continuous.tendsto pole
      rw [hp] at t2
      rw [← coclosedCompact_eq_cocompact (X := ℂ)]
      exact t2.comp OnePoint.tendsto_coe_infty
    have t3 : Tendsto (fun w : ℂ => (pt (k w) : ST2.Sphere)) (cocompact ℂ) (𝓝 pole) :=
      t1.congr fun w => (hk w).symm
    rw [← coclosedCompact_eq_cocompact (X := ℂ)]
    rw [← coclosedCompact_eq_cocompact] at t3
    have t4 : Tendsto k (coclosedCompact ℂ) (comap OnePoint.some (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 t3
    rwa [OnePoint.comap_coe_nhds_infty] at t4
  obtain ⟨a, -, ha⟩ := MoT.SRO5.plane_auto hkd hki (by
    change P30.val (h (pt 0)) = 0; rw [h0]; rfl) hinf
  have ha1 : a = 1 := by
    have e1 : k 1 = 1 := by change P30.val (h (pt 1)) = 1; rw [h1]; rfl
    rw [ha] at e1
    simpa [MoT.mulChart] using e1
  have hid : ∀ y, h y = y := fun y => by
    induction y using OnePoint.rec with
    | infty => exact hp
    | coe z =>
      have e1 : k z = z := by rw [ha, ha1]; simp [MoT.mulChart]
      change h (pt z) = pt z
      rw [← hk, e1]
  ext y
  change g y = M.symm y
  have := hid (M.symm y)
  change g (M (M.symm y)) = _ at this
  rwa [M.apply_symm_apply] at this

variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere}

theorem budgets_subseq (hd : S16.DensityBudgets f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    S16.DensityBudgets (fun n => f (φ n)) := by
  refine ⟨fun δ hδ => ?_, fun χ hχ K hK q hq => ?_⟩
  · obtain ⟨a, E, h1, h2, h3, h4⟩ := hd.1 δ hδ
    exact ⟨a, E, h1, h2, h3, hφ.tendsto_atTop.eventually h4⟩
  · obtain ⟨a, E, h1, h2, h3, h4⟩ := hd.2 χ hχ K hK q hq
    exact ⟨a, E, h1, h2, h3, fun x r hr hx => hφ.tendsto_atTop.eventually (h4 x r hr hx)⟩

/-- Every subsequential limit is the prescribed Möbius map. -/
theorem limit_eq (hd : S16.DensityBudgets f) (ho : ∀ n, S16.PositiveOrientation (f n))
    (hb : Function.Injective b) (hab : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (htest : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (testFamily (f n) q k)) atTop (𝓝 c))
    (hq : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile f z) i =
      S16.directionalReader (S16.rectangleProfile f z) (S16.quarterAxis i))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hg : TendstoUniformly (fun n => f (φ n)) g atTop) : g = S16.prescribedNormalization b := by
  have hd' : S16.DensityBudgets (fun n => f (φ n)) := budgets_subseq hd hφ
  have hcomp := (P350.U8_5a_of f a b hd hb hab hm).2.1
  have hprof : ∀ z, S16.rectangleProfile (fun n => f (φ n)) z = S16.rectangleProfile f z := by
    intro z; funext k N i
    have hv : S16.axis i ≠ 0 := norm_ne_zero_iff.1 (by rw [P30.norm_axis i]; exact one_ne_zero)
    obtain ⟨c, hc⟩ := rectangles_converge hcomp htest z hv
      (r := 1 / ((k : ℝ) + 1)) (L := (N : ℝ) + 1) (by positivity) (by positivity)
    exact (hc.comp hφ.tendsto_atTop).limsup_eq.trans hc.limsup_eq.symm
  refine eq_prescribed g b (fun z hz => ?_) hb fun i => ?_
  · have hopen : IsOpen {w : ℂ | g (pt w) ≠ pole} :=
      isOpen_ne_fun (g.continuous.comp OnePoint.continuous_coe) continuous_const
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen z hz
    let U : Window := ⟨Metric.ball z (δ / 2), Metric.isOpen_ball⟩
    have hcl : closure (points U) ⊆ Metric.ball z δ :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨-, hW, hae⟩ := P351.U8_5b_of (fun n => f (φ n)) g hd' (fun n => ho _) hg U
      (Metric.isBounded_ball.isCompact_closure) fun w hw => hball (hcl hw)
    have hc : ContinuousOn (S16.planarVersion g) (points U) := fun w hw =>
      (ContinuousAt.comp (f := fun w : ℂ => g (pt w))
        (P30.continuousAt_val (hball (hcl (subset_closure hw))))
        (g.continuous.comp OnePoint.continuous_coe).continuousAt).continuousWithinAt
    have h1 := P30.holomorphic_of_distortion_one U (S16.planarVersion g) hc hW (by
      filter_upwards [hae, ae_restrict_of_ae hq, ae_restrict_mem U.isOpen.measurableSet]
        with w hw hqw hwU
      refine ⟨hw.1, hw.2, distortion_one hw.2 (R := S16.rectangleProfile f w) ?_ hqw⟩
      rw [← hprof w]
      exact P30.tensor_recovery.2.1 _ g hg w (hball (hcl (subset_closure hwU))) hw.1 hw.2.ne')
    exact h1.differentiableAt (U.isOpen.mem_nhds (Metric.mem_ball_self (by linarith)))
  · have t1 := hg.tendsto_comp (g.continuous.continuousAt (x := b i))
      ((hab i).comp hφ.tendsto_atTop)
    have t2 : Tendsto (fun _ : ℕ => ST2.standardMarks i) atTop (𝓝 (g (b i))) :=
      t1.congr fun n => hm _ i
    exact tendsto_nhds_unique t2 tendsto_const_nhds

/-- **The deterministic core of Proposition 8.5.** -/
theorem coordinates_converge (hd : S16.DensityBudgets f) (ho : ∀ n, S16.PositiveOrientation (f n))
    (hb : Function.Injective b) (hab : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (htest : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (testFamily (f n) q k)) atTop (𝓝 c))
    (hq : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile f z) i =
      S16.directionalReader (S16.rectangleProfile f z) (S16.quarterAxis i)) :
    TendstoUniformly (fun n => f n) (S16.prescribedNormalization b) atTop := by
  have hcomp := (P350.U8_5a_of f a b hd hb hab hm).2.1
  have key : Tendsto (fun n => (⟨f n, (f n).continuous⟩ : C(ST2.Sphere, ST2.Sphere))) atTop
      (𝓝 ⟨S16.prescribedNormalization b, (S16.prescribedNormalization b).continuous⟩) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨c, hc, hnc⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨s, hs, g, hg⟩ := hcomp _ hnc
    have e := limit_eq hd ho hb hab hm htest hq (hnc.comp hs) hg
    subst e
    exact ⟨c ∘ s, ContinuousMap.tendsto_iff_tendstoUniformly.2 hg⟩
  exact ContinuousMap.tendsto_iff_tendstoUniformly.1 key

/-- Uniform convergence of homeomorphisms of a compact space passes to the inverses. -/
theorem inverses_converge {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (h : TendstoUniformly (fun n => f n) g atTop) :
    TendstoUniformly (fun n => (f n).symm) g.symm atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.symm.continuous) ε hε
  filter_upwards [h δ hδ] with n hn y
  have h1 := hu (hn ((f n).symm y))
  rw [g.symm_apply_apply, (f n).apply_symm_apply, dist_comm] at h1
  exact h1

end CriticalFK.P703

#print axioms CriticalFK.P703.coordinates_converge
