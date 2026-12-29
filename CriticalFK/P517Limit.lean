import CriticalFK.P517Germ

/-! P517: `S16.U8_5d` (pp. 149-150). Every subsequential limit of the coordinates is holomorphic, since the convergent
rectangle readings give its distortion tensor and the germ makes this tensor symmetric under a quarter turn; so the
limit is the prescribed Möbius map, and the whole sequence converges, with the inverses. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P517

variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere}

/-- Every subsequential limit is the prescribed Möbius map. -/
theorem limit_eq (hd : S16.DensityBudgets f) (ho : ∀ n, S16.PositiveOrientation (f n))
    (hb : Function.Injective b) (hab : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (hr : ∀ᵐ x ∂(volume : Measure ℂ), ∀ (k N : ℕ) (i : Fin 4), Tendsto (fun n => S16.imageEL (f n)
      (S16.rectangleFamily x (1 / ((k : ℝ) + 1)) ((N : ℝ) + 1) (S16.axis i))) atTop
        (𝓝 (S16.rectangleProfile f x k N i)))
    (hq : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, S16.directionalReader (S16.rectangleProfile f z) i =
      S16.directionalReader (S16.rectangleProfile f z) (S16.quarterAxis i))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {g : ST2.Sphere ≃ₜ ST2.Sphere}
    (hg : TendstoUniformly (fun n => f (φ n)) g atTop) : g = S16.prescribedNormalization b := by
  have hd' : S16.DensityBudgets (fun n => f (φ n)) := P703.budgets_subseq hd hφ
  have hprof : ∀ᵐ z ∂(volume : Measure ℂ), S16.rectangleProfile (fun n => f (φ n)) z = S16.rectangleProfile f z := by
    filter_upwards [hr] with z hz
    funext k N i
    exact ((hz k N i).comp hφ.tendsto_atTop).limsup_eq
  refine P703.eq_prescribed g b (fun z hz => ?_) hb fun i => ?_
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
      filter_upwards [hae, ae_restrict_of_ae hq, ae_restrict_of_ae hprof, ae_restrict_mem U.isOpen.measurableSet]
        with w hw hqw hpw hwU
      refine ⟨hw.1, hw.2, P703.distortion_one hw.2 (R := S16.rectangleProfile f w) ?_ hqw⟩
      rw [← hpw]
      exact P30.tensor_recovery.2.1 _ g hg w (hball (hcl (subset_closure hwU))) hw.1 hw.2.ne')
    exact h1.differentiableAt (U.isOpen.mem_nhds (Metric.mem_ball_self (by linarith)))
  · have t1 := hg.tendsto_comp (g.continuous.continuousAt (x := b i)) ((hab i).comp hφ.tendsto_atTop)
    have t2 : Tendsto (fun _ : ℕ => ST2.standardMarks i) atTop (𝓝 (g (b i))) := t1.congr fun n => hm _ i
    exact tendsto_nhds_unique t2 tendsto_const_nhds

theorem S16_U8_5d_of : CriticalFK.S16.U8_5d := by
  refine ⟨quarterTurn_rigidity, ?_⟩
  intro Ω _ P _ f a b h
  filter_upwards [h.2.1, readings_symmetric h.1 h.2.2.1, h.2.2.2] with ω h1 hq hr
  obtain ⟨hd, hb, hab, hom⟩ := h1
  have ho := fun n => (hom n).1
  have hm := fun n => (hom n).2
  have hcomp := (P350.U8_5a_of (f ω) (a ω) (b ω) hd hb hab hm).2.1
  have key : Tendsto (fun n => (⟨f ω n, (f ω n).continuous⟩ : C(ST2.Sphere, ST2.Sphere))) atTop
      (𝓝 ⟨S16.prescribedNormalization (b ω), (S16.prescribedNormalization (b ω)).continuous⟩) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨c, hc, hnc⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨s, hs, g, hg⟩ := hcomp _ hnc
    have e := limit_eq hd ho hb hab hm hr hq (hnc.comp hs) hg
    subst e
    exact ⟨c ∘ s, ContinuousMap.tendsto_iff_tendstoUniformly.2 hg⟩
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.1 key
  exact ⟨hu, P703.inverses_converge hu⟩

end CriticalFK.P517

#print axioms CriticalFK.P517.S16_U8_5d_of
