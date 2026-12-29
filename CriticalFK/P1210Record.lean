import CriticalFK.P1210Fibre
import CriticalFK.P1210Green
import CriticalFK.P801Defs

/-! The full Gaussian characters of a whole-plane field, given a record which
contains the conditioning record, pass to almost every fibre. The window is
random, may be an exterior domain, and all tests of the plane are allowed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1210
open S10 P801 IGBlueprint.Lib.N22_1Fin

/-- The character of the field on the success event. -/
def fch {Ω : Type} (G : Set Ω) (h : Ω → PlaneField) (φ : PlaneTest) : Ω → ℂ :=
  G.indicator fun y => cis (h y φ)

/-- The Gaussian character on the success event. -/
def gch {Ω : Type} (G : Set Ω) (g : Ω → PlaneField) (O : Ω → Window) (φ : PlaneTest) : Ω → ℂ :=
  G.indicator fun y => charGaussian (g y φ) (greenCov (points (O y)) φ φ)

theorem norm_fch {Ω : Type} (G : Set Ω) (h : Ω → PlaneField) (φ : PlaneTest) (y : Ω) :
    ‖fch G h φ y‖ ≤ 1 := by
  by_cases hy : y ∈ G
  · rw [fch, indicator_of_mem hy]; exact (Lib.N27_1Fin.norm_cis_one _).le
  · rw [fch, indicator_of_notMem hy, norm_zero]; exact zero_le_one

theorem norm_gch {Ω : Type} {G : Set Ω} (g : Ω → PlaneField) {O : Ω → Window} (φ : PlaneTest) {y : Ω}
    (hy : y ∈ G → Anch (O y)) : ‖gch G g O φ y‖ ≤ 1 := by
  by_cases h : y ∈ G
  · rw [gch, indicator_of_mem h]
    exact P202.norm_charGaussian_le _ (green_nonneg (hy h) φ)
  · rw [gch, indicator_of_notMem h, norm_zero]; exact zero_le_one

theorem measurable_fch {Ω : Type} [mΩ : MeasurableSpace Ω]
    {G : Set Ω} (hG : MeasurableSet G) {h : Ω → PlaneField}
    (hh : Measurable h) (φ : PlaneTest) : Measurable (fch G h φ) :=
  (Lib.N27_1Fin.cis_cont.measurable.comp
    ((LQGMetric.measurable_distOn_apply φ).comp hh)).indicator hG

theorem measurable_gch {Ω : Type} [mΩ : MeasurableSpace Ω]
    {G : Set Ω} (hG : MeasurableSet G) {g : Ω → PlaneField}
    (hg : Measurable g) {O : Ω → Window} (hO : Measurable O) (φ : PlaneTest) :
    Measurable (gch G g O φ) :=
  (P1152.continuous_charGaussian.measurable.comp
    (((LQGMetric.measurable_distOn_apply φ).comp hg).prodMk
      ((measurable_green φ φ).comp hO))).indicator hG

/-- Integrals of uniformly bounded functions along a convergent sequence. -/
theorem tendsto_bdd {Ω : Type} [mΩ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {u : ℕ → Ω → ℂ} {v : Ω → ℂ}
    (hu : ∀ i, Measurable (u i)) (hb : ∀ᵐ y ∂Q, ∀ i, ‖u i y‖ ≤ 1)
    (hl : ∀ᵐ y ∂Q, Tendsto (fun i => u i y) atTop (𝓝 (v y))) :
    Tendsto (fun i => ∫ y, u i y ∂Q) atTop (𝓝 (∫ y, v y ∂Q)) :=
  tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun i => (hu i).aestronglyMeasurable) (integrable_const _)
    (fun i => hb.mono fun _ h => h i) hl

/-- **The full record on the fibres.** -/
theorem record_fibre {Ω : Type} (m ℛ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Ω → Measure Ω} (hκ : Fibres m P κ) (hm : m ≤ ℛ)
    (hc : @MeasurableSpace.CountablyGenerated Ω ℛ) {G : Set Ω} {h g : Ω → PlaneField}
    {O : Ω → Window} (H : FullRecordOn ℛ P ⊤ G h g O)
    (hA : ∀ᵐ y ∂P, y ∈ G → Anch (O y)) :
    ∀ᵐ x ∂P, FullRecordOn ℛ (κ x) ⊤ G h g O := by
  have hG : MeasurableSet G := H.le _ H.success
  have hg : Measurable g := H.gm.mono H.le le_rfl
  have hO : Measurable O := H.om.mono H.le le_rfl
  have m1 := fun φ => measurable_fch hG H.hm φ
  have m2 := fun φ => measurable_gch hG hg hO φ
  have i1 : ∀ Q : Measure Ω, IsProbabilityMeasure Q → ∀ φ, Integrable (fch G h φ) Q :=
    fun Q _ φ => Integrable.of_bound (m1 φ).aestronglyMeasurable 1 (ae_of_all _ (norm_fch G h φ))
  have i2 : ∀ Q : Measure Ω, IsProbabilityMeasure Q → (∀ᵐ y ∂Q, y ∈ G → Anch (O y)) →
      ∀ φ, Integrable (gch G g O φ) Q := fun Q _ hQ φ =>
    Integrable.of_bound (m2 φ).aestronglyMeasurable 1 (hQ.mono fun y hy => norm_gch g φ hy)
  have e1 : ∀ (Q : Measure Ω) (A : Set Ω), MeasurableSet[ℛ] A → A ⊆ G → ∀ φ : PlaneTest,
      ∫ y in A, fch G h φ y ∂Q = ∫ y in A, cis (h y φ) ∂Q := fun Q A hA hAG φ =>
    setIntegral_congr_fun (H.le _ hA) fun y hy => indicator_of_mem (hAG hy) _
  have e2 : ∀ (Q : Measure Ω) (A : Set Ω), MeasurableSet[ℛ] A → A ⊆ G → ∀ φ : PlaneTest,
      ∫ y in A, gch G g O φ y ∂Q =
        ∫ y in A, charGaussian (g y φ) (greenCov (points (O y)) φ φ) ∂Q := fun Q A hA hAG φ =>
    setIntegral_congr_fun (H.le _ hA) fun y hy => indicator_of_mem (hAG hy) _
  have h1 := hκ.integral ℛ hm H.le hc (ℕ × ℕ) G H.success
    (fun j y => fch G h (gen j) y - gch G g O (gen j) y)
    (fun j => (i1 P inferInstance _).sub (i2 P inferInstance hA _))
    (by
      filter_upwards [hκ.ae _ hA] with x hx j
      exact (i1 _ (hκ.prob x) _).sub (i2 _ (hκ.prob x) hx _))
    (by
      intro j A hAm hAG
      rw [integral_sub (i1 P inferInstance _).integrableOn (i2 P inferInstance hA _).integrableOn,
        e1 P A hAm hAG, e2 P A hAm hAG, H.cond A hAm hAG, sub_self])
  filter_upwards [h1, hκ.ae _ hA] with x hx hAx
  have := hκ.prob x
  refine ⟨H.le, H.hm, H.gm, H.om, H.success, ae_of_all _ fun _ _ => le_top, ?_⟩
  intro A hAm hAG φ
  obtain ⟨j, hj, hjA⟩ := exists_gen φ
  have hcc := P1152.continuous_charGaussian
  have t1 : Tendsto (fun i => ∫ y in A, fch G h (gen (j i)) y ∂κ x) atTop
      (𝓝 (∫ y in A, fch G h φ y ∂κ x)) := by
    refine tendsto_bdd (fun i => m1 _) (ae_of_all _ fun y i => norm_fch G h _ y)
      (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ G
    · simp only [fch, indicator_of_mem hy]
      exact (Lib.N27_1Fin.cis_cont.tendsto _).comp (hj (h y))
    · simp only [fch, indicator_of_notMem hy]
      exact tendsto_const_nhds
  have t2 : Tendsto (fun i => ∫ y in A, gch G g O (gen (j i)) y ∂κ x) atTop
      (𝓝 (∫ y in A, gch G g O φ y ∂κ x)) := by
    refine tendsto_bdd (fun i => m2 _)
      (ae_restrict_of_ae (hAx.mono fun y hy i => norm_gch g _ hy))
      (ae_restrict_of_ae (hAx.mono fun y hA' => ?_))
    by_cases hy : y ∈ G
    · simp only [gch, indicator_of_mem hy]
      exact (hcc.tendsto _).comp ((hj (g y)).prodMk_nhds (hjA _ (hA' hy)))
    · simp only [gch, indicator_of_notMem hy]
      exact tendsto_const_nhds
  rw [← e1 _ A hAm hAG, ← e2 _ A hAm hAG]
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  have h3 := hx A hAm hAG (j i)
  rw [integral_sub (i1 _ (hκ.prob x) _).integrableOn (i2 _ (hκ.prob x) hAx _).integrableOn,
    sub_eq_zero] at h3
  exact h3.symm

theorem fullRecordOn_univ {Ω : Type} (ℛ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {V : Window}
    {h g : Ω → Fld V} {O : Ω → Window} :
    FullRecord ℛ P V h g O ↔ FullRecordOn ℛ P V univ h g O :=
  ⟨fun H => ⟨H.le, H.hm, H.gm, H.om, @MeasurableSet.univ _ ℛ, H.sub.mono fun _ h _ => h,
      fun E hE _ => H.cond E hE⟩,
    fun H => ⟨H.le, H.hm, H.gm, H.om, H.sub.mono fun _ h => h trivial,
      fun E hE => H.cond E hE (subset_univ _)⟩⟩

/-- The same without a success event. -/
theorem full_fibre {Ω : Type} (m ℛ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : Ω → Measure Ω} (hκ : Fibres m P κ) (hm : m ≤ ℛ)
    (hc : @MeasurableSpace.CountablyGenerated Ω ℛ) {h g : Ω → PlaneField}
    {O : Ω → Window} (H : FullRecord ℛ P ⊤ h g O) (hA : ∀ᵐ y ∂P, Anch (O y)) :
    ∀ᵐ x ∂P, FullRecord ℛ (κ x) ⊤ h g O := by
  filter_upwards [record_fibre m ℛ hκ hm hc ((fullRecordOn_univ ℛ).1 H)
    (hA.mono fun _ h _ => h)] with x hx
  exact (fullRecordOn_univ ℛ).2 hx

end CriticalFK.P1210
