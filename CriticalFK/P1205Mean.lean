import CriticalFK.P1072Mean

/-! P1205: conditional Gaussian characters on a sigma-finite sample space give one measurable
distributional mean. The conditioning record need not be countably generated. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 IGBlueprint.Lib.N21_2

theorem measurable_gv {Y : Type} [MeasurableSpace Y] {O : Y → Window} (hO : Measurable O)
    (φ : ℂ → ℝ) : Measurable fun y => greenCov (points (O y)) φ φ :=
  Lib.N21_2Fin.measurable_greenCov_open (fun y => (O y).isOpen)
    (fun _ hK => hO (MoT.S05M2.meas_sub hK)) φ φ

theorem gv_nonneg_plane {O : Window} (hO : Bornology.IsBounded (points O)) (φ : PlaneTest) :
    0 ≤ greenCov (points O) φ φ := by
  obtain ⟨r, hr, hs⟩ := (hO.union φ.hasCompactSupport.isBounded).subset_ball_lt 0 (0 : ℂ)
  let V : Window := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have h1 : tsupport φ ⊆ points V := subset_union_right.trans hs
  have h2 : O ≤ V := fun z hz => hs (Or.inl hz)
  have h3 := P201.gv_nonneg (U := V) Metric.isBounded_ball h2 (asTest V φ)
  change 0 ≤ greenCov (points O) (asTest V φ) (asTest V φ) at h3
  rwa [Lib.N2_3.coe_asTest φ h1] at h3

section Kernel
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : Ω → PlaneField} {r : Ω → Y} {O : Y → Window} {m : PlaneTest → Y → ℝ}

theorem kernel_mean (hL : Measurable L) (hr : Measurable r) (hO : Measurable O)
    (hb : ∀ᵐ ω ∂μ, Bornology.IsBounded (points (O (r ω)))) (hm : ∀ φ, Measurable (m φ))
    (hs : ∀ (a : ℝ) φ, ∀ᵐ ω ∂μ, m (a • φ) (r ω) = a * m φ (r ω))
    (hc : ∀ E : Set Y, MeasurableSet E → ∀ φ : PlaneTest,
      (∫ ω in r ⁻¹' E, cis (L ω φ) ∂μ) =
        ∫ ω in r ⁻¹' E, charGaussian (m φ (r ω)) (greenCov (points (O (r ω))) φ φ) ∂μ) :
    ∃ g : Y → PlaneField, Measurable g ∧ ∀ φ, ∀ᵐ ω ∂μ, g (r ω) φ = m φ (r ω) := by
  let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  let : Nonempty PlaneField := ⟨0⟩
  have hle : MeasurableSpace.comap r inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hr.comap_le
  have hF (φ : PlaneTest) : Measurable fun y =>
      charGaussian (m φ y) (greenCov (points (O y)) φ φ) :=
    P201.charG_cont.measurable.comp ((hm φ).prodMk (measurable_gv hO φ))
  have h1 (φ : PlaneTest) : ∀ᵐ ω ∂μ, (∫ f, cis (f φ) ∂condDistrib L r μ (r ω)) =
      charGaussian (m φ (r ω)) (greenCov (points (O (r ω))) φ φ) := by
    have hf : Measurable fun f : PlaneField => cis (f φ) :=
      Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply φ)
    have hi : Integrable (fun ω => cis (L ω φ)) μ :=
      Integrable.of_bound (hf.comp hL).aestronglyMeasurable 1
        (ae_of_all _ fun ω => (Lib.N27_1Fin.norm_cis_one _).le)
    have h2 := condExp_ae_eq_integral_condDistrib hr hL.aemeasurable hf.stronglyMeasurable hi
    have hg : Integrable (fun ω => charGaussian (m φ (r ω))
        (greenCov (points (O (r ω))) φ φ)) μ := by
      refine Integrable.of_bound ((hF φ).comp hr).aestronglyMeasurable 1 ?_
      filter_upwards [hb] with ω h
      exact P201.norm_charG (gv_nonneg_plane h φ)
    have h3 := ae_eq_condExp_of_forall_setIntegral_eq hle hi (fun _ _ _ => hg.integrableOn)
      (fun s hs _ => by
        obtain ⟨E, hE, rfl⟩ := hs
        exact (hc E hE φ).symm)
      (((hF φ).comp (comap_measurable r)).stronglyMeasurable.aestronglyMeasurable)
    filter_upwards [h2, h3] with ω h4 h5
    exact h4.symm.trans h5.symm
  have h2 (φ : PlaneTest) : ∀ᵐ ω ∂μ, (condDistrib L r μ (r ω)).map (fun f => f φ) =
      gaussianReal (m φ (r ω)) (greenCov (points (O (r ω))) φ φ).toNNReal := by
    filter_upwards [ae_all_iff.2 fun q : ℚ => h1 ((q : ℝ) • φ),
      ae_all_iff.2 fun q : ℚ => hs (q : ℝ) φ, hb] with ω h3 h4 h5
    refine gaussian_of_rational_chars (LQGMetric.measurable_distOn_apply φ) _ _
      (gv_nonneg_plane h5 φ) fun q => ?_
    have h6 := h3 q
    rw [h4 q] at h6
    have hv : greenCov (points (O (r ω))) (((q : ℝ) • φ : PlaneTest)) (((q : ℝ) • φ : PlaneTest)) =
        (q : ℝ) ^ 2 * greenCov (points (O (r ω))) φ φ := P201.gv_smul (points (O (r ω))) φ q
    rw [hv] at h6
    rw [← h6]
    exact integral_congr_ae (ae_of_all _ fun g => by simp only [map_smul, smul_eq_mul])
  refine ⟨kernelMean ⊤ (condDistrib L r μ), measurable_kernelMean ⊤ _, fun φ => ?_⟩
  obtain ⟨c, hc'⟩ := exists_comb_tendsto_all φ
  filter_upwards [ae_all_iff.2 fun j : LQGMetric.CoordJ => h2 (LQGMetric.comb ⊤ j),
    ae_all_iff.2 fun n : ℕ => h2 (LQGMetric.comb ⊤ (c n) - φ), h2 φ] with ω hC hD hφ
  exact kernelMean_test (fun j => ⟨_, _, hC j⟩) φ hφ c hc' (fun n => ⟨_, _, hD n⟩)

end Kernel

/-- One distributional mean on a sigma-finite sample space. -/
theorem exists_mean {X : Type} {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] {M : Measure X}
    (hℰ : ℰ ≤ mX) {L : X → PlaneField} (hL : Measurable L)
    {O : X → Window} (hO : Measurable[ℰ] O) (hb : ∀ᵐ x ∂M, Bornology.IsBounded (points (O x)))
    {m : PlaneTest → X → ℝ} (hm : ∀ φ, Measurable[ℰ] (m φ))
    (hs : ∀ (a : ℝ) φ, ∀ᵐ x ∂M, m (a • φ) x = a * m φ x)
    {T : ℕ → Set X} (hT : ∀ n, MeasurableSet[ℰ] (T n) ∧ M (T n) < ∞)
    (hcov : ∀ᵐ x ∂M, ∃ n, x ∈ T n)
    (hc : ∀ E : Set X, MeasurableSet[ℰ] E → M E < ∞ → ∀ φ : PlaneTest,
      (∫ x in E, cis (L x φ) ∂M) =
        ∫ x in E, charGaussian (m φ x) (greenCov (points (O x)) φ φ) ∂M) :
    ∃ g : X → PlaneField, Measurable[ℰ] g ∧ ∀ φ, ∀ᵐ x ∂M, g x φ = m φ x := by
  have key (n : ℕ) : ∃ g : X → PlaneField, Measurable[ℰ] g ∧
      ∀ φ, ∀ᵐ x ∂M.restrict (T n), g x φ = m φ x := by
    have : IsFiniteMeasure (M.restrict (T n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hT n).2⟩
    have hr : @Measurable X X mX ℰ id := hℰ
    refine @kernel_mean X X mX ℰ (M.restrict (T n)) _ L id O m hL hr hO
      (ae_restrict_of_ae hb) hm (fun a φ => ae_restrict_of_ae (hs a φ)) fun E hE φ => ?_
    simp only [preimage_id, id]
    rw [Measure.restrict_restrict (hℰ _ hE)]
    exact hc _ (hE.inter (hT n).1) ((measure_mono inter_subset_right).trans_lt (hT n).2) φ
  choose g hg hgm using key
  have hp : ∀ x, ∃ n, x ∈ T n ∨ ∀ k, x ∉ T k := fun x => by
    by_cases h : ∃ n, x ∈ T n
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  refine ⟨fun x => g (Nat.find (hp x)) x, ?_, fun φ => ?_⟩
  · refine @Measurable.find X PlaneField _ ℰ g (fun n x => x ∈ T n ∨ ∀ k, x ∉ T k) _ hg
      (fun n => ?_) hp
    have h : MeasurableSet[ℰ] (⋂ k, (T k)ᶜ) :=
      @MeasurableSet.iInter X ℕ ℰ _ _ fun k => (hT k).1.compl
    convert (hT n).1.union h using 1
    ext x
    simp
  · filter_upwards [hcov, ae_all_iff.2 fun n =>
      (ae_restrict_iff' (hℰ _ (hT n).1)).1 (hgm n φ)] with x h1 h2
    have h3 := (Nat.find_spec (hp x)).resolve_right fun h => h1.elim fun n hn => h n hn
    exact h2 _ h3

end CriticalFK.P1205
