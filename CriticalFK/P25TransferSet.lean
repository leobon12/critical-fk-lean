import CriticalFK.P25Transfer

/-! P25: a two-valued coupling is a local set in the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal
namespace CriticalFK.P25
open S10

variable {φ : ℂ → ℂ} {U : Window}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fld U} {L : Ω → Layer} {c a b m : ℝ}

/-- Facts which hold almost surely for the layer. -/
theorem ae_layer (hX : Measurable X) (hL : Measurable L)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω))) :
    ∀ᵐ ω ∂P, ValidLayer U (L ω) ∧ volume ((L ω).trace ∩ points U) = 0 ∧
      IsConnected ((L ω).trace ∪ (points U)ᶜ) ∧
      ∀ n, CellIndex U (L ω) n → (L ω).label n = c - a ∨ (L ω).label n = c + b :=
  ae_of_ae_map (hX.prodMk hL).aemeasurable hP.2.2.1

theorem lm_val (ha : |a| ≤ m) (hb : |b| ≤ m) {A : Layer}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) {z : ℂ}
    (hz : z ∈ points U \ A.trace) : lm U m c A z = layerMean U A z - c :=
  lm_eq (P202.abs_layerMean_sub_le ha hb hl hz)

variable (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

theorem greenH_eq (A : Layer) (ψ : HTest) :
    greenCov (points U \ A.trace) (confPushTest hφ ψ) (confPushTest hφ ψ) =
      greenCov (H \ setH φ A.trace) ψ ψ :=
  Lib.N4_1.greenCov_subdomain_transport hφ sdiff_subset (setH_open hφ A.closed.isClosed).2
    (U.isOpen.sdiff A.closed.isClosed) (setH_image hφ _) ψ ψ

theorem measurable_greenH (ψ : HTest) :
    Measurable fun A : Layer => greenCov (H \ setH φ A.trace) ψ ψ :=
  InteractingSLE.LocalExt.measurable_zeroGFFTestCov_compl_random (measurable_setH hφ)
    (fun A => setH_open hφ A.closed.isClosed) (fun _ => measurable_const) fun _ => measurable_const

theorem greenH_nonneg (A : Layer) (ψ : HTest) : 0 ≤ greenCov (H \ setH φ A.trace) ψ ψ :=
  InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (setH_open hφ A.closed.isClosed).2
    sdiff_subset ψ

theorem condLaw (hX : Measurable X) (hL : Measurable L) (hm : 0 ≤ m) (ha : |a| ≤ m) (hb : |b| ≤ m)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω))) :
    InteractingSLE.IsCondZeroBoundaryGFF P (MeasurableSpace.comap L inferInstance)
      (fun ω => H \ setH φ (L ω).trace)
      fun ω => fieldH hφ c (X ω) - meanH hφ m c (L ω) := by
  intro ψ
  set θ := confPushTest hφ ψ with hθ
  have h1 := condChar hL hX hP θ (by simp only [hθ, greenH_eq hφ]; exact measurable_greenH hφ ψ)
    (fun A => by rw [hθ, greenH_eq hφ]; exact greenH_nonneg hφ A ψ)
  have hle : MeasurableSpace.comap L inferInstance ≤ mΩ := hL.comap_le
  set W : Ω → ℂ := fun ω => cis (-((∫ z, c * θ z) + meanH hφ m c (L ω) ψ)) with hW
  have hWm : Measurable[MeasurableSpace.comap L inferInstance] W :=
    (Lib.N27_1Fin.cis_cont.measurable.comp (((measurable_distOn_apply ψ).comp
      (measurable_meanH hφ hm)).const_add _).neg).comp (comap_measurable L)
  have hcm : Measurable fun T : Fld U => cis (T θ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply θ)
  have hcis : ∀ u : ℝ, ‖cis u‖ ≤ 1 := fun u => (Complex.norm_exp_ofReal_mul_I u).le
  have hi : Integrable (fun ω => cis (X ω θ)) P :=
    (integrable_const (1 : ℝ)).mono' (hcm.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => hcis _)
  have h2 := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hle
    hWm.stronglyMeasurable hi 1 (ae_of_all P fun ω => hcis _)
  have e : (fun ω => Complex.exp (Complex.I *
      (((fieldH hφ c (X ω) - meanH hφ m c (L ω)) ψ : ℝ) : ℂ))) = fun ω => W ω * cis (X ω θ) := by
    funext ω
    rw [show (fieldH hφ c (X ω) - meanH hφ m c (L ω)) ψ =
      fieldH hφ c (X ω) ψ - meanH hφ m c (L ω) ψ from rfl, fieldH_apply]
    simp only [hW, cis]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e]
  refine h2.trans ?_
  filter_upwards [h1, ae_layer hX hL hP] with ω h3 h4
  rw [h3]
  have h5 : ∫ z, layerMean U (L ω) z * θ z = (∫ z, c * θ z) + meanH hφ m c (L ω) ψ := by
    have i1 : Integrable fun z => c * θ z :=
      (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).const_mul c
    have i2 : Integrable fun z => lm U m c (L ω) z * θ z := by
      refine (θ.continuous.integrable_of_hasCompactSupport θ.hasCompactSupport).bdd_mul (c := m)
        ((measurable_lm U m c).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]; exact abs_lm hm _ z
    rw [meanH_eq hφ hm, ← integral_add i1 i2]
    refine integral_congr_ae ?_
    have h6 : ∀ᵐ z : ℂ, z ∉ (L ω).trace ∩ points U := measure_eq_zero_iff_ae_notMem.1 h4.2.1
    filter_upwards [h6] with z hz
    by_cases hzU : z ∈ points U
    · rw [lm_val ha hb h4.2.2.2 ⟨hzU, fun h => hz ⟨h, hzU⟩⟩]; ring
    · have : θ z = 0 := θ.zero_on_compl hzU
      simp [this]
  show W ω * charGaussian _ _ = _
  rw [h5, greenH_eq hφ, hW]
  simp only [cis, charGaussian]
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem harm_val (ha : |a| ≤ m) (hb : |b| ≤ m) {A : Layer}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) :
    InnerProductSpace.HarmonicOnNhd (valH φ U m c A) (H \ setH φ A.trace) := by
  intro y hy
  have hy' : y ∈ H ∩ φ ⁻¹' (points U \ A.trace) := setH_compl hφ A.trace ▸ hy
  obtain ⟨n, hn⟩ := P202.exists_cell hy'.2
  have hopen : IsOpen (H ∩ φ ⁻¹' points (cell U A n)) :=
    hφ.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H (cell U A n).isOpen
  have hev : valH φ U m c A =ᶠ[𝓝 y] fun _ => A.label n - c := by
    filter_upwards [hopen.mem_nhds ⟨hy'.1, hn⟩] with w hw
    have hw2 : φ w ∈ points (cell U A n) := hw.2
    have : φ w ∈ points U \ A.trace := by
      rw [← P202.points_offL]; exact P202.cell_le U A n hw2
    rw [valH, lm_val ha hb hl this, P202.layerMean_of_mem hw2]
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).2 (InnerProductSpace.harmonicAt_const _)

/-- **The local set in the half-plane.** -/
theorem lset (hbd : Bornology.IsBounded (points U)) (hX : Measurable X) (hL : Measurable L)
    (hm : 0 ≤ m) (ha : |a| ≤ m) (hb : |b| ≤ m)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω))) :
    LSet (MeasurableSpace.comap L inferInstance) P (fun ω => fieldH hφ c (X ω))
      (fun ω => setH φ (L ω).trace) (fun ω => meanH hφ m c (L ω)) fun ω => valH φ U m c (L ω) where
  le := hL.comap_le
  meas := (measurable_setH hφ).comp (comap_measurable L)
  rel ω := setH_open hφ (L ω).closed.isClosed
  gm := (measurable_meanH hφ hm).comp (comap_measurable L)
  cond := condLaw hφ hX hL hm ha hb hP
  harm := (ae_layer hX hL hP).mono fun ω h => harm_val hφ ha hb h.2.2.2
  eq := ae_of_all _ fun ω ψ _ => meanH_apply hφ hm _ ψ
  cells := (ae_layer hX hL hP).mono fun ω h => setH_cells hφ hbd (L ω).closed.isClosed h.2.2.1

theorem val_two (ha : |a| ≤ m) (hb : |b| ≤ m) {A : Layer}
    (hl : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) :
    ∀ y ∈ H \ setH φ A.trace, valH φ U m c A y = -a ∨ valH φ U m c A y = b := by
  intro y hy
  have hy' : y ∈ H ∩ φ ⁻¹' (points U \ A.trace) := setH_compl hφ A.trace ▸ hy
  obtain ⟨n, hn⟩ := P202.exists_cell hy'.2
  rw [valH, lm_val ha hb hl hy'.2, P202.layerMean_of_mem hn]
  rcases hl n (P202.index_of_mem hn) with h | h <;> rw [h]
  · left; ring
  · right; ring

theorem pt_bound (hm : 0 ≤ m) (A : Layer) (δ : ℝ) (hδ : 0 < δ) (z : ℂ) :
    |pt δ hδ (meanH hφ m c A) z| ≤ m := by
  have hM : 0 < δ ^ 2 * InteractingSLE.GFF.bumpMass := by
    have := InteractingSLE.GFF.bumpMass_pos; positivity
  rw [pt, meanH_apply hφ hm, abs_div, abs_of_pos hM, div_le_iff₀ hM]
  have h1 : ∀ w, ‖valH φ U m c A w * InteractingSLE.LocalSets.bumpTestH δ hδ z w‖ ≤
      m * InteractingSLE.GFF.bumpFun z δ w := fun w => by
    rw [bumpTestH_apply, norm_mul]
    refine mul_le_mul (abs_lm hm _ _) ?_ (norm_nonneg _) hm
    split_ifs
    · rw [Real.norm_of_nonneg (InteractingSLE.GFF.bumpFun_nonneg _ _ _)]
    · rw [norm_zero]; exact InteractingSLE.GFF.bumpFun_nonneg _ _ _
  have hi : Integrable fun w => m * InteractingSLE.GFF.bumpFun z δ w :=
    ((InteractingSLE.GFF.contDiff_bumpFun z δ).continuous.integrable_of_hasCompactSupport
      (InteractingSLE.GFF.hasCompactSupport_bumpFun hδ)).const_mul m
  have h2 := norm_integral_le_of_norm_le hi (ae_of_all _ h1)
  rwa [integral_const_mul, InteractingSLE.GFF.integral_bumpFun hδ] at h2

end CriticalFK.P25
