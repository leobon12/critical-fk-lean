import CriticalFK.P1073Kernels
import CriticalFK.P38BoundaryAlignment

/-! The residual of a full record has zero boundary height in the observed
domain. The random domain is treated by disintegration, never by direct
substitution of a random test into the fixed-test identities. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1130
open P801 P38 LQGMetric IGBlueprint.Lib

theorem restrict_sub {U W : Window} (hW : W ≤ U) (S T : Fld U) :
    restrictField W (S - T) = restrictField W S - restrictField W T := by
  apply N25_2.fld_ext
  intro φ
  change _ = restrictField W S φ - restrictField W T φ
  rw [N2_3R.restrictField_apply hW, N2_3R.restrictField_apply hW, N2_3R.restrictField_apply hW]
  rfl

/-- Boundary heights subtract, in one fixed window. -/
theorem boundaryHeight_sub {U : Window} {a b : ℝ} {S T : Fld U}
    (hS : BoundaryHeight U a S) (hT : BoundaryHeight U b T) :
    BoundaryHeight U (a - b) (S - T) := by
  intro n hn
  have hf := boundaryChart_conformal hn
  obtain ⟨Q, _, hQ, _, _⟩ := N4_6FieldCompose.pullAdd_rule (U := U) hf.1 hf.2.injOn
    (fun z hz => MoT.S05M2.cpt_sub _ _ (hf.2.mapsTo hz)) (b := fun _ => (0 : ℝ)) continuousOn_const
  have h1 : Tendsto _ atTop (𝓝 a) := hS n hn
  have h2 : Tendsto _ atTop (𝓝 b) := hT n hn
  change Tendsto _ atTop (𝓝 (a - b))
  refine (h1.sub h2).congr fun i => ?_
  rw [hQ, hQ, hQ]
  simp only [zero_mul, integral_zero, add_zero]
  rfl

/-- Centring a Gaussian character law and restricting it to its own domain
gives the zero-boundary field there. -/
theorem residual_law {U W : Window} (hU : ZBAdmissible U) (hW : W ≤ U)
    {Q : Measure (Fld U)} [IsProbabilityMeasure Q] {g : Fld U}
    (hc : N37_4Fin.Gau W Q id g) :
    Q.map (fun T => restrictField W (T - g)) = gffLaw W (fun _ => 0) := by
  have hWa := InteractingSLE.GFF.zbAdmissible_mono hW hU
  refine N27_1Fin.map_eq_gff hWa (P202.locInt_const _ _)
    (N26_1Fin.gff_of_char hWa (P202.locInt_const _ _)
      ((N2_3R.measurable_restrictField hW).comp (N25_2.measurable_sub_fld g)) fun φ => ?_)
  have e : (asTest U φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans hW)
  have h1 := hc (asTest U φ)
  rw [e] at h1
  have h2 (T : Fld U) : cis (restrictField W (T - g) φ) =
      cis (-(g (asTest U φ))) * cis (T (asTest U φ)) := by
    rw [N2_3R.restrictField_apply hW]
    change cis (T _ - g _) = _
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h2, integral_const_mul]
  simp only [id] at h1
  rw [h1]
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  simp only [zero_mul]
  push_cast
  ring

/-- Boundary averages of the conditional residual vanish, on the original
sample space and in the random observed domain. -/
theorem ae_residual_boundaryHeight {Ω : Type} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hU : S43.BoundedDisk U) {G : Set Ω} {h g : Ω → Fld U}
    {O : Ω → Window} (hr : FullRecordOn 𝒢 P U G h g O) :
    ∀ᵐ ω ∂P, ω ∈ G → S43.BoundedDisk (O ω) →
      BoundaryHeight (O ω) 0 (restrictField (O ω) (h ω - g ω)) := by
  have hu : ZBAdmissible U := P201.adm hU.2
  have hG : MeasurableSet G := hr.le _ hr.success
  let r : Ω → Window × Fld U := fun ω => (O ω, g ω)
  have hrG : @Measurable Ω (Window × Fld U) 𝒢 _ r := hr.om.prodMk hr.gm
  have hrm : Measurable r := hrG.mono hr.le le_rfl
  have hA : ∀ᵐ x ∂(P.restrict G).map r, x.1 ≤ U :=
    (ae_map_iff hrm.aemeasurable (measurable_fst (N25_1.measurableSet_le_window U))).2
      ((ae_restrict_iff' hG).2 hr.sub)
  obtain ⟨K, hK, hj, hc⟩ := P1073.kernel_chars (P := P.restrict G) hu hr.hm hrm
    measurable_snd measurable_fst hA (by
      intro B hB φ
      simp only [Measure.restrict_restrict (hrm hB)]
      exact hr.cond (r ⁻¹' B ∩ G) ((hrG hB).inter hr.success) inter_subset_right φ)
  let := hK
  let S : Set ((Window × Fld U) × Fld U) := {p | p.1.1 ≤ U ∧
    BoundaryHeight p.1.1 0 (restrictField p.1.1 (p.2 - p.1.2))}
  have hS : MeasurableSet S :=
    (measurable_fst.fst.prodMk (measurable_const.prodMk
      (N27_3K1.measurable_sub_fld2 measurable_snd measurable_fst.snd)) :
      Measurable fun p : (Window × Fld U) × Fld U => (p.1.1, (0 : ℝ), p.2 - p.1.2))
      (measurableLocal_boundaryHeight U)
  let M : Set (Window × Fld U) := {x | ∀ᵐ T ∂K x, (x, T) ∈ S}
  have hM : MeasurableSet M := by
    simp only [M, ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hS.compl) measurable_const
  have hMd : ∀ᵐ x ∂(P.restrict G).map r, S43.BoundedDisk x.1 → x ∈ M := by
    filter_upwards [hA, hc] with x hx hcx hd
    have hb := ae_boundaryHeight hd 0
    rw [← residual_law hu hx hcx] at hb
    have hm : Measurable fun T : Fld U => restrictField x.1 (T - x.2) :=
      (N2_3R.measurable_restrictField hx).comp (N25_2.measurable_sub_fld x.2)
    exact (ae_of_ae_map hm.aemeasurable hb).mono fun T hT => ⟨hx, hT⟩
  have hE : ∀ᵐ p ∂(P.restrict G).map r ⊗ₘ K, p ∈ (Prod.fst ⁻¹' Mᶜ) ∪ S := by
    apply Measure.ae_compProd_of_ae_ae ((measurable_fst hM.compl).union hS)
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ M
    · exact Filter.Eventually.mono hx fun T hT => Or.inr hT
    · exact ae_of_all _ fun T => Or.inl hx
  rw [← hj] at hE
  have hE' := (ae_restrict_iff' hG).1 (ae_of_ae_map (hrm.prodMk hr.hm).aemeasurable hE)
  have hD' := (ae_restrict_iff' hG).1 (ae_of_ae_map hrm.aemeasurable hMd)
  filter_upwards [hE', hD'] with ω h1 h2 hω hd
  exact ((h1 hω).resolve_left fun hn => hn (h2 hω hd)).2

end CriticalFK.P1130
