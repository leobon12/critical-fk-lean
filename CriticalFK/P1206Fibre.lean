import CriticalFK.P1206Kernel
import CriticalFK.P1206Window
import CriticalFK.P1194Main

/-! P1206, 4: one conditional law. The mean is read through the generator because
the reflection `2m - h` has the same law as `h`. Traces hold in all charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ComplexConjugate
namespace CriticalFK.P1206
open S10 P1018 P1183 LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)

variable {κ : Measure PlaneField} [IsProbabilityMeasure κ] {m : PlaneField} {O : Window}

theorem measurable_refl (m : PlaneField) : Measurable fun h : PlaneField => (2 : ℝ) • m - h := by
  refine measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun h : PlaneField => 2 * m φ - h φ
  exact measurable_const.sub (measurable_distOn_apply φ)

theorem law_refl (hc : Gau O κ id m) : κ.map (fun h => (2 : ℝ) • m - h) = κ := by
  have : IsProbabilityMeasure (κ.map fun h => (2 : ℝ) • m - h) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_refl m).aemeasurable).2 inferInstance
  refine law_ext fun φ => ?_
  rw [integral_map (measurable_refl m).aemeasurable (meas_cis φ).aestronglyMeasurable]
  have h1 : ∀ h : PlaneField, cis (((2 : ℝ) • m - h) φ) = cis (2 * m φ) * conj (cis (h φ)) := by
    intro h
    show cis (2 * m φ - h φ) = _
    unfold cis
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have h2 : ∫ h : PlaneField, cis (h φ) ∂κ = _ := hc φ
  simp only [h1]
  rw [integral_const_mul, integral_conj, h2]
  unfold cis charGaussian
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

/-- **The conditional mean can be read through the generator.** -/
theorem fibre_mean (g : Generator) (hc : Gau O κ id m) (hg : ∀ᵐ h ∂κ, ∃ k, Ext g h k) :
    ∃ k, Ext g m k := by
  have h1 : ∀ᵐ h ∂κ, ∃ k, Ext g ((2 : ℝ) • m - h) k := by
    have h2 := hg
    rw [← law_refl hc] at h2
    exact ae_of_ae_map (measurable_refl m).aemeasurable h2
  obtain ⟨h, ⟨k, hk⟩, l, hl⟩ := (hg.and h1).exists
  exact ⟨_, hk.half hl⟩

/-- **The characters of the read field**, for all tests, also through the origin. -/
theorem fibre_char (g : Generator) (hO : Bornology.IsBounded (points O)) (hc : Gau O κ id m)
    (hg : ∀ᵐ h ∂κ, ∃ k, Ext g h k) : Gau (mvW g O) κ (mvF g) (mvF g m) := by
  intro φ
  obtain ⟨m', hm'⟩ := fibre_mean g hc hg
  have hstep : ∀ n, ∫ h, cis (mvF g h (up (cut n φ))) ∂κ =
      charGaussian (mvF g m (up (cut n φ))) (greenCov (points (mvW g O)) (cut n φ) (cut n φ)) := by
    intro n
    have h1 : ∫ h, cis (mvF g h (up (cut n φ))) ∂κ = ∫ h : PlaneField, cis (h (psh g (cut n φ))) ∂κ := by
      refine integral_congr_ae ?_
      filter_upwards [hg] with h ⟨k, hk⟩
      rw [hk.eq, hk.1]
    rw [h1, green_mv, hm'.eq, hm'.1]
    exact hc _
  have hl : Tendsto (fun n => ∫ h, cis (mvF g h (up (cut n φ))) ∂κ) atTop
      (𝓝 (∫ h, cis (mvF g h φ) ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((meas_cis _).comp (measurable_mvF g)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun h => (norm_cis_one _).le) ?_
    filter_upwards [hg] with h ⟨k, hk⟩
    rw [hk.eq]
    exact (cis_cont.tendsto _).comp (hk.2 φ)
  have hr := (cont_char.tendsto _).comp ((hm'.2 φ).prodMk_nhds (green_cut g hO φ))
  rw [← hm'.eq] at hr
  exact tendsto_nhds_unique hl (hr.congr fun n => (hstep n).symm)

/-- The good event of P1194 in a bounded disk with constant mean. -/
theorem fibre_cell {c : ℝ} (hO : S43.BoundedDisk O) (hc : Gau O κ id m)
    (hm : ∀ φ : PlaneTest, tsupport φ ⊆ points O → m φ = c * mass φ) :
    ∀ᵐ h ∂κ, P1194.CellEvent O c (restrictField O h) := by
  have hOa : ZBAdmissible O := zbAdmissible_of_isBounded hO.2
  have hr := N2_3R.measurable_restrictField (le_top : O ≤ ⊤)
  have hli : LocallyIntegrableOn (fun _ : ℂ => c) (points O) :=
    (locallyIntegrable_const c).locallyIntegrableOn _
  have h1 : κ.map (restrictField O) = gffLaw O fun _ => c := by
    refine N27_1Fin.map_eq_gff hOa hli (N26_1Fin.gff_of_char hOa hli hr fun φ => ?_)
    have e : (testIncl O ⊤ φ : ℂ → ℝ) = φ := coe_testIncl le_top φ
    have h2 := hc (testIncl O ⊤ φ)
    rw [hm _ (by rw [e]; exact φ.tsupport_subset), e] at h2
    simp only [N25_2.restrictField_eq (le_top : O ≤ ⊤)]
    refine h2.trans ?_
    congr 1
    rw [integral_const_mul]
    unfold mass
    rw [e]
  have h3 := P1194.ae_cellEvent hO c
  rw [← h1] at h3
  exact ae_of_ae_map hr.aemeasurable h3

theorem cell_trace {c : ℝ} {h : PlaneField} (hO : S43.BoundedDisk O)
    (he : P1194.CellEvent O c (restrictField O h)) {f : SphereMap}
    (hf : Extended f disc (onSphere O)) : AngularTrace h f c := by
  have hne : (points O).Nonempty := by
    obtain ⟨z, hz⟩ := hf.1.2.1.2.nonempty
    obtain ⟨w, hw, -⟩ := hz
    exact ⟨w, hw⟩
  obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open O.isOpen hne
  have h3 := he n (P38.boundedDisk_disky hO hn)
  unfold P1194.HalfEvent at h3
  rw [P1194.pull_disc hO hn] at h3
  exact P1194.full_trace le_top h (P1194.discChart_conformal hO hn) h3 hf

end CriticalFK.P1206
