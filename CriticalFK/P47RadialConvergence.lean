import CriticalFK.P47Cylinder
import CriticalFK.P44CriticalWeights

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01 MoT.S03A2

theorem vague_exp {U : Window} {m : ℕ → Measure ℂ} {μ : Measure ℂ}
    (hm : ∀ n, LocalMeasure U (m n)) (H : Vg (points U) m μ)
    {v : ℕ → ℂ → ℝ} {v₀ : ℂ → ℝ}
    (hv : ∀ n, ContinuousOn (v n) (points U)) (hv₀ : ContinuousOn v₀ (points U))
    (ht : ∀ K, IsCompact K → K ⊆ points U → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ z ∈ K, |v n z - v₀ z| < ε) :
    Vg (points U) (fun n => (m n).withDensity (fun z => ENNReal.ofReal (Real.exp (v n z))))
      (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (v₀ z)))) := by
  have hl := localMeasure_withDensity (U := U) ⟨H.1, H.2.1⟩ hv₀.rexp
  refine ⟨hl.1, hl.2, fun f hf hfc hfU => ?_⟩
  have hi (ν : Measure ℂ) (hν : ν (points U)ᶜ = 0) (u : ℂ → ℝ)
      (hu : ContinuousOn u (points U)) :
      (∫ z, f z ∂ν.withDensity (fun z => ENNReal.ofReal (Real.exp (u z)))) =
        ∫ z, Real.exp (u z) * f z ∂ν := by
    have ha := (aemeasurable_on_support hν hu).exp.ennreal_ofReal
    have he := integral_withDensity_eq_integral_toReal_smul₀ ha
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (g := f)
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using he
  simp only [hi μ H.1 v₀ hv₀, hi (m _) (hm _).1 _ (hv _)]
  exact QuantumZipper.GoodSample.tendsto_integral_exp_mul U.isOpen
    (Eventually.of_forall fun n => (hm n).2) H.2.2 hv₀
    (Eventually.of_forall hv) ht hf hfc hfU

theorem radial_exponents_uniform {γ a : ℕ → ℝ}
    (hγ : Tendsto γ atTop (𝓝 2)) (ha : Tendsto a atTop (𝓝 0))
    {ω : ShapeSample} (hc : Continuous (radialDeficit 0 ω)) :
    ∀ K, IsCompact K → K ⊆ points deletedPlane → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ z ∈ K,
        |(-γ n * radialDeficit (a n) ω (Real.log ‖z‖)) -
          (-2 * radialDeficit 0 ω (Real.log ‖z‖))| < ε := by
  intro K hK hKU ε hε
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuousOn_lognorm.mono hKU)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((hc.comp_continuousOn continuousOn_lognorm).mono hKU)
  have ht : Tendsto (fun n => |γ n| * |a n| * (|M| + 1) +
      |γ n - 2| * (|B| + 1)) atTop (𝓝 0) := by
    convert ((hγ.abs.mul ha.abs).mul_const (|M| + 1)).add
      ((hγ.sub tendsto_const_nhds).abs.mul_const (|B| + 1)) using 1 <;> norm_num
  filter_upwards [(tendsto_order.1 ht).2 _ hε] with n hn z hz
  have hm : |Real.log ‖z‖| ≤ |M| + 1 := by
    have := hM z hz
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  have hb : |radialDeficit 0 ω (Real.log ‖z‖)| ≤ |B| + 1 := by
    have := hB z hz
    dsimp only [Function.comp_apply] at this
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self B]
  have hd := P44.radial_drift_lipschitz ω (a n) 0 (Real.log ‖z‖)
  simp only [sub_zero] at hd
  calc
    _ = |(-γ n) * (radialDeficit (a n) ω (Real.log ‖z‖) -
        radialDeficit 0 ω (Real.log ‖z‖)) +
        (2 - γ n) * radialDeficit 0 ω (Real.log ‖z‖)| := by congr 1; ring
    _ ≤ |γ n| * |radialDeficit (a n) ω (Real.log ‖z‖) -
        radialDeficit 0 ω (Real.log ‖z‖)| +
        |γ n - 2| * |radialDeficit 0 ω (Real.log ‖z‖)| := by
          simpa only [abs_mul, abs_neg, abs_sub_comm] using abs_add_le
            ((-γ n) * (radialDeficit (a n) ω (Real.log ‖z‖) -
              radialDeficit 0 ω (Real.log ‖z‖)))
            ((2 - γ n) * radialDeficit 0 ω (Real.log ‖z‖))
    _ ≤ |γ n| * (|a n| * (|M| + 1)) + |γ n - 2| * (|B| + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left hm (abs_nonneg _))) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    _ < ε := by simpa only [mul_assoc] using hn

theorem shape_vague {γ a : ℕ → ℝ} (hγv : ∀ n, γ n ∈ Ioo (0 : ℝ) 2)
    (hγ : Tendsto γ atTop (𝓝 2)) (ha : Tendsto a atTop (𝓝 0))
    {ω : ShapeSample} (hc : ∀ a, Continuous (radialDeficit a ω))
    (hy : ∀ n, AreaWeyl (γ n) (lateralField ω))
    (hw : ∀ n, shapeMeasure (γ n) (a n) ω =
      (cylinderChaos (γ n) (lateralField ω)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-γ n * radialDeficit (a n) ω (Real.log ‖z‖)))))
    (H : Vg (points deletedPlane)
      (fun n => normalizedChaos (γ n) (chargedCylinder 2 (lateralField ω))) (lateralCritical ω)) :
    Vg (points deletedPlane) (fun n => shapeMeasure (γ n) (a n) ω)
      (criticalCylinderMeasure ω) := by
  have hq : Tendsto (fun n => γ n * (2 - MoT.Q (γ n))) atTop (𝓝 0) := by
    have hQ : Tendsto (fun n => MoT.Q (γ n)) atTop (𝓝 2) := by
      convert
        ((tendsto_const_nhds (x := (2 : ℝ))).div hγ (by norm_num : (2 : ℝ) ≠ 0)).add
          (hγ.div_const 2) using 1 <;> norm_num [MoT.Q, QuantumZipper.Qc]
    simpa using hγ.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hQ)
  have H' := vague_exp_mul
    (fun n => normalizedChaos_local (hγv n).2 (chargedCylinder 2 (lateralField ω)))
    H hq continuousOn_lognorm
  simp only [← P44.cylinder_charge_density (hy _), zero_mul, Real.exp_zero,
    ENNReal.ofReal_one, withDensity_const, one_smul] at H'
  have H'' := vague_exp (fun n => normalizedChaos_local (hγv n).2
      (chargedCylinder (ST2.QGamma (γ n)) (lateralField ω))) H'
    (fun n => continuousOn_const.mul ((hc (a n)).comp_continuousOn continuousOn_lognorm))
    (continuousOn_const.mul ((hc 0).comp_continuousOn continuousOn_lognorm))
    (radial_exponents_uniform hγ ha (hc 0))
  change Vg (points deletedPlane)
    (fun n => (cylinderChaos (γ n) (lateralField ω)).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-γ n * radialDeficit (a n) ω (Real.log ‖z‖)))))
    (criticalCylinderMeasure ω) at H''
  simpa only [← hw] using H''

theorem shape_localWeak (hE : S01.E2_1) {a : ℝ → ℝ}
    (ha : Tendsto a (𝓝[<] 2) (𝓝 0)) :
    LocalWeakInProbability shapeLaw (𝓝[<] 2) deletedPlane
      (fun γ => shapeMeasure γ (a γ)) criticalCylinderMeasure := by
  apply localWeak_of_subseq (fun γ => measurable_shapeMeasure γ (a γ))
    (measurable_criticalCylinderMeasure measurable_lateralCritical)
  intro γ hγv hγ
  have H : LocalWeakInProbability shapeLaw atTop deletedPlane
      (fun n ω => normalizedChaos (γ n) (chargedCylinder 2 (lateralField ω))) lateralCritical := by
    intro φ hφ
    have H := lateral_localWeak hE φ hφ
    exact ⟨fun n => H.1 (γ n), H.2.1, H.2.2.comp hγ⟩
  obtain ⟨ns, hns, hvg⟩ := exists_vague_subseq
    (fun n ω => normalizedChaos_local (hγv n).2 _) (fun ω => criticalChaos_local _) H
  have hy : ∀ᵐ ω ∂shapeLaw, ∀ n, AreaWeyl (γ n) (lateralField ω) :=
    ae_all_iff.2 fun n => Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (MoT.S04C3.ae_plane (hγv n)))
  have hw := ae_all_iff.2 fun n => P44.shapeMeasure_weyl (hγv n) (a (γ n))
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hvg, hy, hw, P44.radial_starts_ae] with ω hv hy hw hc
  exact shape_vague (fun n => hγv (ns n))
    ((tendsto_nhds_of_tendsto_nhdsWithin hγ).comp hns.tendsto_atTop)
    (ha.comp (hγ.comp hns.tendsto_atTop))
    (fun a => (P44.radial_continuous hc a).1) (fun n => hy (ns n)) (fun n => hw (ns n)) hv

theorem drift_tendsto : Tendsto drift (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun γ : ℝ => γ) (𝓝[<] 2) (𝓝 2) := nhdsWithin_le_nhds
  change Tendsto (fun γ : ℝ => 2 / γ - γ / 2) (𝓝[<] 2) (𝓝 0)
  simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div ht (by norm_num : (2 : ℝ) ≠ 0)).sub
    (ht.div_const 2)

end CriticalFK.P47
