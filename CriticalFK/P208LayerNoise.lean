import CriticalFK.P208CharsNoise
import CriticalFK.P208MarkedLayer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open S10 Lib.N22_1

/-- The thin mean is harmonic throughout the union of open holes, even
when different holes carry different labels. -/
theorem layerMean_harmonic (U : Window) (A : Layer) :
    InnerProductSpace.HarmonicOnNhd (layerMean U A) (points (P201.off U A)) := by
  intro z hz
  obtain ⟨n, hn⟩ := P202.exists_cell hz
  have he : layerMean U A =ᶠ[𝓝 z] fun _ => A.label n := by
    filter_upwards [(cell U A n).isOpen.mem_nhds hn] with w hw
    exact P202.layerMean_of_mem hw
  exact (InnerProductSpace.harmonicAt_congr_nhds he).2
    (InnerProductSpace.harmonicAt_const _)

theorem bounded_locallyIntegrable {m : ℂ → ℝ} (hm : Measurable m)
    {b : ℝ} (hb : ∀ z, |m z| ≤ b) (U : Window) :
    LocallyIntegrableOn m (points U) := by
  refine LocallyIntegrable.locallyIntegrableOn (fun z => ?_) _
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  exact Measure.integrableOn_of_bounded (M := b) measure_ball_lt_top.ne
    hm.aestronglyMeasurable (ae_of_all _ fun z => hb z)

/-- The interior-noise assertion keeps the whole remaining scalar
observation, the collar, and its counted mark. B may be a proper subdomain
of a hole rather than a union of complete holes. -/
def LayerNoiseLaw (U : Window) (κ : Measure (Fld U)) (A : Layer) : Prop :=
  ∀ (B C : Window), B ≤ P201.off U A → (points B).Nonempty →
    ∀ hC : C ≤ U, Disjoint (points C) (points B) →
      ∀ (φ : Test U) (Z : Type) [MeasurableSpace Z] (K : Kernel (Fld C) Z),
        IsSFiniteKernel K →
        let E := energyReader (U := U) B (ambientVector B φ)
        let R := fun T : Fld U => (T φ - E T, restrictField C T)
        (κ.compProd (K.comap (restrictField C) (P201.res_meas hC))).map
          (fun x => (E x.1, (R x.1, x.2))) =
          (gaussianReal 0 (greenCov (points B) φ φ).toNNReal).prod
            ((κ.map R).compProd (K.comap Prod.snd measurable_snd))

theorem layer_noise_law {U : Window} (hU : ZBAdmissible U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ] {A : Layer}
    {b : ℝ} (hb : ∀ z, |layerMean U A z| ≤ b)
    (hκ : P201.Chars κ (layerMean U A) (P201.off U A)) :
    LayerNoiseLaw U κ A := by
  intro B C hB hBne hC hd φ Z _ K hK
  letI := hK
  exact chars_energyReader_count_product hU (P201.off_le U A) hB hBne hC hd
    (bounded_locallyIntegrable (P202.measurable_layerMean_z U A) hb U)
    (fun z hz => layerMean_harmonic U A z (hB hz)) hκ φ K

/-- Full conditional characters give one conull set for all interior
domains, collars, tests and counting kernels. -/
theorem fibre_layer_noise_law {U : Window} (hU : ZBAdmissible U) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, LayerNoiseLaw U (P202.fibre U P x.2) x.2 := by
  filter_upwards [P202.fibre_char hU hP, hP.2.2.1] with x hc hx
  exact layer_noise_law hU (P202.abs_layerMean_le hx.2.2.2) hc

/-- The simultaneous assertion survives any field-dependent count in
the original, unnormalized joint experiment. -/
theorem counted_fibre_layer_noise_law {U : Window} (hU : ZBAdmissible U) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    {Z : Type} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    ∀ᵐ x ∂(P.map Prod.snd).compProd
        ((P202.fibre U P).compProd (K.comap Prod.snd measurable_snd)),
      LayerNoiseLaw U (P202.fibre U P x.1) x.1 := by
  have := P223.layer_standardBorel
  have : Nonempty (Fld U × Layer) := ⟨(0, emptyLayer)⟩
  have h : ∀ᵐ A ∂P.map Prod.snd, LayerNoiseLaw U (P202.fibre U P A) A :=
    P202.ae_map_of measurable_snd (fibre_layer_noise_law hU hP)
  exact ae_compProd_fst_of_ae _ h

end CriticalFK.P208
