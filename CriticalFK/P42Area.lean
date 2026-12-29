import CriticalFK.S01StatementsLocal
import MoT.S03A5
import MoT.S03A4
import MoT.S03A9AD

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P42
open CriticalFK.S01 MoT

theorem disk_gff (z : ℂ) (r : ℝ) : GFF (diskLaw z r) id 0 :=
  Lib.N25_2.gff_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
    (MoT.S03S2.zero_loc _)

theorem disk_local (z : ℂ) (r : ℝ) : Anc.LocGFF (diskWindow z r) (diskLaw z r) := by
  have H := MoT.S03A9A.loc_gff (disk_gff z r)
  change Anc.LocGFF (diskWindow z r) ((diskLaw z r).map id) at H
  rwa [Measure.map_id] at H

theorem area_properties (z : ℂ) (r : ℝ) {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂diskLaw z r,
      dyadicVague (points (diskWindow z r)) (localArea γ h) (qArea γ h) ∧
      GoodChaos (diskWindow z r) (qArea γ h) ∧
      ∀ F : ℂ → ℝ, ContinuousOn F (points (diskWindow z r)) →
        qArea γ (h + regular (diskWindow z r) F) =
          (qArea γ h).withDensity (fun w => ENNReal.ofReal (Real.exp (γ * F w))) := by
  have hl := disk_local z r
  filter_upwards [MoT.S03A2.area_class hγ _ _ hl,
    (MoT.S03A5.diffuse_support hγ).1 _ _ hl] with h H hd
  refine ⟨H.self.dyadic, ⟨⟨H.self.lim.1, H.self.lim.2.1⟩, hd.1, ?_⟩, H.weyl⟩
  intro V hV hVU hne
  exact hd.2 V hVU hV hne

/-- Pushforward through a map which is continuous only on the measure's support. -/
theorem supported_map_eq {U V : Set ℂ} {μ ν : Measure ℂ} {f : ℂ → ℂ}
    (hV : MeasurableSet V) (hμ : μ Vᶜ = 0) (hν : ν Uᶜ = 0)
    (hf : ContinuousOn f V) (hb : BijOn f V U)
    (he : ∀ B ⊆ V, MeasurableSet B → μ B = ν (f '' B)) : μ.map f = ν := by
  let f' : ℂ → ℂ := V.piecewise f (fun _ => 0)
  have hm : Measurable f' := hf.measurable_piecewise continuousOn_const hV
  have hff : f =ᵐ[μ] f' := by
    filter_upwards [show ∀ᵐ z ∂μ, z ∈ V from ae_iff.2 hμ] with z hz
    exact (piecewise_eq_of_mem V f (fun _ => 0) hz).symm
  rw [Measure.map_congr hff]
  ext B hB
  rw [Measure.map_apply hm hB, ← measure_inter_conull hμ]
  rw [he (f' ⁻¹' B ∩ V) inter_subset_right ((hm hB).inter hV)]
  have hs : f '' (f' ⁻¹' B ∩ V) = B ∩ U := by
    ext w
    constructor
    · rintro ⟨v, ⟨hvB, hv⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, f', piecewise_eq_of_mem V f (fun _ => 0) hv] using hvB,
        hb.mapsTo hv⟩
    · rintro ⟨hwB, hwU⟩
      obtain ⟨v, hv, rfl⟩ := hb.surjOn hwU
      exact ⟨v, ⟨by simpa only [mem_preimage, f', piecewise_eq_of_mem V f (fun _ => 0) hv] using hwB,
        hv⟩, rfl⟩
  rw [hs, measure_inter_conull hν]

theorem area_covariance {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {U V : Window} {h : Fld U} (H : MoT.Sk03.AreaGood γ h)
    {f : ℂ → ℂ} (hf : MoT.ConfOnto f V U) :
    (qArea γ (MoT.chg γ V f h)).map f = qArea γ h := by
  obtain ⟨hV, he⟩ := MoT.S03A4.area_chart hγ H hf.conf
  exact supported_map_eq V.isOpen.measurableSet hV.lim.1 H.lim.1
    hf.1.continuousOn hf.2 he

theorem disk_covariance (z : ℂ) (r : ℝ) {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (V : Window) (f : ℂ → ℂ) (hf : MoT.ConfOnto f V (diskWindow z r)) :
    ∀ᵐ h ∂diskLaw z r, (qArea γ (MoT.chg γ V f h)).map f = qArea γ h :=
  (MoT.S03A9A.area_good hγ (disk_local z r)).mono
    (fun _ H => area_covariance hγ H hf)

end CriticalFK.P42
