import CriticalFK.P11AreaCharts
import CriticalFK.P11SampleFacts

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P11
open ST2 MoT MoT.Anc

theorem planeArea_eq_of_limit {γ : ℝ} {h : PlaneField}
    (hl : QuantumZipper.IsVagueLimitOn univ (areaSeq γ h) (qArea γ h))
    (hn : qArea γ h {0} = 0) : planeArea γ h = qArea γ h := by
  change qArea γ (restrictField deletedPlane h) = _
  rw [(S03A4.area_restrict (show deletedPlane ≤ ⊤ from le_top) hl).2]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hd : points deletedPlane = ({0} : Set ℂ)ᶜ := isOpen_compl_singleton.interior_eq
  simpa only [hd, mem_compl_iff, mem_singleton_iff, not_not, setOf_eq_eq_singleton] using hn

theorem map_homeomorph_no_atoms {μ : Measure Sphere} (hμ : ∀ z, μ {z} = 0)
    (f : Sphere ≃ₜ Sphere) : ∀ z, μ.map f {z} = 0 := by
  intro z
  rw [Measure.map_apply f.continuous.measurable (measurableSet_singleton z)]
  have he : f ⁻¹' {z} = {f.symm z} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact f.toEquiv.apply_eq_iff_eq_symm_apply
  rw [he, hμ]

theorem measure_eq_off_two {μ ν : Measure Sphere} {x y : Sphere}
    (hm : ∀ z, μ {z} = 0) (hn : ∀ z, ν {z} = 0)
    (he : ∀ B, MeasurableSet B → x ∉ B → y ∉ B → μ B = ν B) : μ = ν := by
  ext B hB
  have hm0 : μ ({x} ∪ {y}) = 0 := measure_union_null (hm x) (hm y)
  have hn0 : ν ({x} ∪ {y}) = 0 := measure_union_null (hn x) (hn y)
  rw [← measure_sdiff_null hm0, ← measure_sdiff_null hn0]
  apply he _ (hB.diff ((measurableSet_singleton x).union (measurableSet_singleton y)))
  · simp
  · simp

theorem pole_image_identity (t : PoleParameters) {B : Set Sphere}
    (hinfty : pole ∉ B) (hp : pt t.1.2.2 ∉ B) :
    poleLocal t '' (pt ⁻¹' B) = pt ⁻¹' ((poleHomeomorph t).symm ⁻¹' B) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzp : z ≠ t.1.2.2 := fun h => hp (h ▸ hz)
    have hpt := poleHomeomorph_pt t hzp
    change (poleHomeomorph t).symm (pt (poleLocal t z)) ∈ B
    rw [← hpt, Homeomorph.symm_apply_apply]
    exact hz
  · intro hw
    change (poleHomeomorph t).symm (pt w) ∈ B at hw
    have hx : (poleHomeomorph t).symm (pt w) ≠ pole := fun h => hinfty (h ▸ hw)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hx
    change pt z = (poleHomeomorph t).symm (pt w) at hz
    have hzB : pt z ∈ B := by rwa [← hz] at hw
    have hzp : z ≠ t.1.2.2 := fun h => hp (h ▸ hzB)
    refine ⟨z, hzB, ?_⟩
    apply OnePoint.coe_injective
    change pt (poleLocal t z) = pt w
    rw [← poleHomeomorph_pt t hzp, hz, Homeomorph.apply_symm_apply]

theorem pole_area_transport {γ : ℝ} {h k : PlaneField} {H : HMinusOne} {t : PoleParameters}
    (hT : FieldTransform (Q γ) (poleHomeomorph t) (localField (Q γ) H) h)
    (hh : AreaRule γ ⊤ h) (hk : AreaRule γ ⊤ k) (hn : NegSobolev (1 / 8) k)
    (hI : chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h) =
      restrictField deletedPlane k) :
    (planeArea γ (localField (Q γ) H)).map pt =
      ((planeArea γ h).map pt).map (poleHomeomorph t).symm := by
  obtain ⟨hl, hna⟩ := pole_area_limit hT hh hk hn hI
  rw [planeArea_eq_of_limit hl (hna 0),
    planeArea_eq_of_limit hh.readings.limit (hh.readings.diffuse.1 0)]
  apply measure_eq_off_two (x := pole) (y := pt t.1.2.2)
    (map_pt_no_atoms hna)
    (map_homeomorph_no_atoms (map_pt_no_atoms hh.readings.diffuse.1) _)
  intro B hB hinfty hp
  rw [Measure.map_apply measurable_pt hB,
    Measure.map_apply (poleHomeomorph t).symm.continuous.measurable hB,
    Measure.map_apply measurable_pt ((poleHomeomorph t).symm.continuous.measurable hB)]
  have hD : pt ⁻¹' B ⊆ points (puncture t.1.2.2) := by
    intro z hz hzp
    exact hp (hzp ▸ hz)
  have hc := hh.readings.chart (puncture t.1.2.2) (poleLocal t) (poleLocal_conf t)
    (pt ⁻¹' B) hD (measurable_pt hB)
  rw [← pole_transform hT,
    (S03A4.area_restrict (show puncture t.1.2.2 ≤ ⊤ from le_top) hl).2,
    Measure.restrict_apply (measurable_pt hB), inter_eq_left.2 hD,
    pole_image_identity t hinfty hp] at hc
  exact hc

end CriticalFK.P11
