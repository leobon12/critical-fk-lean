import CriticalFK.P612Laws

/-! P792: push-forward by a map which is injective on a set of full measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P792

/-- A measurable map which is injective on a set of full measure acts on measures like an
embedding: no measurability of the predicate or of the integrand is needed. -/
theorem push_of_ae_inj {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} {T : X → Y} (hT : Measurable T)
    {G : X → Prop} (hG : ∀ᵐ x ∂μ, G x) (hi : ∀ x y, G x → G y → T x = T y → x = y) :
    (∀ p : Y → Prop, (∀ᵐ x ∂μ, p (T x)) → ∀ᵐ y ∂μ.map T, p y) ∧
    ∀ F : Y → ℝ≥0∞, ∫⁻ y, F y ∂μ.map T = ∫⁻ x, F (T x) ∂μ := by
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have hB := hNm.compl
  have hBG (x : X) (hx : x ∈ Nᶜ) : G x := by
    by_contra hn
    exact hx (hNs hn)
  let v : (Nᶜ : Set X) → X := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hB
  have hres : μ.restrict Nᶜ = μ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hN0)
  have hμ : (μ.comap v).map v = μ := (map_comap_subtype_coe hB μ).trans hres
  have : StandardBorelSpace (Nᶜ : Set X) := hB.standardBorel
  have he : MeasurableEmbedding (T ∘ v) := (hT.comp hv.measurable).measurableEmbedding
    fun x y hxy => Subtype.ext (hi _ _ (hBG _ x.2) (hBG _ y.2) hxy)
  have hmap : μ.map T = (μ.comap v).map (T ∘ v) := by
    rw [← Measure.map_map hT hv.measurable, hμ]
  constructor
  · intro p hp
    rw [hmap, he.ae_map_iff]
    rw [← hμ, hv.ae_map_iff] at hp
    exact hp
  · intro F
    rw [hmap, he.lintegral_map]
    conv_rhs => rw [← hμ, hv.lintegral_map]
    rfl

end CriticalFK.P792
