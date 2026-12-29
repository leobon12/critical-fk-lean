import CriticalFK.P470Path
import CriticalFK.P105Excursion
import IGBlueprint.Lib.N36_3NullAnalytic

/-! P470: statements almost everywhere pass through measurable maps out of a standard Borel space, without measurability of the statement
(images of Borel sets are analytic, hence null measurable). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 (LengthPath Split rationalTime)

/-- Countably many Borel sets separate the points. -/
def Sep (Y : Type) [MeasurableSpace Y] : Prop := ∃ f : Y → ℕ → Bool, Measurable f ∧ Function.Injective f

theorem Sep.of (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] : Sep Y := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y

theorem Sep.inj {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (h : Sep Z) {f : Y → Z} (hf : Measurable f) (hi : Function.Injective f) : Sep Y := by
  obtain ⟨g, a, b⟩ := h
  exact ⟨g ∘ f, a.comp hf, b.comp hi⟩

theorem Sep.prod {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (h : Sep Y) (k : Sep Z) : Sep (Y × Z) := by
  obtain ⟨f, a, b⟩ := h
  obtain ⟨g, c, d⟩ := k
  refine (Sep.of ((ℕ → Bool) × (ℕ → Bool))).inj (f := Prod.map f g) (a.prodMap c) (b.prodMap d)

theorem sep_path : Sep LengthPath := by
  refine (Sep.of (ℕ → Split)).inj (f := fun v n => v.val (rationalTime n))
    (Measurable.of_eval fun n => P104.measurable_eval measurable_id measurable_const) fun v w h => ?_
  refine Subtype.ext (funext fun t => ?_)
  have hd : Dense (range rationalTime) := P105.rational_dense
  have : (𝓝[>] t ⊓ 𝓟 (range rationalTime)).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨u, hu, hU'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hU
    obtain ⟨q, hq, hq'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu)
    exact ⟨q, hU' hq', hq⟩
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] t ⊓ 𝓟 (range rationalTime)) ((v.2.isRightContinuous t).tendsto.mono_left inf_le_left)
    ((w.2.isRightContinuous t).tendsto.mono_left inf_le_left) ?_
  refine eventually_inf_principal.2 (.of_forall ?_)
  rintro _ ⟨n, rfl⟩
  exact congrFun h n

section
variable {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem image_null (hY : Sep Y) {X : Ω → Y} (hX : Measurable X) {S : Set Ω} (hS : MeasurableSet S) : NullMeasurableSet (X '' S) (μ.map X) := by
  obtain ⟨j, hj, hi⟩ := hY
  have h1 : AnalyticSet ((j ∘ X) '' S) := hS.analyticSet_image (hj.comp hX)
  have h2 := IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic ((μ.map X).map j) h1
  have h3 := h2.preimage (Measure.QuasiMeasurePreserving.mk hj Measure.AbsolutelyContinuous.rfl)
  rwa [image_comp, preimage_image_eq _ hi] at h3

/-- **Almost everywhere passes to the image law.** -/
theorem ae_map_of (hY : Sep Y) {X : Ω → Y} (hX : AEMeasurable X μ) {p : Y → Prop} (h : ∀ᵐ ω ∂μ, p (X ω)) : ∀ᵐ y ∂μ.map X, p y := by
  have hm := hX.measurable_mk
  have h1 : ∀ᵐ ω ∂μ, p (hX.mk X ω) := by filter_upwards [h, hX.ae_eq_mk] with ω a b; rwa [← b]
  rw [Measure.map_congr hX.ae_eq_mk]
  set N := toMeasurable μ {ω | ¬ p (hX.mk X ω)} with hN
  have hN0 : μ N = 0 := by rw [measure_toMeasurable]; exact h1
  have h2 := image_null (μ := μ) hY hm (measurableSet_toMeasurable μ {ω | ¬ p (hX.mk X ω)}).compl
  have h3 : (μ.map (hX.mk X)) ((hX.mk X) '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hm.aemeasurable h2.compl]
    refine measure_mono_null (fun ω hω => ?_) hN0
    by_contra hc
    exact hω ⟨ω, hc, rfl⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with y hy
  obtain ⟨ω, hω, rfl⟩ := not_not.1 hy
  by_contra hc
  exact hω (subset_toMeasurable _ _ hc)

/-- **Measurability passes to the image law.** -/
theorem aem_map_of (hY : Sep Y) {X : Ω → Y} (hX : AEMeasurable X μ) {f : Y → ℝ≥0∞} (h : AEMeasurable (fun ω => f (X ω)) μ) : AEMeasurable f (μ.map X) := by
  have hm := hX.measurable_mk
  have h1 : ∀ᵐ ω ∂μ, f (hX.mk X ω) = h.mk _ ω := by filter_upwards [h.ae_eq_mk, hX.ae_eq_mk] with ω a b; rw [← b]; exact a
  rw [Measure.map_congr hX.ae_eq_mk]
  set N := toMeasurable μ {ω | ¬ f (hX.mk X ω) = h.mk _ ω} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [measure_toMeasurable]; exact h1
  have hNN : ∀ ω ∈ Nᶜ, f (hX.mk X ω) = h.mk _ ω := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  have h2 := image_null (μ := μ) hY hm hNm.compl
  have h3 : (μ.map (hX.mk X)) ((hX.mk X) '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hm.aemeasurable h2.compl]
    refine measure_mono_null (fun ω hω => ?_) hN0
    by_contra hc
    exact hω ⟨ω, hc, rfl⟩
  have hn : NullMeasurable f (μ.map (hX.mk X)) := fun C hC => by
    refine (image_null (μ := μ) hY hm (hNm.compl.inter (h.measurable_mk hC))).congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with y hy
    obtain ⟨ω, hω, rfl⟩ := not_not.1 hy
    constructor
    · rintro ⟨ω', ⟨a, b⟩, e⟩
      show f _ ∈ C
      rw [← e, hNN _ a]; exact b
    · intro hc
      refine ⟨ω, ⟨hω, ?_⟩, rfl⟩
      show h.mk _ ω ∈ C
      rw [← hNN _ hω]; exact hc
  exact hn.aemeasurable

end
end CriticalFK.P470
