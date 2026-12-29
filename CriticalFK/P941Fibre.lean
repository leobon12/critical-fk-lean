import CriticalFK.P612FiberIntegral

/-! P941, part 0: an arbitrary function which is constant on fibres is a measurable function of the base, as soon as its lower integral and the one of
its complement add up to the total mass. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P941

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

theorem ae_image {μ : Measure X} [SFinite μ] {f : X → Y} (hf : Measurable f) {Q : X → Prop} (hQ : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ y ∂μ.map f, ∃ x, f x = y ∧ Q x := by
  letI := upgradeStandardBorel Y
  obtain ⟨Z, hZ, mZ, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have hN : NullMeasurableSet (f '' Zᶜ) (μ.map f) :=
    QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite (mZ.compl.analyticSet_image hf) _
  have h1 : (μ.map f) (f '' Zᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hN.compl]
    exact measure_mono_null (fun x hx => by_contra fun hxZ => hx (mem_image_of_mem f hxZ)) h0
  have h2 : ∀ᵐ y ∂μ.map f, y ∈ f '' Zᶜ := h1
  filter_upwards [h2] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, rfl, by_contra fun h => hx (hZ h)⟩

/-- The largest function of the base below `F` which is seen by the integral. -/
theorem fibre_minorant {J : Measure X} [IsFiniteMeasure J] {u : X → Y} (hu : Measurable u) {Ok : X → Prop} (hOk : ∀ᵐ x ∂J, Ok x) {F : X → ℝ≥0∞}
    (hF : ∀ x y, Ok x → Ok y → u x = u y → F x = F y) :
    ∃ V : Y → ℝ≥0∞, Measurable V ∧ (∀ᵐ x ∂J, V (u x) ≤ F x) ∧ ∫⁻ x, F x ∂J ≤ ∫⁻ x, V (u x) ∂J := by
  obtain ⟨Z, hZ, mZ, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hOk)
  have hG : ∀ x ∈ Zᶜ, Ok x := fun x hx => by_contra fun h => hx (hZ h)
  have hz : ∀ᵐ x ∂J, x ∈ Zᶜ := measure_eq_zero_iff_ae_notMem.1 h0
  obtain ⟨f, mf, hf, he⟩ := exists_measurable_le_lintegral_eq J F
  let g : Y → ℝ≥0∞ := fun y => ⨆ (x : X) (_ : x ∈ Zᶜ) (_ : u x = y), f x
  have mg : AEMeasurable g (J.map u) := P612.fiber_sup_aemeasurable _ hu mZ.compl mf
  have hm : ∀ᵐ x ∂J, g (u x) = mg.mk g (u x) := ae_of_ae_map hu.aemeasurable mg.ae_eq_mk
  refine ⟨mg.mk g, mg.measurable_mk, ?_, ?_⟩
  · filter_upwards [hm, hz] with y h1 hy
    rw [← h1]
    exact iSup_le fun x => iSup_le fun hx => iSup_le fun e => (hf x).trans_eq (hF x y (hG x hx) (hG y hy) e)
  · rw [he]
    refine lintegral_mono_ae ?_
    filter_upwards [hm, hz] with x h1 hx
    rw [← h1]
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le rfl le_rfl))

/-- **Measurability for nothing.** -/
theorem fibre_mean {J : Measure X} [IsFiniteMeasure J] {u : X → Y} (hu : Measurable u) {Ok : X → Prop} (hOk : ∀ᵐ x ∂J, Ok x) {F F' : X → ℝ≥0∞}
    (hF : ∀ x y, Ok x → Ok y → u x = u y → F x = F y) (hF' : ∀ x y, Ok x → Ok y → u x = u y → F' x = F' y)
    (hs : ∀ᵐ x ∂J, F x + F' x = 1) (hi : J univ ≤ ∫⁻ x, F x ∂J + ∫⁻ x, F' x ∂J) :
    ∃ V : Y → ℝ≥0∞, Measurable V ∧ ∀ᵐ x ∂J, F x = V (u x) := by
  obtain ⟨V, mV, h1, h2⟩ := fibre_minorant hu hOk hF
  obtain ⟨V', mV', h1', h2'⟩ := fibre_minorant hu hOk hF'
  refine ⟨V, mV, ?_⟩
  have hle : ∀ᵐ x ∂J, V (u x) + V' (u x) ≤ 1 := by
    filter_upwards [h1, h1', hs] with x a b c using (add_le_add a b).trans_eq c
  have mS : Measurable fun x => V (u x) + V' (u x) := (mV.comp hu).add (mV'.comp hu)
  have hI : ∫⁻ x, (V (u x) + V' (u x)) ∂J = ∫⁻ x, V (u x) ∂J + ∫⁻ x, V' (u x) ∂J := lintegral_add_left (mV.comp hu) _
  have hfin : ∫⁻ x, (V (u x) + V' (u x)) ∂J ≠ ⊤ :=
    ((lintegral_mono_ae hle).trans_lt (by rw [lintegral_one]; exact measure_lt_top _ _)).ne
  have he : (fun x => V (u x) + V' (u x)) =ᵐ[J] fun _ => 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le hle hfin aemeasurable_const ?_
    rw [lintegral_one, hI]
    exact hi.trans (add_le_add h2 h2')
  filter_upwards [h1, h1', hs, he] with x a b c d
  have hb : F' x ≠ ⊤ := fun h => by rw [h, add_top] at c; exact ENNReal.top_ne_one c
  refine le_antisymm ?_ a
  have h3 : F x + F' x ≤ V (u x) + F' x := by rw [c, ← d]; exact add_le_add le_rfl b
  exact (ENNReal.add_le_add_iff_right hb).1 h3

end CriticalFK.P941
