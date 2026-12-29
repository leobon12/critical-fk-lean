import CriticalFK.P208Campbell
import CriticalFK.P206Product
import Mathlib.Probability.Kernel.Composition.Lemmas

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P208

theorem ae_compProd_fst_of_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ.compProd κ, P x.1 := by
  let N := toMeasurable μ {x | ¬ P x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hz : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have hn : ∀ᵐ x ∂μ, x ∉ N := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
  have hp := Measure.ae_compProd_of_ae_fst κ hN.compl hn
  filter_upwards [hp] with x hx
  by_contra hbad
  exact hx (subset_toMeasurable _ _ hbad)

/-- An independent conditional observation can be appended before or after
forgetting the unretained coordinates of a Campbell sample. -/
theorem observation_extension_law {X A B C : Type*}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (Q : Measure X) [SFinite Q] (μ : Measure A) [SFinite μ]
    (κ : Kernel A B) [IsSFiniteKernel κ] (η : Kernel A C) [IsSFiniteKernel η]
    {f : X → A × B} (hf : Measurable f) (h : Q.map f = μ.compProd κ) :
    (Q.compProd (η.comap (fun x => (f x).1) hf.fst)).map
      (fun x : X × C => ((f x.1).1, ((f x.1).2, x.2))) = μ.compProd (κ.prod η) := by
  have hm : Measurable (fun x : X × C => ((f x.1).1, ((f x.1).2, x.2))) :=
    (hf.fst.comp measurable_fst).prodMk
      ((hf.snd.comp measurable_fst).prodMk measurable_snd)
  ext E hE
  rw [Measure.map_apply hm hE, Measure.compProd_apply (hE.preimage hm),
    Measure.compProd_apply hE]
  let g : A × B → ℝ≥0∞ := fun x => η x.1 {c | (x.1, (x.2, c)) ∈ E}
  have hg : Measurable g := by
    exact Kernel.measurable_kernel_prodMk_left
      (κ := η.comap Prod.fst measurable_fst)
      (hE.preimage (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  calc
    _ = ∫⁻ x, g (f x) ∂Q := rfl
    _ = ∫⁻ x, g x ∂Q.map f := (lintegral_map hg hf).symm
    _ = ∫⁻ x, g x ∂μ.compProd κ := by rw [h]
    _ = ∫⁻ a, ∫⁻ b, g (a, b) ∂κ a ∂μ := Measure.lintegral_compProd hg
    _ = _ := by
      apply lintegral_congr
      intro a
      rw [Kernel.prod_apply, Measure.prod_apply (hE.preimage measurable_prodMk_left)]
      rfl

/-- Campbell sums can be tested after adding a conditionally independent
observation. The tested property need not itself be measurable. -/
theorem ae_counted_extension {X A B C ι : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (Q : Measure X) [SFinite Q] (μ : Measure A) [SFinite μ]
    (κ : Kernel A B) [IsSFiniteKernel κ] (η : Kernel A C) [IsSFiniteKernel η]
    (field : X → A) (hfield : Measurable field)
    (obs : ι → X → B) (hobs : ∀ n, Measurable (obs n))
    (E : ι → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hlaw : μ.compProd κ = Measure.sum (fun n =>
      (Q.restrict (E n)).map (fun x => (field x, obs n x))))
    (R : A → B → C → Prop)
    (hR : ∀ᵐ x ∂μ.compProd (κ.prod η), R x.1 x.2.1 x.2.2) :
    ∀ᵐ x ∂Q.compProd (η.comap field hfield),
      ∀ n, x.1 ∈ E n → R (field x.1) (obs n x.1) x.2 := by
  apply ae_all_iff.mpr
  intro n
  let Qn := Q.restrict (E n)
  let fn : X → A × B := fun x => (field x, obs n x)
  have hfn : Measurable fn := hfield.prodMk (hobs n)
  have hle : Qn.map fn ≤ μ.compProd κ := by
    rw [hlaw]
    exact Measure.le_sum (fun n =>
      (Q.restrict (E n)).map (fun x => (field x, obs n x))) n
  have hac : (Qn.map fn).compProd (η.comap Prod.fst measurable_fst) ≪
      (μ.compProd κ).compProd (η.comap Prod.fst measurable_fst) :=
    (Measure.absolutelyContinuous_of_le hle).compProd_left
      (η.comap Prod.fst measurable_fst)
  have hsource : ∀ᵐ x ∂(μ.compProd κ).compProd (η.comap Prod.fst measurable_fst),
      R x.1.1 x.1.2 x.2 := by
    have hl := observation_extension_law (μ.compProd κ) μ κ η measurable_id
      (by rw [Measure.map_id])
    rw [← hl] at hR
    exact ae_of_ae_map
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)).aemeasurable hR
  have hn : ∀ᵐ x ∂(Qn.map fn).compProd (η.comap Prod.fst measurable_fst),
      R x.1.1 x.1.2 x.2 := hac.ae_le hsource
  have heq : (Qn.map fn).compProd (η.comap Prod.fst measurable_fst) =
      (Qn.compProd (η.comap field hfield)).map (Prod.map fn id) := by
    have hm : Measurable (Prod.map fn (id : C → C)) := hfn.prodMap measurable_id
    ext D hD
    rw [Measure.map_apply hm hD, Measure.compProd_apply hD,
      Measure.compProd_apply (hD.preimage hm),
      lintegral_map (Kernel.measurable_kernel_prodMk_left hD) hfn]
    rfl
  rw [heq] at hn
  have hn' := ae_of_ae_map (hfn.prodMap (measurable_id : Measurable (id : C → C))).aemeasurable hn
  have hrestrict : Qn.compProd (η.comap field hfield) =
      (Q.compProd (η.comap field hfield)).restrict (E n ×ˢ univ) := by
    ext D hD
    rw [Measure.restrict_apply hD, Measure.compProd_apply hD,
      Measure.compProd_apply (hD.inter ((hE n).prod .univ)),
      ← lintegral_indicator (hE n)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx]
      congr 1
      ext c
      simp [hx]
    · rw [indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' (D ∩ E n ×ˢ univ) = ∅ := by
        ext c
        simp [hx]
      rw [hempty, measure_empty]
  rw [hrestrict] at hn'
  have hn'' := (ae_restrict_iff' ((hE n).prod .univ)).mp hn'
  filter_upwards [hn''] with x hx hxE
  exact hx ⟨hxE, mem_univ _⟩

end CriticalFK.P208
