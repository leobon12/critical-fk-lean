import IGBlueprint.Laws
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! P1069: an abstract conditioning lemma. If a point `x` is resampled from `a x` by one kernel, both under the
base law and under a marked law, then the intensity of the marks is a function of `a x`. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1069

theorem given_joint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {a : X → Y} (ha : Measurable a) (K : Kernel Y X) [IsMarkovKernel K] (h : Given μ a id K) :
    μ.map (fun x => (a x, x)) = μ.map a ⊗ₘ K := by
  have hm : Measurable fun x => (a x, x) := ha.prodMk measurable_id
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht), Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs (K.measurable_coe ht) ha]
  exact h.2.2.2.2 s t hs ht

/-- **The intensity of the marks is local.** -/
theorem local_intensity {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] {μ : Measure X} [IsFiniteMeasure μ] {a : X → Y} (ha : Measurable a)
    (K : Kernel Y X) [IsMarkovKernel K] (hμ : Given μ a id K) {ρ : Measure (X × W)} [IsFiniteMeasure ρ]
    (hac : ρ.map (fun x => a x.1) ≪ μ.map a)
    (hρ : ∀ (B : Set X) (C : Set W), MeasurableSet B → MeasurableSet C →
      ρ (B ×ˢ C) = ∫⁻ x in Prod.snd ⁻¹' C, K (a x.1) B ∂ρ) :
    ∃ N : Kernel Y W, IsSFiniteKernel N ∧ ρ = μ ⊗ₘ (N.comap a ha) := by
  have hq : Measurable fun x : X × W => (a x.1, x.2) := (ha.comp measurable_fst).prodMk measurable_snd
  set σ : Measure (Y × W) := ρ.map fun x => (a x.1, x.2) with hσ
  obtain ⟨R, hRm, hR⟩ : ∃ R : Kernel Y W, IsMarkovKernel R ∧ σ.fst ⊗ₘ R = σ :=
    ⟨σ.condKernel, inferInstance, σ.disintegrate σ.condKernel⟩
  have hfst : σ.fst = ρ.map fun x => a x.1 := by
    unfold Measure.fst
    rw [hσ, Measure.map_map measurable_fst hq]
    rfl
  let g : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (σ.fst.rnDeriv (μ.map a) y).toReal
  have hgm : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal
  have hgd : (μ.map a).withDensity g = σ.fst := by
    rw [withDensity_congr_ae (ofReal_toReal_ae_eq (Measure.rnDeriv_lt_top σ.fst (μ.map a)))]
    exact Measure.withDensity_rnDeriv_eq _ _ (hfst ▸ hac)
  have hgu : Measurable (Function.uncurry fun (y : Y) (_ : W) => g y) := hgm.comp measurable_fst
  let N : Kernel Y W := R.withDensity fun y _ => g y
  have hNs : IsSFiniteKernel N := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hN : ∀ y C, N y C = g y * R y C := fun y C => by
    show Kernel.withDensity _ _ y C = _
    rw [Kernel.withDensity_apply _ hgu, withDensity_const, Measure.smul_apply, smul_eq_mul]
  refine ⟨N, hNs, Measure.ext_prod fun {B C} hB hC => ?_⟩
  have hNm : Measurable fun y => N y C := N.measurable_coe hC
  have hKm : Measurable fun y => K y B := K.measurable_coe hB
  have h1 : ρ (B ×ˢ C) = ∫⁻ y, g y * (K y B * R y C) ∂μ.map a := by
    rw [hρ B C hB hC]
    have e1 : ∫⁻ x in Prod.snd ⁻¹' C, K (a x.1) B ∂ρ = ∫⁻ p in univ ×ˢ C, K p.1 B ∂σ := by
      rw [hσ, setLIntegral_map (f := fun p : Y × W => K p.1 B) (MeasurableSet.univ.prod hC) (hKm.comp measurable_fst) hq]
      congr 2
      ext x; simp
    rw [e1, ← hR, Measure.setLIntegral_compProd (f := fun p : Y × W => K p.1 B) (hKm.comp measurable_fst)
      MeasurableSet.univ hC, Measure.restrict_univ, ← hgd]
    simp only [setLIntegral_const]
    exact lintegral_withDensity_eq_lintegral_mul _ hgm (hKm.mul (R.measurable_coe hC))
  have h2 : (μ ⊗ₘ (N.comap a ha)) (B ×ˢ C) = ∫⁻ p in univ ×ˢ B, N p.1 C ∂(μ.map a ⊗ₘ K) := by
    rw [Measure.compProd_apply_prod hB hC, ← given_joint ha K hμ,
      setLIntegral_map (f := fun p : Y × X => N p.1 C) (MeasurableSet.univ.prod hB) (hNm.comp measurable_fst) (show Measurable fun x => (a x, x) from ha.prodMk measurable_id)]
    simp only [Kernel.comap_apply]
    congr 2
    ext x; simp
  rw [h1, h2, Measure.setLIntegral_compProd (f := fun p : Y × X => N p.1 C) (hNm.comp measurable_fst) MeasurableSet.univ hB, Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  simp only [setLIntegral_const, hN]
  ring

#print axioms local_intensity
end CriticalFK.P1069
