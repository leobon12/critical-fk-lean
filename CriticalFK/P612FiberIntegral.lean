import CriticalFK.P612Laws
import QuantumZipper.Proofs.Thm18.G4CMeasLusin

/-! P612: lower integrals of arbitrary observables constant on almost-everywhere fibres.
The measurable images used below are analytic, hence measurable in the completion.
No measurability of the observable itself is required. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P612

theorem fiber_sup_aemeasurable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y) [SFinite ν]
    {u : X → Y} (hu : Measurable u) {B : Set X} (hB : MeasurableSet B)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun y => ⨆ (x : X) (_ : x ∈ B) (_ : u x = y), f x) ν := by
  letI := upgradeStandardBorel Y
  apply NullMeasurable.aemeasurable
  apply measurable_of_Ioi
  intro a
  have he : {y | a < ⨆ (x : X) (_ : x ∈ B) (_ : u x = y), f x} =
      u '' (B ∩ {x | a < f x}) := by
    ext y
    simp only [mem_setOf_eq, lt_iSup_iff, mem_image, mem_inter_iff]
    aesop
  change NullMeasurableSet {y : Y | a < ⨆ (x : X) (_ : x ∈ B) (_ : u x = y), f x} ν
  rw [he]
  exact QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite
    ((hB.inter (measurableSet_lt measurable_const hf)).analyticSet_image hu) ν

theorem lintegral_eq_of_ae_fibers {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P Q : Measure X} {u : X → Y}
    (hu : Measurable u) [SFinite (P.map u)] {G : X → Prop} {F : X → ℝ≥0∞}
    (hP : ∀ᵐ x ∂P, G x) (hQ : ∀ᵐ x ∂Q, G x)
    (hF : ∀ x y, G x → G y → u x = u y → F x = F y)
    (he : P.map u = Q.map u) : ∫⁻ x, F x ∂P = ∫⁻ x, F x ∂Q := by
  have key (P Q : Measure X) [SFinite (P.map u)]
      (hP : ∀ᵐ x ∂P, G x) (hQ : ∀ᵐ x ∂Q, G x)
      (he : P.map u = Q.map u) : ∫⁻ x, F x ∂P ≤ ∫⁻ x, F x ∂Q := by
    obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
    have hNG (x : X) (hx : x ∈ Nᶜ) : G x := by
      by_contra hn
      exact hx (hNs hn)
    have hPN : ∀ᵐ x ∂P, x ∈ Nᶜ := by
      rw [ae_iff]
      simpa only [mem_compl_iff, not_not, setOf_mem_eq] using hN0
    obtain ⟨f, hfm, hfF, hfi⟩ := exists_measurable_le_lintegral_eq P F
    let g : Y → ℝ≥0∞ := fun y => ⨆ (x : X) (_ : x ∈ Nᶜ) (_ : u x = y), f x
    have hgm : AEMeasurable g (P.map u) := fiber_sup_aemeasurable _ hu hNm.compl hfm
    have hgP : ∀ᵐ x ∂P, f x ≤ g (u x) := hPN.mono fun x hx =>
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le rfl le_rfl))
    have hgQ : ∀ᵐ y ∂Q, g (u y) ≤ F y := hQ.mono fun y hy => by
      refine iSup_le fun x => iSup_le fun hx => iSup_le fun heq => ?_
      exact (hfF x).trans_eq (hF x y (hNG x hx) hy heq)
    calc
      ∫⁻ x, F x ∂P = ∫⁻ x, f x ∂P := hfi
      _ ≤ ∫⁻ x, g (u x) ∂P := lintegral_mono_ae hgP
      _ = ∫⁻ y, g y ∂P.map u := (lintegral_map' hgm hu.aemeasurable).symm
      _ = ∫⁻ y, g y ∂Q.map u := by rw [he]
      _ = ∫⁻ x, g (u x) ∂Q := lintegral_map' (he ▸ hgm) hu.aemeasurable
      _ ≤ ∫⁻ x, F x ∂Q := lintegral_mono_ae hgQ
  haveI : SFinite (Q.map u) := he ▸ inferInstance
  exact le_antisymm (key P Q hP hQ he) (key Q P hQ hP he.symm)

end CriticalFK.P612
