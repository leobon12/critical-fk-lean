import CriticalFK.P203JointCoupling
import Mathlib.MeasureTheory.Measure.Real

/-! Total variation estimates for the joint field and decoration. The
bound controls every bounded measurable observation of the pair at once. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203

theorem tv_map_le_disagreement {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) :
    tv (μ.map f) (μ.map g) ≤ (μ {x | f x ≠ g x}).toReal := by
  apply Lib.N25_2.tv_le
  intro A hA
  rw [Measure.map_apply hf hA, Measure.map_apply hg hA]
  have h₁ : μ.real (f ⁻¹' A) ≤ μ.real (g ⁻¹' A) + μ.real {x | f x ≠ g x} := by
    apply (measureReal_mono (show f ⁻¹' A ⊆ g ⁻¹' A ∪ {x | f x ≠ g x} from ?_)).trans
      (measureReal_union_le _ _)
    intro x hx
    by_cases he : f x = g x
    · apply Or.inl
      change g x ∈ A
      rw [← he]
      exact hx
    · exact Or.inr he
  have h₂ : μ.real (g ⁻¹' A) ≤ μ.real (f ⁻¹' A) + μ.real {x | f x ≠ g x} := by
    apply (measureReal_mono (show g ⁻¹' A ⊆ f ⁻¹' A ∪ {x | f x ≠ g x} from ?_)).trans
      (measureReal_union_le _ _)
    intro x hx
    by_cases he : f x = g x
    · apply Or.inl
      change f x ∈ A
      rw [he]
      exact hx
    · exact Or.inr he
  change |μ.real (f ⁻¹' A) - μ.real (g ⁻¹' A)| ≤ μ.real {x | f x ≠ g x}
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tv_le_of_coupling {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (Q : Measure (X × Y)) [IsFiniteMeasure Q] (μ : Measure X) (ν : Measure Y)
    (hQ₁ : Q.map Prod.fst = μ) (hQ₂ : Q.map Prod.snd = ν)
    {f : X → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    tv (μ.map f) (ν.map g) ≤ (Q {p | f p.1 ≠ g p.2}).toReal := by
  rw [← hQ₁, ← hQ₂, Measure.map_map hf measurable_fst,
    Measure.map_map hg measurable_snd]
  exact tv_map_le_disagreement Q (hf.comp measurable_fst) (hg.comp measurable_snd)

theorem joint_tv_le_of_locality {X Y Z A : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace A]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g)
    {a : X → A} {b : Y → A} (ha : Measurable a) (hb : Measurable b)
    {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hlocal : ∀ x ∈ G, ∀ y ∈ H, f x = g y → a x = b y) :
    tv (μ.map (fun x => (f x, a x))) (ν.map (fun y => (g y, b y))) ≤
      tv (μ.map f) (ν.map g) + (μ Gᶜ).toReal + (ν Hᶜ).toReal := by
  obtain ⟨Q, h₁, h₂, h₃⟩ := exists_joint_local_coupling μ ν hf hg a b hG hH hlocal
  have htv := tv_le_of_coupling (Q : Measure (X × Y)) μ ν h₁ h₂
    (hf.prodMk ha) (hg.prodMk hb)
  have ht := ENNReal.toReal_mono
    (show ENNReal.ofReal (tv (μ.map f) (ν.map g)) + μ Gᶜ + ν Hᶜ ≠ ∞ by finiteness) h₃
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),
    ENNReal.toReal_ofReal Lib.N25_2.tv_nonneg] at ht
  exact htv.trans ht

end CriticalFK.P203
