import CriticalFK.P1012Plan

noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
namespace CriticalFK.P1073
open P801

/-- General retained-kernel harmonicity, independent of the two hierarchies. -/
def KernelHarmonic : Prop :=
  ∀ (Ω : Type) (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Window),
    S43.BoundedDisk U → ∀ (c : ℝ) (h g : Ω → Fld U)
      (A : Ω → Window) (E : Set Ω),
    P.map h = gffLaw U (fun _ => c) → FullRecordOn 𝒜 P U E h g A →
    ∀ᵐ ω ∂P, ω ∈ E → HarmonicDist (g ω) (points (A ω))

theorem Gap3_outline (hk : KernelHarmonic) : P1012.Gap3 := by
  classical
  intro hF Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t g hg
  letI := hp.probability
  have hlaw : P.map h = gffLaw U (fun _ => c) := by
    have he := congrArg (fun Q : Measure (Fld U × Hierarchy) => Q.map Prod.fst)
      hp.left.2.2
    rw [Measure.map_map measurable_fst (hp.left.1.prodMk hp.left.2.1),
      fullGibbsLaw_field hF] at he
    exact he
  have hh := hk Ω _ P U hU c h g _ _ hlaw hg
  let v : Ω → ℂ → ℝ := fun ω =>
    if H : HarmonicDist (g ω) (points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t))
    then H.choose else 0
  refine ⟨v, hg, ?_⟩
  filter_upwards [hh] with ω hω he
  have H := hω he
  simpa only [v, dite_eq_left H, Represents] using H.choose_spec

end CriticalFK.P1073
