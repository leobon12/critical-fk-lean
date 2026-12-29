import CriticalFK.P1037Fields

/-! Raw fields at a measurably chosen tuple of indices. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1037
open S07 P931 P979

/-- Borel versions of countably many functions, read at a measurable tuple of indices. -/
theorem read_tuple {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f g : ℕ → X → Y} (hg : ∀ n, Measurable (g n))
    (he : ∀ᵐ x ∂μ, ∀ n, f n x = g n x) {k : X → ι → ℕ} (hk : Measurable k) :
    AEMeasurable (fun x i => f (k x i) x) μ := by
  have hu : Measurable (Function.uncurry g) := measurable_from_prod_countable_right hg
  have hm : Measurable (fun x i => g (k x i) x) := measurable_pi_iff.2 fun i =>
    hu.comp (((measurable_pi_apply i).comp hk).prodMk measurable_id)
  exact ⟨_, hm, he.mono fun x hx => funext fun i => hx _⟩

theorem tupleFields_aemeasurable (ht : S44.Q13_transport) (c : ℝ) {ι : Type}
    {μ : Measure P474.FieldInput} (hμ : ∀ᵐ w ∂μ, P112.Marks w.1)
    {k : P474.FieldInput → RawTuple ι} (hk : Measurable k) :
    AEMeasurable (fun w => tupleFields c (k w) w) μ :=
  read_tuple (f := fun n (w : P474.FieldInput) => rawField c w.1.1.2 w.1.2 n w.2)
    (g := fieldVersion ht c) (fieldVersion_meas ht c)
    (hμ.mono fun _ hw n => fieldVersion_eq ht c n hw)
    (k := fun w => (k w).1) (measurable_subtype_coe.comp hk)

end CriticalFK.P1037
