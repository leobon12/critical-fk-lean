import CriticalFK.P931Seeds
import CriticalFK.P474Plan

/-! The two probability interfaces used in the fresh-field proof. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P931
open S07

def rawField (c : ℝ) (x y : ℂ) (n : ℕ) (J : Fld dWin) : Fld dWin :=
  (S05.rawCut 2 (geometricMarks x y) (S44.geo c x y J) n).elim J (S44.cutField J)

/-- The finite raw negative fields, together with the entire geometry. -/
def RawNegativeLaw : Prop := ∀ c x y, S44.GoodMarks x y →
  ∀ (S : Finset ℕ) (B : Set S05.Geometry), MeasurableSet B →
  (∀ᵐ J ∂S44.levelLaw c, S44.geo c x y J ∈ B → ∀ n ∈ S,
    ∃ ch, S05.rawCut 2 (geometricMarks x y) (S44.geo c x y J) n = some ch ∧
      ch.positive = false) →
  let μ := (S44.levelLaw c).restrict (S44.geo c x y ⁻¹' B)
  let f := fun J => (S44.geo c x y J, fun n : S => rawField c x y n J)
  AEMeasurable f μ ∧
    μ.map f = (μ.map (S44.geo c x y)).prod (fieldsLaw c S)

/-- The selected fields are fresh independently of the retained path, disks and labels. -/
def SelectedSeedLaw : Prop := ∀ z ∈ F04.positiveQuadrant, ∀ c,
  ∀ (ι : Type) [Fintype ι] (m : ℕ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    (lab : CornerPath → ι → Fin m → ℝ), Measurable pick → Measurable lab →
    (∀ v, Function.Injective (pick v)) → (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
    ∀ A : Set CornerPath, MeasurableSet A →
      (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) →
      AEMeasurable (forkSeed c pick lab) (P474.forkInput z c A) ∧
      (P474.forkInput z c A).map (forkSeed c pick lab) =
        ((P474.forkInput z c A).map (forkBase c pick lab)).prod (fieldsLaw c ι)

theorem selected_children (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    {ι : Type} (pick : CornerPath → ι → ℝ≥0 × S07.Side)
    {A : Set CornerPath} (hA : MeasurableSet A)
    (hn : ∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧ sideJump v (pick v i).2 (pick v i).1 < 0) :
    ∀ᵐ w ∂P474.forkInput z c A, ∀ i, ∃ ch,
      jumpComponent (S44.branchInField w.1 c w.2)
        (pick (P474.inputPath c w) i).1 (pick (P474.inputPath c w) i).2 = some ch ∧
      ch.positive = false := by
  have := P474.signed_prob hz c
  have hm := (path_aemeasurable ht c (signedInputLaw z c)).nullMeasurable hA
  filter_upwards [ae_restrict_of_ae (P474.signed_good ht h hz c), ae_restrict_mem₀ hm]
    with w hw hmem
  intro i
  exact negative_child c w _ hw.2.2.2.2.2.2.1
    (hn _ hmem i).1 (hn _ hmem i).2

/-- This is only the completed readout/measure assembly, not an assumption of
the requested theorem. The remaining field-law interfaces occur in P931Plan. -/
theorem Gap5_of_seedLaw (ht : S44.Q13_transport) (h : S44.P5_3)
    (hs : SelectedSeedLaw) : P474.Gap5 := by
  intro z hz c ι _ m pick lab hp hl hi hu A hA hn
  have := P474.signed_prob hz c
  have := fields_prob c ι
  haveI : IsFiniteMeasure (P474.forkInput z c A) := inferInstanceAs
    (IsFiniteMeasure ((signedInputLaw z c).restrict (P474.inputPath c ⁻¹' A)))
  obtain ⟨hseed, hlaw⟩ := hs z hz c ι m pick lab hp hl hi hu A hA hn
  have hread := seedReadout_aemeasurable ht c
    ((P474.forkInput z c A).map (forkSeed c pick lab))
  have hc := selected_children ht h hz c pick hA hn
  have he : (fun w => seedReadout c (forkSeed c pick lab w)) =ᵐ[P474.forkInput z c A]
      P474.forkReadout c pick lab := hc.mono fun w hw => seed_eq_child c pick lab w hw
  refine ⟨(hread.comp_aemeasurable hseed).congr he, ?_⟩
  calc
    (P474.forkInput z c A).map (P474.forkReadout c pick lab) =
        (P474.forkInput z c A).map (fun w => seedReadout c (forkSeed c pick lab w)) :=
      Measure.map_congr he.symm
    _ = ((P474.forkInput z c A).map (forkSeed c pick lab)).map (seedReadout c) :=
      (AEMeasurable.map_map_of_aemeasurable hread hseed).symm
    _ = (((P474.forkInput z c A).map (forkBase c pick lab)).prod
        (fieldsLaw c ι)).map (seedReadout c) := by rw [hlaw]
    _ = (P474.forkInput z c A).bind (fun w => (fieldsLaw c ι).map
        (fun J => seedReadout c (forkBase c pick lab w, J))) :=
      map_parameter_prod hseed.fst (seedReadout_aemeasurable ht c _)
    _ = P474.freshFieldForkLaw z c pick lab A := by
      apply Measure.bind_congr_right
      filter_upwards [hc] with w hw
      apply seed_fiber_eq_fresh ht
      intro i
      obtain ⟨ch, he, _⟩ := hw i
      simp only [he, Option.isSome_some]

end CriticalFK.P931
