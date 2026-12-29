import CriticalFK.P979Plan
import CriticalFK.P1038Fubini

/-! The raw law of a fixed injective tuple, integrated over the marked disk. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1038
open S07 P931 P979

/-- The raw law at fixed marks, indexed by an injective tuple. -/
theorem tuple_law (hr : RawNegativeLaw) {c : ℝ} {x y : ℂ} (hxy : S44.GoodMarks x y)
    {ι : Type} [Fintype ι] (k : RawTuple ι) {B : Set S05.Geometry} (hB : MeasurableSet B)
    (hn : ∀ᵐ J ∂S44.levelLaw c, S44.geo c x y J ∈ B → ∀ i,
      ∃ ch, S05.rawCut 2 (geometricMarks x y) (S44.geo c x y J) (k.1 i) = some ch ∧
        ch.positive = false) :
    let ρ := (S44.levelLaw c).restrict (S44.geo c x y ⁻¹' B)
    AEMeasurable (fun J => (S44.geo c x y J, fun i => rawField c x y (k.1 i) J)) ρ ∧
      ρ.map (fun J => (S44.geo c x y J, fun i => rawField c x y (k.1 i) J)) =
        (ρ.map (S44.geo c x y)).prod (fieldsLaw c ι) := by
  intro ρ
  have := P474.field_prob c
  let S : Finset ℕ := Finset.univ.image k.1
  have hmem : ∀ i, k.1 i ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let e : ι ≃ S := Equiv.ofBijective (fun i => ⟨k.1 i, hmem i⟩)
    ⟨fun i j h => k.2 (congrArg Subtype.val h), fun n => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 n.2
      exact ⟨i, Subtype.ext hi⟩⟩
  obtain ⟨hm, hl⟩ := hr c x y hxy S B hB (hn.mono fun J hJ hb n hnS => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hnS
    exact hJ hb i)
  have := fields_prob c S
  let r : (S → Fld dWin) → ι → Fld dWin := fun f i => f (e i)
  have hre : Measurable r := measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have hR : Measurable (Prod.map (id : S05.Geometry → S05.Geometry) r) :=
    measurable_id.prodMap hre
  refine ⟨hR.comp_aemeasurable hm, ?_⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hm
  have h2 : (fieldsLaw c S).map r = fieldsLaw c ι := pi_reindex e (S44.levelLaw c)
  refine h1.symm.trans ?_
  rw [hl, ← h2]
  have : IsFiniteMeasure (ρ.map (S44.geo c x y)) := inferInstance
  rw [← Measure.map_prod_map _ _ measurable_id hre, Measure.map_id]

theorem Gap2_of : CriticalFK.P979.Gap2 := by
  intro ht hr z hz c ι _ k B hB hm hn
  have := P474.marked_prob hz
  have := P474.field_prob c
  have := fields_prob c ι
  have hs := measurable_sample ht c
  have hn' := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' (hs hB)).1 hn)
  refine integrate_fibers (S05.J 2 z) (S44.levelLaw c) (fieldsLaw c ι)
    (g := fun w => (S44.signedSample c w).2) hs.snd (F := tupleFields c k) hB hm ?_
  filter_upwards [P474.ae_marked hz, hn'] with d hd hdn
  exact tuple_law hr hd k (measurable_prodMk_left hB) hdn

end CriticalFK.P1038

