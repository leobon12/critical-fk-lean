import CriticalFK.P1819Borel
import CriticalFK.P1159
import CriticalFK.P1513

/-! P1819: for both kinds of surfaces almost every sample with almost all marks is `Sound`; a Borel set of good trees. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1159 P1651 P1160

/-! ## A Borel set of good trees -/

theorem apart_measurable : MeasurableSet {t : S12.PrimaryInput | Apart t} := by
  let f : ℕ → Unit ⊕ S12.PrimaryNode → Prop := fun k => Sum.elim (fun _ => True) fun v => v.2.2.2.2.2.2.2.1 k ≠ .inr v.2.2.2.1
  have hf : ∀ k, Measurable (f k) := fun k => by
    refine Measurable.sumElim measurable_const (Measurable.not (Measurable.eq ?_ ?_))
    · exact (measurable_pi_apply k).comp measurable_snd.snd.snd.snd.snd.snd.snd.fst
    · exact measurable_inr.comp measurable_snd.snd.snd.fst
  have e : {t : S12.PrimaryInput | Apart t} = {t | ∀ a k, f k (t a)} := by
    ext t
    refine ⟨fun h a k => ?_, fun h a v hv k => ?_⟩
    · cases hv : t a with
      | inl u => trivial
      | inr v => exact h a v hv k
    · have := h a k
      rwa [hv] at this
  rw [e]
  exact measurableSet_setOfPred.2 (Measurable.forall fun a => Measurable.forall fun k => (hf k).comp (measurable_pi_apply a))

/-- Trees with nice nodes whose lists avoid the source. -/
def Fine (t : S12.PrimaryInput) : Prop := (∀ A, Nice (val (limitOf t) A)) ∧ Apart t

theorem fine_null (μ : Measure S12.PrimaryInput) [IsFiniteMeasure μ] : NullMeasurableSet {t | Fine t} μ := by
  have m : ∀ A, Measurable fun t : S12.PrimaryInput => val (limitOf t) A := val_measurable (L := limitOf) measurable_id
  have e : {t | Fine t} = (⋂ A, (fun t => val (limitOf t) A) ⁻¹' {e | Nice e}) ∩ {t | Apart t} := by
    ext t; simp [Fine]
  rw [e]
  exact (NullMeasurableSet.iInter fun A => (nice_null _).preimage ((m A).quasiMeasurePreserving μ)).inter
    apart_measurable.nullMeasurableSet

section one
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem tree_measurable (hx : IsSurface κ x) : Measurable fun ω => (x.primary.limit ω).tree := (P589.surface_core κ x hx).2.1.fst

/-- What holds at almost every sample, for both kinds. -/
theorem kind_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hx : IsSurface κ x) :
    (∀ᵐ ω ∂x.primary.law, Fine (x.primary.limit ω).tree) ∧
      ∀ᵐ ω ∂x.primary.law, ∀ j (q : SeedKey), (x.primary.finite j ω).2.1.2 q ∈ Ico (0:ℝ) 1 := by
  have key : (∀ᵐ ω ∂x.primary.law, ∀ A, Nice (val (x.primary.limit ω) A)) ∧ P964.Ext x.primary ∧
      ∀ᵐ ω ∂x.primary.law, ∀ j (q : SeedKey), (x.primary.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
    cases κ with
    | free =>
      have X := P964.ext_raw h1 h3 hx.1.1
      refine ⟨raw_has fanHas_nice nice_null h1 h3 hx.1.1, X, P1513.seeds_ae X.finite fun j => ?_⟩
      rw [(hx.1.1.1.2.1 j).2.2]
      exact P562.pairLaw_tape_ac _
    | unit n =>
      have X := P964.ext_exact h1 h3 hx.1
      refine ⟨exact_has fanHas_nice nice_null h1 h3 hx.1, X, P1513.seeds_ae X.finite fun j => ?_⟩
      rw [(hx.1.2.2.1 j).2]
      exact ((P1164.exact_ac_pair (n j) (X.pos j)).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)
  obtain ⟨k1, X, k2⟩ := key
  refine ⟨?_, k2.mono fun ω h j q => Ioo_subset_Ico_self (h j q)⟩
  filter_upwards [k1, P964.keyed_ae h1 h3 X] with ω a1 a2
  refine ⟨fun A => ?_, fun a v hv k => ?_⟩
  · have h := a1 A
    unfold val at h ⊢
    rw [perimeter_start] at h ⊢
    exact h
  · have h := (a2 a).active k
    unfold P964.limT at h
    rw [hv] at h
    exact h

/-- The sample as finite maps, tree and marks. -/
def dataAt (x : RawSurfaceData Ω) (z : Ω × MosaicMarks) : Data := (fun j => x.primary.finite j z.1, (x.primary.limit z.1).tree, z.2)

theorem sound_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hx : IsSurface κ x) (c : FiniteChartCode)
    {B : Set S12.PrimaryInput} (hB : ∀ᵐ ω ∂x.primary.law, (x.primary.limit ω).tree ∈ B) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure x.primary c bound, z ∈ stableChartEvent x.primary c bound → Sound c B x.primary.scale (dataAt x z) := by
  have := (P589.surface_core κ x hx).1
  have := P599.Cut.markLaw_sfinite
  obtain ⟨-, l1, l2⟩ := labels_ring hx
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, q ω) → ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, q z.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  refine ae_restrict_of_ae ?_
  filter_upwards [up hB, up l1, up l2, up (kind_ae h1 h3 hx).2, quiet_ae (tree_measurable hx).aemeasurable] with z a1 a2 a3 a4 a5 hz
  refine ⟨a1, a5, fun a => (a2 a).2.2.2, fun i => ?_, fun j => ⟨x.primary.placement z.1 j⟩, a4, hz.mono fun j hj => hj.2⟩
  obtain ⟨s1, s2⟩ := (sliceBalance_iff _ _).1 a3.2.2.2.2
  filter_upwards [a3.2.2.2.1 i.1 _ (unitFrac_pos i.2), s1 _ (unitFrac_pos i.2), s2 _ (unitFrac_pos i.2) i.1] with j b1 b2 b3
  exact ⟨b1, b3, (centralBalanced_key _ _ _).mpr b2⟩

end one

theorem fine_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → S12.PrimaryInput} (hf : Measurable f)
    (h : ∀ᵐ ω ∂μ, Fine (f ω)) : ∀ᵐ t ∂μ.map f, Fine t := by
  rw [ae_iff, show {t | ¬ Fine t} = {t | Fine t}ᶜ from rfl, Measure.map_apply₀ hf.aemeasurable (fine_null _).compl]
  exact h

/-- One Borel set of good trees for two random trees. -/
theorem tree_set {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → S12.PrimaryInput} {g : Ω' → S12.PrimaryInput} (hf : Measurable f) (hg : Measurable g) (h : ∀ᵐ ω ∂μ, Fine (f ω))
    (h' : ∀ᵐ ω ∂ν, Fine (g ω)) : ∃ B, MeasurableSet B ∧ (∀ t ∈ B, TreeGood t ∧ Apart t) ∧ (∀ᵐ ω ∂μ, f ω ∈ B) ∧ ∀ᵐ ω ∂ν, g ω ∈ B := by
  obtain ⟨B, hBN, hB, he⟩ := (fine_null (μ.map f + ν.map g)).exists_measurable_subset_ae_eq
  obtain ⟨ex, ey⟩ := ae_add_measure_iff.1 he
  refine ⟨B, hB, fun t ht => ⟨treeGood_of (L := limitOf t) (hBN ht).1, (hBN ht).2⟩, ae_of_ae_map hf.aemeasurable ?_,
    ae_of_ae_map hg.aemeasurable ?_⟩
  · filter_upwards [ex, fine_law hf h] with t a1 a2; exact (iff_of_eq a1).2 a2
  · filter_upwards [ey, fine_law hg h'] with t a1 a2; exact (iff_of_eq a1).2 a2

end CriticalFK.P1819
