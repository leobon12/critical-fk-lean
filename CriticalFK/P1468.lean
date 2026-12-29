import CriticalFK.P1468Law
import CriticalFK.P1819Kind

/-! P1468: `P599.Gap1`. One Borel function of tree and marks is the limit of the finite axes, for all extractions of one kind.
For each list P of scales `P1819.reader` gives a Borel function; it is right on the set `Reached` of all (tree, marks) which belong to a good
sequence of maps at the scales P. Two of them agree where both sets meet (`P1819.limit_unique`), so they are glued to one Borel
function up to null sets of the one law of (tree, marks). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1468
open S08 I01 P1153 P1159 P1651 P1160 P599 P1819

section one
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {p : PrimaryData Ω}

/-- What holds at almost every sample, for both kinds, without a sphere (`P1819.kind_ae`). -/
theorem kind_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarked κ p) :
    P964.Ext p ∧ (∀ᵐ ω ∂p.law, Fine (p.limit ω).tree) ∧ ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ico (0:ℝ) 1 := by
  have key : (∀ᵐ ω ∂p.law, ∀ A, Nice (val (p.limit ω) A)) ∧ P964.Ext p ∧
      ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
    cases κ with
    | free =>
      have X := P964.ext_raw h1 h3 hp
      refine ⟨raw_has fanHas_nice nice_null h1 h3 hp, X, P1513.seeds_ae X.finite fun j => ?_⟩
      rw [(hp.1.2.1 j).2.2]
      exact P562.pairLaw_tape_ac _
    | unit n =>
      have X := P964.ext_exact h1 h3 hp.1
      refine ⟨exact_has fanHas_nice nice_null h1 h3 hp.1, X, P1513.seeds_ae X.finite fun j => ?_⟩
      rw [(hp.1.2.2.1 j).2]
      exact ((P1164.exact_ac_pair (n j) (X.pos j)).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)
  obtain ⟨k1, X, k2⟩ := key
  refine ⟨X, ?_, k2.mono fun ω h j q => Ioo_subset_Ico_self (h j q)⟩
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
def dataAt (p : PrimaryData Ω) (z : Ω × MosaicMarks) : Data := (fun j => p.finite j z.1, (p.limit z.1).tree, z.2)

/-- `P1819.sound_ae` without a sphere. -/
theorem sound_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarked κ p) (c : FiniteChartCode)
    {B : Set S12.PrimaryInput} (hB : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B) (bound : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, z ∈ stableChartEvent p c bound → Sound c B p.scale (dataAt p z) := by
  obtain ⟨X, -, k⟩ := kind_ae h1 h3 hp
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨-, mt, l1⟩ := marked_tree hp
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂p.law, q ω) → ∀ᵐ z ∂p.law.prod mosaicMarkLaw, q z.1 :=
    fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [up hB, up l1, up X.mesh, up k, quiet_ae mt.aemeasurable] with z a1 a2 a3 a4 a5 hz
  refine ⟨a1, a5, fun a => (a2 a).2.2.2, fun i => ?_, fun j => ⟨p.placement z.1 j⟩, a4, hz.mono fun j hj => hj.2⟩
  obtain ⟨s1, s2⟩ := (sliceBalance_iff _ _).1 a3.2.2.2.2
  filter_upwards [a3.2.2.2.1 i.1 _ (unitFrac_pos i.2), s1 _ (unitFrac_pos i.2), s2 _ (unitFrac_pos i.2) i.1] with j b1 b2 b3
  exact ⟨b1, b3, (centralBalanced_key _ _ _).mpr b2⟩

end one

/-- Tree and marks which belong to a good sequence of maps at the scales P. -/
def Reached (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) : Set (S12.PrimaryInput × MosaicMarks) :=
  {v | ∃ x : ℕ → PalmSample, Sound c B P (x, v)}

theorem reached_null (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ)
    (μ : Measure (S12.PrimaryInput × MosaicMarks)) [SFinite μ] : NullMeasurableSet (Reached c B P) μ :=
  MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (E := {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) | Sound c B P (w.2, w.1)})
    (measurableSet_setOfPred.2 ((sound_measurable c hB P).comp (measurable_snd.prodMk measurable_fst)))

/-- One Borel set of good trees for one law. -/
theorem good_set (ν : Measure S12.PrimaryInput) [IsFiniteMeasure ν] : ∃ B, MeasurableSet B ∧ (∀ t ∈ B, TreeGood t ∧ Apart t) ∧
    ((∀ᵐ t ∂ν, Fine t) → ∀ᵐ t ∂ν, t ∈ B) := by
  obtain ⟨B, hBN, hB, he⟩ := (fine_null ν).exists_measurable_subset_ae_eq
  refine ⟨B, hB, fun t ht => ⟨treeGood_of (L := limitOf t) (hBN ht).1, (hBN ht).2⟩, fun h => ?_⟩
  filter_upwards [he, h] with t a1 a2 using (iff_of_eq a1).2 a2

/-- **`P599.Gap1`: the axes converge to one Borel function of tree and marks, the same for all extractions of one kind.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P599.Gap1 := by
  intro κ c _
  obtain ⟨ν, _, hν⟩ := tree_law h1 h3 κ
  obtain ⟨B, hB, hg, hBν⟩ := good_set ν
  have := P599.Cut.markLaw_sfinite
  let I := {P : ℕ → ℝ // Tendsto P atTop atTop}
  have : Nonempty I := ⟨⟨fun j => (j : ℝ), tendsto_natCast_atTop_atTop⟩⟩
  have : Nonempty ChartScales := ⟨(fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 [])⟩
  choose f mf hf using fun P : I => reader c (Q := fun _ => P.1) (fun _ => P.2) hB hg
  obtain ⟨A, hA, hAf⟩ := glue (ν.prod mosaicMarkLaw) (fun P : I => Reached c B P.1) (fun μ _ P => reached_null c hB P.1 μ) mf
    (by
      rintro P P' v ⟨x, hx⟩ ⟨x', hx'⟩
      exact limit_unique (Sound.track (q := (x, v)) hg P.2 hx) (Sound.track (q := (x', v)) hg P'.2 hx') (hf P true (x, v) hx)
        (hf P' true (x', v) hx'))
  refine ⟨A, hA, fun Ω _ p hp => ?_⟩
  obtain ⟨X, k1, -⟩ := kind_ae h1 h3 hp
  have := X.prob
  have hl := hν Ω p hp
  have bt : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B := by
    refine ae_of_ae_map X.tree.aemeasurable ?_
    rw [hl]
    refine hBν ?_
    rw [← hl]
    exact fine_law X.tree k1
  have hA' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ Reached c B p.scale →
      A ((p.limit z.1).tree, z.2) = f ⟨p.scale, X.scale⟩ ((p.limit z.1).tree, z.2) := by
    have h := hAf ⟨p.scale, X.scale⟩
    have q : MeasurePreserving (fun z : Ω × MosaicMarks => ((p.limit z.1).tree, z.2)) (p.law.prod mosaicMarkLaw) (ν.prod mosaicMarkLaw) :=
      MeasurePreserving.prod ⟨X.tree, hl⟩ (MeasurePreserving.id _)
    exact q.quasiMeasurePreserving.ae h
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent p c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable p c bound j (X.finite j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [sound_ae h1 h3 hp c bt bound, hA'] with z a1 a2 hz
  have s := a1 hz
  rw [a2 ⟨_, s⟩]
  exact hf ⟨p.scale, X.scale⟩ true (dataAt p z) s

end CriticalFK.P1468
#print axioms CriticalFK.P1468.Gap1_of
