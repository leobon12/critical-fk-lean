import CriticalFK.P1821
import CriticalFK.P1468Law
import CriticalFK.P1159
import CriticalFK.P599Plan

/-! P1470: **`P599.Gap3`**. The finite chart event is constant from some size on, and one Borel set of trees and marks gives its value
for all extractions of one kind. By P1821 a chart is stable at a good sample exactly when SOME maps with any list of scales and with the
same limit tree have it as stable chart (`P1821.Reach`). All extractions of one kind have one law of the limit tree (`P1468.tree_law`), and for this law
countably many lists of scales are enough (`P1468.exhaust`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1470
open I01 P965 P1821

variable {Ω : Type} [MeasurableSpace Ω]

theorem parts {κ : SurfaceKind} {p : PrimaryData Ω} (hp : P599.IsMarked κ p) : Extraction p ∧ HasMosaicLimits p := by
  cases κ with
  | free => exact ⟨.inl hp.1, hp.2⟩
  | unit n => exact ⟨.inr ⟨n, hp.1⟩, hp.2⟩

theorem good_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {p : PrimaryData Ω}
    (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, P1159.TreeGood (p.limit ω).tree := by
  cases κ with
  | free => exact (P1159.raw_has P1159.fanHas_nice P1159.nice_null h1 h3 hp).mono fun _ h => P1159.treeGood_of h
  | unit n => exact (P1159.exact_has P1159.fanHas_nice P1159.nice_null h1 h3 hp.1).mono fun _ h => P1159.treeGood_of h

/-- At a good sample the code is the given one from some size on, or it is another one from some size on. -/
theorem settled {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} (C : Core p ω c.key.requests m) :
    (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) ∨ ∀ᶠ j in atTop, ¬ c.Realized (p.finite j ω) (p.scale j) m := by
  by_cases hA : ∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) c.key.requests m
  · have hB := C.admissible hA
    obtain ⟨d, hd⟩ := C.code hB c.groups
    by_cases h : d = c
    · subst h
      exact .inl (by filter_upwards [hB, hd] with j r1 r2 using ⟨r1, r2⟩)
    · exact .inr (hd.mono fun j hj hr => h (hj.symm.trans hr.2))
  · exact .inr ((not_frequently.1 hA).mono fun j hj hr => hj hr.1)

/-- Lists of scales. -/
abbrev Scales := {Q : ℕ → ℝ // (∀ j, 0 < Q j) ∧ Tendsto Q atTop atTop}

instance : Nonempty Scales :=
  ⟨⟨fun j => (j : ℝ) + 1, fun j => by positivity, tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop⟩⟩

/-- **`P599.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P599.Gap3 := by
  intro κ c _ bound
  obtain ⟨ν, hν, hl⟩ := P1468.tree_law h1 h3 κ
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let μ : Measure (S12.PrimaryInput × MosaicMarks) := ν.prod mosaicMarkLaw
  obtain ⟨ρ, hρ, hμρ, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have hR : ∀ Q : Scales, NullMeasurableSet (Reach Q.1 c) ρ := fun Q => reach_null Q.2.1 c ρ
  obtain ⟨s, hs⟩ := P1468.exhaust ρ (fun Q : Scales => Reach Q.1 c) hR
  obtain ⟨S, -, mS, eS⟩ := (NullMeasurableSet.iUnion fun n => hR (s n)).exists_measurable_superset_ae_eq
  refine ⟨S ∩ {v | boundedChartMarks c bound v.2},
    mS.inter (measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)), fun Ω _ p hp => ?_⟩
  obtain ⟨ep, mp⟩ := parts hp
  have X := ext_of h1 h3 ep mp
  have := X.prob
  let V : Ω × MosaicMarks → S12.PrimaryInput × MosaicMarks := fun z => ((p.limit z.1).tree, z.2)
  have mV : Measurable V := (X.tree.comp measurable_fst).prodMk measurable_snd
  have lV : (p.law.prod mosaicMarkLaw).map V = μ := by
    change _ = ν.prod mosaicMarkLaw
    rw [← hl Ω p hp]
    have := Measure.map_prod_map p.law mosaicMarkLaw X.tree measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  let q : Scales := ⟨p.scale, X.pos, X.scale⟩
  have a : ∀ᵐ v ∂μ, (v ∈ S ↔ v ∈ ⋃ n, Reach (s n).1 c) ∧ v ∉ Reach p.scale c \ ⋃ n, Reach (s n).1 c :=
    hμρ.ae_le ((eS.mono fun v hv => iff_of_eq hv).and (measure_eq_zero_iff_ae_notMem.1 (hs q)))
  rw [← lV] at a
  filter_upwards [ae_of_ae_map mV.aemeasurable a, core_ae h1 h3 ep mp c.key.requests,
    Measure.quasiMeasurePreserving_fst.ae (good_ae h1 h3 hp)] with z ⟨b1, b2⟩ C ht
  have back : V z ∈ S → ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := fun h => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (b1.1 h)
    obtain ⟨b, hb⟩ := mem_iUnion.1 (event_of_reach C ht (s n).2.2 hn)
    exact Eventually.mono hb fun j hj => hj.2
  rcases settled C with h | h
  · refine h.mono fun j hj => ⟨fun hz => ⟨b1.2 (by_contra fun hn => b2 ⟨?_, hn⟩), hz.1⟩, fun hz => ⟨hz.2, hj⟩⟩
    exact reach_of_event C (mem_iUnion.2 ⟨bound, h.mono fun j hj => ⟨hz.1, hj⟩⟩)
  · refine h.mono fun j hj => ⟨fun hz => absurd hz.2 hj, fun hz => ?_⟩
    obtain ⟨i, r1, r2⟩ := ((back hz.1).and h).exists
    exact absurd r1 r2

end CriticalFK.P1470
#print axioms CriticalFK.P1470.Gap3_of
