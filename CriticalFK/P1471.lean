import CriticalFK.P1471Read
import CriticalFK.P1691

/-! P1471: `P599.Gap4`. The places of the callers below the entries of a block are one Borel function of tree, places and marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open I01 S08 P1153 P1159 P1819
open P599 (IsMarked SharedPlaces)
open P591 (placesOf)

section one
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {p : PrimaryData Ω}

theorem kind_of (hp : IsMarked κ p) : P560.Kind p := by
  cases κ with
  | free => exact .inl hp
  | unit n => exact .inr ⟨n, hp.1⟩

/-- Almost every sample is a `Spot`. -/
theorem spot_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarked κ p) : ∀ᵐ ω ∂p.law, Spot p ω := by
  have key : S12.L7_2_mesh_exact (primaryExperiment p) ∧ PrimaryCellComparison p ∧ ExplorationMesh p ∧ PrimaryRequests p := by
    cases κ with
    | free => obtain ⟨-, -, -, -, a, -, b, -, c, -, d, -⟩ := hp.1; exact ⟨a, b, c, d⟩
    | unit n => obtain ⟨-, -, -, -, -, a, -, b, -, c, -, d, -⟩ := hp.1; exact ⟨a, b, c, d⟩
  obtain ⟨hm, hc, he, hr⟩ := key
  filter_upwards [P1692.base_ae (kind_of hp) h1 h3, hm, hc, he, hr] with ω q1 q2 q3 q4 q5
  refine ⟨⟨q1.1, q1.2, fun ε hε => q3.2 ε hε, q4.1, q4.2.1, q5⟩, fun ε hε => ?_, q3.1⟩
  obtain ⟨A, hA⟩ := q2 ε hε
  exact ⟨A, fun a h1 h2 => hA a ⟨h1, h2⟩⟩

/-- Almost every sample of a stable chart gives a rope. -/
theorem knots_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarked κ p) (c : FiniteChartCode)
    {B : Set S12.PrimaryInput} (hB : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B) (bound : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, z ∈ stableChartEvent p c bound → Knots c B p.scale (P1468.dataAt p z) := by
  obtain ⟨hpr, mt, -, -, -, -, hw⟩ := (kind_of hp).basic
  have := P599.Cut.markLaw_sfinite
  filter_upwards [P1468.sound_ae h1 h3 hp c hB bound, Measure.quasiMeasurePreserving_fst.ae hw,
    P1160.quiet_ae mt ((P1692.base_ae (kind_of hp) h1 h3).mono fun ω h => h.2)] with z a1 a2 a3 hz
  exact ⟨⟨a1 hz, a2⟩, a3⟩

end one

/-- One Borel set of good trees for one law of extractions. -/
theorem trees (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (κ : SurfaceKind) :
    ∃ (ν : Measure S12.PrimaryInput) (B : Set S12.PrimaryInput), IsFiniteMeasure ν ∧ MeasurableSet B ∧ (∀ t ∈ B, P560.Fine t ∧ Apart t) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        p.law.map (fun ω => (p.limit ω).tree) = ν ∧ ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B := by
  obtain ⟨ν, i1, hν⟩ := P1468.tree_law h1 h3 κ
  by_cases hex : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (p : PrimaryData Ω), IsMarked κ p
  swap
  · exact ⟨ν, ∅, i1, .empty, fun t h => h.elim, fun Ω _ p hp => absurd ⟨Ω, _, p, hp⟩ hex⟩
  obtain ⟨Ω₀, i₀, p₀, hp₀⟩ := hex
  obtain ⟨D, mD, hD, dD⟩ := (kind_of hp₀).fine h1 h3 (P1691.Gap2_of h1 h3)
  have mt₀ := (kind_of hp₀).basic.2.1
  have hDν : ∀ᵐ t ∂ν, t ∈ D ∩ {t | Apart t} := by
    rw [← hν Ω₀ p₀ hp₀]
    refine (ae_map_iff mt₀.aemeasurable (mD.inter apart_measurable)).2 ?_
    filter_upwards [dD, (P1468.kind_ae h1 h3 hp₀).2.1] with ω a1 a2 using ⟨a1, a2.2⟩
  refine ⟨ν, D ∩ {t | Apart t}, i1, mD.inter apart_measurable, fun t h => ⟨hD t h.1, h.2⟩, fun Ω _ p hp => ⟨hν Ω p hp, ?_⟩⟩
  refine ae_of_ae_map (kind_of hp).basic.2.1.aemeasurable ?_
  rw [hν Ω p hp]
  exact hDν

/-- The reader: the places of what the addresses e with A e leave. -/
def reader (A : S12.Address → S12.PrimaryInput × MosaicMarks → Bool) (v : SurfaceInput × MosaicMarks) (i : ℕ) : Bool :=
  decide (∃ l, closure (ballUnion l) ⊆ ballUnion i ∧ ∀ n : ℕ, ∃ e : S12.Address, n ≤ Encodable.encode e ∧ A e (v.1.1, v.2) = true ∧
    (P1587.fill (v.1.2.2 e) ∩ ballUnion l).Nonempty)

theorem reader_measurable {A : S12.Address → S12.PrimaryInput × MosaicMarks → Bool} (hA : ∀ e, Measurable (A e)) : Measurable (reader A) := by
  refine measurable_pi_iff.2 fun i => (measurable_of_countable fun q : Prop => decide q).comp ?_
  refine Measurable.exists fun l => measurable_const.and (Measurable.forall fun n => Measurable.exists fun e => measurable_const.and (Measurable.and ?_ ?_))
  · have h : Measurable fun v : SurfaceInput × MosaicMarks => A e (v.1.1, v.2) := (hA e).comp (measurable_fst.fst.prodMk measurable_snd)
    exact measurableSet_setOfPred.1 (h (measurableSet_singleton true))
  · have h : Measurable fun v : SurfaceInput × MosaicMarks => v.1.2.2 e := (measurable_pi_apply e).comp measurable_fst.snd.snd
    exact measurableSet_setOfPred.1 (h (P1587.fill_measurable l))

/-- The reader gives the places of `late`. -/
theorem reader_late {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (z : Ω × MosaicMarks) {c : FiniteChartCode} (b : Fin c.blocks) (i : ℕ)
    (a : S12.Address) {A : S12.Address → S12.PrimaryInput × MosaicMarks → Bool}
    (h : ∀ e, Late c b i a x.primary z.1 z.2 e ↔ A e ((x.primary.limit z.1).tree, z.2) = true) :
    placesOf (late c b i a x.primary z.1 z.2) = reader A (markedInput x z) := by
  funext r
  have h0 (e : S12.Address) : closure ((x.primary.limit z.1).cell e) = P1587.fill ((surfaceInput x z.1).2.2 e) :=
    (P1587.placed_closure x z.1 e).symm
  have h1 : late c b i a x.primary z.1 z.2 = ⋂ n : ℕ, closure (⋃ e ∈ {e : {e // Late c b i a x.primary z.1 z.2 e} | n ≤ Encodable.encode e.1},
      closure ((x.primary.limit z.1).cell e.1)) := by
    unfold late
    refine iInter_congr fun n => congrArg closure ?_
    ext y
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, Subtype.exists]
    exact exists_congr fun e => by tauto
  unfold P591.placesOf reader
  refine decide_eq_decide.2 ?_
  rw [h1, P1587.late_iff (fun e : {e // Late c b i a x.primary z.1 z.2 e} => Encodable.encode e.1)]
  refine exists_congr fun l => and_congr_right fun _ => forall_congr' fun n => ?_
  constructor
  · rintro ⟨⟨e, he⟩, hn, hy⟩
    exact ⟨e, hn, (h e).1 he, by rw [h0] at hy; exact hy⟩
  · rintro ⟨e, hn, he, hy⟩
    exact ⟨⟨e, (h e).2 he⟩, hn, by rw [h0]; exact hy⟩

/-- **`P599.Gap4`: the places of the callers below the entries of a block are read from tree, places and marks.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P599.Gap4 := by
  intro κ c _ b i a
  obtain ⟨ν, B, _, mB, hB, hν⟩ := trees h1 h3 κ
  have := P599.Cut.markLaw_sfinite
  choose A mA hA using fun e => all_reader c mB hB (ν.prod mosaicMarkLaw) b i a e
  refine ⟨reader A, reader_measurable mA, fun Ω _ x hx => ?_⟩
  have hp := P599.marked_of_surface κ x hx
  obtain ⟨hpr, mt, hP, mf, -⟩ := (kind_of hp).basic
  obtain ⟨hl, bt⟩ := hν Ω x.primary hp
  have hA' : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, ∀ e (y : ℕ → PalmSample), Knots c B x.primary.scale (y, ((x.primary.limit z.1).tree, z.2)) →
      ((∀ᶠ j in atTop, P1822.Under c b i a (y j) (x.primary.scale j) z.2 e) ↔ A e ((x.primary.limit z.1).tree, z.2) = true) := by
    have q : MeasurePreserving (fun z : Ω × MosaicMarks => ((x.primary.limit z.1).tree, z.2)) (x.primary.law.prod mosaicMarkLaw)
        (ν.prod mosaicMarkLaw) := MeasurePreserving.prod ⟨mt, hl⟩ (MeasurePreserving.id _)
    exact ae_all_iff.2 fun e => q.quasiMeasurePreserving.ae (hA e x.primary.scale hP)
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (mf j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [knots_ae h1 h3 hp c bt bound, hA', Measure.quasiMeasurePreserving_fst.ae (spot_ae h1 h3 hp)] with z a1 a2 a3 hz
  have K := a1 hz
  have R := Knots.rope hB hP K
  exact (congrArg placesOf (cell_limit a3 R b i a)).trans (reader_late x z b i a fun e => a2 e _ K)

end CriticalFK.P1471
#print axioms CriticalFK.P1471.Gap4_of
#check (CriticalFK.P1471.Gap4_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P599.Gap4)
