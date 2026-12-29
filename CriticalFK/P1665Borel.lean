import CriticalFK.P967Cut
import CriticalFK.P967Disks
import CriticalFK.P1115

/-! P1665: the exceptional sets of `P967.CutAddresses` are Borel. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1665
open I01

/-- The same pieces without groups: every piece is then a nuisance piece. -/
def loose (c : FiniteChartCode) : FiniteChartCode := { c with groups := [] }

/-- The task of the piece number `l` is a terminal which stops after a step. -/
def LateTask (t : P963.TaskCode) : Prop :=
  ∃ d, t.2.2 = some d ∧ (∃ a s, d.1.2.2.2.2 = .terminal a s) ∧ d.1.2.2.1 ≠ 0

theorem loose_task (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (l : ℕ) :
    P963.cutTask (loose c) P none (Nat.pair l 0) x m =
      ((finiteMosaicPieces x P c.key.requests m)[l]?).map fun p => (P963.pieceData x p, 2, 0) := by
  simp [P963.cutTask, P963.nuisanceTask, loose]

theorem loose_entry (c : FiniteChartCode) {x : PalmSample} {P : ℝ} {m : MosaicMarks} {l : ℕ} {p : MosaicPiece x}
    (h : (finiteMosaicPieces x P c.key.requests m)[l]? = some p) (ht : ∃ a t, p.request = .terminal a t) :
    cutEntry (loose c) x P m none (Nat.pair l 0) = terminalEntry x p := by
  obtain ⟨a, t, ht⟩ := ht
  change nuisanceEntry (loose c) x P m (Nat.pair l 0) = _
  rw [P564.nuisanceEntry_eq]
  simp [loose, h, P564.pieceEntry, ht]

theorem stopped_iff (c : FiniteChartCode) (P : ℝ) (o : Option (Fin c.blocks)) (i : ℕ) (z : PalmSample × MosaicMarks) :
    P967.Stopped c z.1 P z.2 o i ↔ ∃ l : ℕ, LateTask (P963.taskCode (loose c) P none (Nat.pair l 0) z) ∧
      P551.entryCode c P o i z = P551.entryCode (loose c) P none (Nat.pair l 0) z := by
  have code : ∀ a b : Option (FanCaller (ST1.representative z.1.2.1.1.1)),
      a.map (fun d => (⟨z.1.1, z.1.2.1.1.1, d⟩ : P551.CallerCode)) = b.map (fun d => ⟨z.1.1, z.1.2.1.1.1, d⟩) ↔ a = b :=
    fun a b => ⟨fun h => Option.map_injective (fun d e h => by simpa using h) h, fun h => h ▸ rfl⟩
  constructor
  · rintro ⟨p, hp, ht, h0, he⟩
    obtain ⟨l, hl⟩ := List.getElem?_of_mem hp
    refine ⟨l, ⟨(P963.pieceData z.1 p, 2, 0), ?_, ht, h0⟩, (code _ _).2 (he.trans (loose_entry c hl ht).symm)⟩
    change P963.cutTask (loose c) P none (Nat.pair l 0) z.1 z.2 = _
    rw [loose_task, hl]; rfl
  · rintro ⟨l, ⟨d, hd, ht, h0⟩, he⟩
    change P963.cutTask (loose c) P none (Nat.pair l 0) z.1 z.2 = _ at hd
    rw [loose_task] at hd
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hd
    exact ⟨p, List.mem_of_getElem? hp, ht, h0, ((code _ _).1 he).trans (loose_entry c hp ht)⟩

theorem stopped_measurable (c : FiniteChartCode) (P : ℝ) (o : Option (Fin c.blocks)) (i : ℕ) :
    MeasurableSet {z : PalmSample × MosaicMarks | P967.Stopped c z.1 P z.2 o i} := by
  have h : {z : PalmSample × MosaicMarks | P967.Stopped c z.1 P z.2 o i} = ⋃ l : ℕ,
      P963.taskCode (loose c) P none (Nat.pair l 0) ⁻¹' {t | LateTask t} ∩
        {z | P551.entryCode c P o i z = P551.entryCode (loose c) P none (Nat.pair l 0) z} := by
    ext z
    simpa using stopped_iff c P o i z
  rw [h]
  refine MeasurableSet.iUnion fun l => ((P963.taskCode_measurable _ _ _ _) (MeasurableSet.of_discrete)).inter ?_
  exact measurableSet_eq_fun (P963.entryCode_measurable _ _ _ _) (P963.entryCode_measurable _ _ _ _)

/-- The exceptional set of `P967.CutAddresses` inside of the chart event. -/
def Bad {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks))
    (i : ℕ) (a : S12.Address) (F : Finset S12.Address) (j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j z.1) (p.scale j) z.2 o i) ∧
    P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ P967.restPath ∧
    ∀ b ∈ F, P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ P967.nodePath
      (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)} ∩ finiteChartEvent p c bound j

theorem bad_measurable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p)
    (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) (F : Finset S12.Address)
    (j : ℕ) : MeasurableSet (Bad p c bound o i a F j) := by
  have hs := P551.stageMarks_measurable p hp j
  have hcut : Measurable fun z : Ω × MosaicMarks => P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a :=
    P967.nodePath_continuous.measurable.comp ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply o).comp (P551.finiteCutAt_measurable P967.cut_borel p hp c j).snd.snd)))
  have hnode : ∀ b, Measurable fun z : Ω × MosaicMarks => P967.nodePath
      (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b) := fun b =>
    P967.nodePath_continuous.measurable.comp ((measurable_pi_apply b).comp
      (P551.finitePrimaryAt_measurable P505.FiniteFanRealization_of p hp j))
  refine MeasurableSet.inter ?_ (P1115.event_measurable p c bound j (hp.1.2.1 j).2.1)
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (MeasurableSet.const _).union (hs (stopped_measurable c (p.scale j) o i)).compl
  · exact (measurableSet_eq_fun hcut measurable_const).compl
  · have : {z : Ω × MosaicMarks | ∀ b ∈ F, P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ P967.nodePath
      (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)} = ⋂ b ∈ F,
        {z | P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a = P967.nodePath
          (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)}ᶜ := by
      ext z; simp
    exact (congrArg MeasurableSet this).mpr
      (Finset.measurableSet_biInter F fun b _ => (measurableSet_eq_fun hcut (hnode b)).compl)

end CriticalFK.P1665
