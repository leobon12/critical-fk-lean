import CriticalFK.P963Tasks
import CriticalFK.P963Scales
import CriticalFK.P551Plan

/-! P963: the finite chart compiler is jointly Borel in the marked map, its tape and the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P963
open I01 P564

section Run
variable {k : ℕ} (M : ST1.F (ST4.size k))

/-- Caller which enters event number j of a sweep. -/
def runSweep (u : Seeds) (d : PieceData M) (j : ℕ) : Option (Cl (corner M)) :=
  d.1.bind fun c => (d.2.2.2.1[j]?).map fun e => detachedCaller (k := k) (corner M,u) c e

def runTerminal (d : PieceData M) : Option (Cl (corner M)) :=
  d.1.bind fun c => d.2.1.bind fun D => if d.2.2.1 = 0 ∧ c.fresh = true then some c else
    some ⟨D, c.poolKey, c.originalRim, c.eligible.filter (· ∈ D.boundary), 0, false, false⟩

/-- The entry of a task, with the tape u. -/
def runTask (o : Task M) (u : Seeds) : Option (Cl (corner M)) :=
  o.bind fun d => match d.2.1 with
    | 0 => runTerminal M d.1
    | 1 => runSweep M u d.1 d.2.2
    | _ => match d.1.2.2.2.2 with
      | .terminal _ _ => if d.2.2 = 0 then runTerminal M d.1 else none
      | .sweep _ _ _ => (((List.range d.1.2.2.2.1.length).filterMap (runSweep M u d.1)).mergeSort
          (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[d.2.2]?
      | _ => none

/-- The two sign bits of a task. -/
def runSign (o : Task M) (u : Seeds) : Option (Bool × Bool) :=
  o.bind fun d => if d.2.1 = 1 ∨ d.2.2 ≠ 0 then none else match d.1.2.2.2.2 with
    | .terminal _ _ => d.1.1.map fun c => (c.positive,callerDirection (k := k) (corner M,u) c)
    | _ => none

/-- The tape enters a task through the finitely many events of its piece. -/
theorem runTask_measurable (o : Task M) :
    Measurable (β := Option (Cl (corner M))) (runTask M o) := by
  cases o with
  | none => exact (measurable_const : Measurable fun _ : Seeds => (none : Option (Cl (corner M))))
  | some d =>
    obtain ⟨⟨c,D,n,l,q⟩,a,r⟩ := d
    cases c with
    | none =>
      refine measurable_fibres _ (measurable_const : Measurable fun _ : Seeds => ()) ?_
      intro u v _
      rfl
    | some c =>
      have hg : Measurable (β := Fin l.length → Cl (corner M)) fun u : Seeds => fun i =>
          detachedCaller (k := k) (corner M,u) c l[i] :=
        measurable_pi_iff.2 fun i => detachedCaller_measurable (corner M) c l[i]
      refine measurable_fibres _ hg fun u v he => ?_
      have hs : runSweep M u (some c,D,n,l,q) = runSweep M v (some c,D,n,l,q) := by
        funext j
        simp only [runSweep, Option.bind_some]
        by_cases hj : j < l.length
        · rw [List.getElem?_eq_getElem hj]
          exact congrArg some (congrFun he ⟨j,hj⟩)
        · rw [List.getElem?_eq_none (not_lt.1 hj)]
          rfl
      simp only [runTask, Option.bind_some, hs]

theorem runSign_measurable (o : Task M) : Measurable (runSign M o) := by
  rcases o with _ | ⟨⟨_ | c,D,n,l,q⟩,a,r⟩
  · exact measurable_const
  · refine measurable_fibres _ (measurable_const : Measurable fun _ : Seeds => ()) ?_
    intro u v _
    rfl
  · refine measurable_fibres _ (physicalDirection_measurable (corner M) c.disk.outerFlag) ?_
    intro u v he
    cases q <;> simp only [runSign, callerDirection, Option.bind_some, Option.map_some, he]

end Run

/-- With the name of the map. -/
def runCode (d : TaskCode) (u : Seeds) : Option P551.CallerCode :=
  (runTask d.2.1 d.2.2 u).map fun e => ⟨d.1,d.2.1,e⟩

theorem runCode_measurable (d : TaskCode) : Measurable (runCode d) :=
  (measurable_of_countable fun o : Option (Cl (corner d.2.1)) =>
    (o.map fun e => (⟨d.1,d.2.1,e⟩ : P551.CallerCode))).comp (runTask_measurable d.2.1 d.2.2)

theorem sweep_run (x : PalmSample) (p : MosaicPiece x) :
    sweepEntry x p = runSweep x.2.1.1.1 x.2.1.2 (pieceData x p) := by
  funext j
  unfold sweepEntry runSweep pieceData
  dsimp only
  cases mosaicCaller x p.request.address with
  | none => rfl
  | some c => cases p.events[j]? <;> rfl

theorem terminal_run (x : PalmSample) (p : MosaicPiece x) :
    terminalEntry x p = runTerminal x.2.1.1.1 (pieceData x p) := rfl

theorem piece_run (x : PalmSample) (p : MosaicPiece x) (j : ℕ) :
    pieceEntry x p j = runTask x.2.1.1.1 (some (pieceData x p,2,j)) x.2.1.2 := by
  unfold pieceEntry
  rw [sweep_run, terminal_run]
  obtain ⟨q,a,b,z,w,l,i,i'⟩ := p
  cases q <;> rfl

/-- The entry of a chart is the entry of its task. -/
theorem cutEntry_run (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ)
    (x : PalmSample) (m : MosaicMarks) :
    cutEntry c x P m b i = runTask x.2.1.1.1 (cutTask c P b i x m) x.2.1.2 := by
  cases b with
  | none =>
    change nuisanceEntry c x P m i = _
    rw [nuisanceEntry_eq]
    unfold cutTask nuisanceTask
    dsimp only
    split
    · rfl
    cases (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
    | none => rfl
    | some p => exact piece_run x p _
  | some b =>
    unfold cutEntry blockEntry cutTask blockTask
    dsimp only
    split
    · rfl
    split
    · cases (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
      | none => rfl
      | some s =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s with
        | none => rfl
        | some p => exact congrFun (sweep_run x p) _
    · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
      | none => rfl
      | some s =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases (finiteMosaicPieces x P c.key.requests m)[s]? with
        | none => rfl
        | some p => rfl

theorem terminalSign_run (x : PalmSample) (p : MosaicPiece x) (a : ℕ) (ha : a ≠ 1) :
    terminalSign x p = runSign x.2.1.1.1 (some (pieceData x p,a,0)) x.2.1.2 := by
  simp only [runSign, Option.bind_some, ha, ne_eq, not_true_eq_false, or_self, ite_false,
    pieceData, terminalSign]
  cases p.request <;> rfl

theorem cutSign_run (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ)
    (x : PalmSample) (m : MosaicMarks) :
    cutSign c x P m b i = runSign x.2.1.1.1 (cutTask c P b i x m) x.2.1.2 := by
  cases b with
  | none =>
    unfold cutSign cutTask nuisanceTask
    dsimp only
    by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
    · simp only [hg, true_or, ite_true]
      rfl
    by_cases hi : i.unpair.2 = 0
    · simp only [hg, hi, ne_eq, not_true_eq_false, or_self, ite_false]
      cases (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
      | none => rfl
      | some p => exact terminalSign_run x p 2 (by decide)
    · simp only [hg, hi, ne_eq, not_false_eq_true, or_true, ite_true, ite_false]
      cases (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
      | none => rfl
      | some p => simp [runSign, hi]
  | some b =>
    unfold cutSign cutTask blockTask
    dsimp only
    split
    · rfl
    split
    · cases (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
      | none => rfl
      | some s =>
        simp only [Option.bind_some]
        cases pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s with
        | none => rfl
        | some p => simp [runSign]
    · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b x P m) i).2.2.1]? with
      | none => rfl
      | some s =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases (finiteMosaicPieces x P c.key.requests m)[s]? with
        | none => rfl
        | some p => exact terminalSign_run x p 0 (by decide)

theorem entryCode_measurable (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ) :
    Measurable (P551.entryCode c P b i) := by
  have := P564.measurable_varying (B := Option P551.CallerCode)
    (f := fun (z : PalmSample × MosaicMarks) d => runCode d z.1.2.1.2)
    (fun d => (runCode_measurable d).comp (tape_measurable.comp measurable_fst))
    (taskCode_measurable c P b i)
  convert this using 1
  funext z
  unfold P551.entryCode
  rw [cutEntry_run]
  rfl

theorem cutSign_measurable (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ) :
    Measurable (fun z : PalmSample × MosaicMarks => cutSign c z.1 P z.2 b i) := by
  have := P564.measurable_varying (B := Option (Bool × Bool))
    (f := fun (z : PalmSample × MosaicMarks) (d : TaskCode) => runSign d.2.1 d.2.2 z.1.2.1.2)
    (fun d => (runSign_measurable d.2.1 d.2.2).comp (tape_measurable.comp measurable_fst))
    (taskCode_measurable c P b i)
  convert this using 1
  funext z
  exact cutSign_run c P b i z.1 z.2

theorem blockSeeds_measurable (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) :
    Measurable (fun z : PalmSample × MosaicMarks => actualBlockSeeds c b z.1 P z.2) := P564.seeds_measurable c b P

theorem Gap2_of : CriticalFK.P551.Gap2 := fun c P =>
  ⟨P1115.realized_measurable c P, finiteScales_measurable c P,
    fun b => ⟨(measurable_pi_apply b).comp (measurable_fst.comp (rawChartKey_measurable c P)),
      blockSeeds_measurable c P b⟩,
    fun b i => ⟨entryCode_measurable c P b i, cutSign_measurable c P b i⟩⟩

#print axioms Gap2_of
end CriticalFK.P963
