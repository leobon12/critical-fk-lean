import CriticalFK.P1641Hits
import CriticalFK.P1382Tail

/-! P1651: what the exploration clauses read from a finite map at two addresses is a countable reading (`Key`), and
"all sets of a family which depends on the key are small in the placement" is a Borel event of the stage. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1651
open I01 P564 P1641

/-- Caller, first state and trace at the address a, caller at the address b, detached callers at a. -/
abbrev Data {n : ℕ+} (M : ST1.Decorated n) :=
  Option (FanCaller M) × Option (PeelState M) × List (PeelEvent M) × Option (FanCaller M) × List (FanCaller M)

abbrev Rest (c : Cls) := ST1.Flag (ST4.size c.1) × Data c.map
abbrev Key := Σ c : Cls, Rest c

def dataOf (a b : S12.Address) (z : PalmSample) : Data (ST1.representative z.2.1.1.1) :=
  (finiteCaller z a,requestState z a 0,requestTrace z a,finiteCaller z b,
    ((finiteCaller z a).map fun c => (callerTrace z.2.1 c).map (detachedCaller z.2.1 c)).getD [])

def key (a b : S12.Address) (z : PalmSample) : Key := ⟨cls z,z.2.2,dataOf a b z⟩

section
variable {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k))

def firstState (u : Seeds) (c : Cl (corner M)) : PeelState (ST1.representative M) :=
  ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target (k := k) (corner M,u)).getD c.active))⟩

theorem data_marks (a b : S12.Address) (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) :
    dataOf a b (tapeAt M t (m,u)) = dataOf a b (tapeAt M t (ST1.cornerMarks _,u)) := by
  have h1 (a : S12.Address) : finiteCaller (tapeAt M t (m,u)) a = finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) a :=
    P505.finiteCaller_marks m (ST1.cornerMarks _) u t a
  have h2 : callerTrace (tapeAt M t (m,u)).2.1 = callerTrace (tapeAt M t (ST1.cornerMarks _,u)).2.1 :=
    funext fun c => P505.callerTrace_marks m (ST1.cornerMarks _) u c
  have h3 : detachedCaller (tapeAt M t (m,u)).2.1 = detachedCaller (tapeAt M t (ST1.cornerMarks _,u)).2.1 := rfl
  have h4 : requestState (tapeAt M t (m,u)) a 0 = requestState (tapeAt M t (ST1.cornerMarks _,u)) a 0 := by
    unfold requestState
    rw [h1 a]
    rfl
  have h5 : requestTrace (tapeAt M t (m,u)) a = requestTrace (tapeAt M t (ST1.cornerMarks _,u)) a := by
    unfold requestTrace
    rw [h1 a, h2]
  unfold dataOf
  rw [h4, h5, h1 a, h1 b, h2, h3]

theorem data_measurable (a b : S12.Address) :
    Measurable (β := Data (ST1.representative M)) fun u : Seeds => dataOf a b (tapeAt M t (ST1.cornerMarks _,u)) := by
  have h1 (a : S12.Address) : Measurable (β := Option (Cl (corner M))) fun u : Seeds =>
      finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) a :=
    (P505.finiteCaller_measurable (corner M) t a).mono le_rfl le_top
  have h2 : Measurable (β := Option (PeelState (ST1.representative M))) fun u : Seeds =>
      requestState (tapeAt M t (ST1.cornerMarks _,u)) a 0 := by
    have h := measurable_varying (B := Option (PeelState (ST1.representative M)))
      (f := fun (u : Seeds) (o : Option (Cl (corner M))) => o.map (firstState M u)) (fun o => by
        cases o with
        | none => exact measurable_const
        | some c =>
          exact (measurable_of_countable fun q : Option ℕ => (some (⟨c.disk, frameAt c.disk.boundary c.sourceIndex
            (c.disk.boundary.idxOf (q.getD c.active))⟩ : PeelState (ST1.representative M)))).comp
              (target_measurable (corner M) c)) (h1 a)
    convert h using 1
    funext u
    unfold requestState
    cases finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) a <;> rfl
  have h3 : Measurable (β := List (Ev (corner M))) fun u : Seeds =>
      requestTrace (tapeAt M t (ST1.cornerMarks _,u)) a :=
    measurable_varying (B := List (Ev (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
      (o.map (callerTrace (k := k) (corner M,u))).getD []) (fun o => by
        cases o with
        | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Ev (corner M))))
        | some c => exact callerTrace_measurable (corner M) c) (h1 a)
  have h4 (c : Cl (corner M)) (l : List (Ev (corner M))) : Measurable (β := List (Cl (corner M)))
      fun u : Seeds => l.map (detachedCaller (k := k) (corner M,u) c) := by
    induction l with
    | nil => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Cl (corner M))))
    | cons e l ih =>
      exact (measurable_of_countable fun p : Cl (corner M) × List (Cl (corner M)) => p.1 :: p.2).comp
        ((detachedCaller_measurable (corner M) c e).prodMk ih)
  have h5 : Measurable (β := List (Cl (corner M))) fun u : Seeds =>
      ((finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) a).map fun c =>
        (callerTrace (k := k) (corner M,u) c).map (detachedCaller (k := k) (corner M,u) c)).getD [] :=
    measurable_varying (B := List (Cl (corner M))) (f := fun u (o : Option (Cl (corner M))) =>
      (o.map fun c => (callerTrace (k := k) (corner M,u) c).map (detachedCaller (k := k) (corner M,u) c)).getD [])
      (fun o => by
        cases o with
        | none => exact (measurable_const : Measurable fun _ : Seeds => ([] : List (Cl (corner M))))
        | some c => exact measurable_varying (B := List (Cl (corner M))) (h4 c) (callerTrace_measurable (corner M) c))
      (h1 a)
  exact (h1 a).prodMk (h2.prodMk (h3.prodMk ((h1 b).prodMk h5)))
end

/-- Every reader of the key is Borel. -/
theorem key_reader {B : Type} [MeasurableSpace B] (a b : S12.Address) (W : Key → B) :
    Measurable fun z => W (key a b z) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      W ⟨⟨k,q.1⟩,t,dataOf a b (tapeAt q.1 t (ST1.cornerMarks _,q.2))⟩ :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable fun d : Data (ST1.representative M) => W ⟨⟨k,M⟩,t,d⟩).comp (data_measurable M t a b)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact congrArg (fun d : Data (ST1.representative x.1.1) => W ⟨⟨k,x.1.1⟩,t,d⟩) (data_marks x.1.1 t a b x.1.2 x.2)

end CriticalFK.P1651
