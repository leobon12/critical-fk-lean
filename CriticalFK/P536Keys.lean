import CriticalFK.P564KeyBorel
import CriticalFK.I01DefsSlotChart

/-! P536: the list of mark keys is a Borel function of the marked map. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P536
open I01 P564

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)}

theorem find_measurable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A]
    [DiscreteMeasurableSpace A]
    (l : List A) (p : A → Ω → Prop)
    (hp : ∀ a, Measurable (p a)) : Measurable fun u => l.find? (fun a => decide (p a u)) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have := (measurable_of_countable (fun q : Prop × Option A =>
      if q.1 then some a else q.2)).comp ((hp a).prodMk ih)
    convert this using 1
    funext u
    simp only [List.find?_cons, Function.comp_apply]
    by_cases h : p a u <;> simp [h]

theorem poolBirth_measurable (a : S12.Address) :
    Measurable fun u : Seeds => poolBirth (tapeAt M t (ST1.cornerMarks _,u)) a := by
  have hc := mosaicCaller_measurable (corner M) t
  have := measurable_varying (B := S12.Address)
    (f := fun (u : Seeds) (o : Option (Cl (corner M))) => match o with
      | none => a
      | some c => a.take (((List.range (a.length+1)).find? fun j =>
          ((mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) (a.take j)).map
            (fun d => d.poolKey = c.poolKey)).getD false).getD a.length))
    (fun o => by
      cases o with
      | none => exact measurable_const
      | some c =>
        refine (measurable_of_countable (fun j : Option ℕ => a.take (j.getD a.length))).comp
          (find_measurable _ _ fun j => ?_)
        exact (measurable_of_countable (fun o : Option (Cl (corner M)) =>
          (o.map (fun d => d.poolKey = c.poolKey)).getD false)).comp (hc (a.take j)))
    (hc a)
  convert this using 1
  funext u
  unfold poolBirth
  cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) a <;> rfl

theorem poolIndex_measurable (a : S12.Address) :
    Measurable fun u : Seeds => targetPoolIndex (tapeAt M t (ST1.cornerMarks _,u)) a := by
  have := measurable_varying (B := Option ℕ)
    (f := fun (u : Seeds) (o : Option (Cl (corner M))) => match o with
      | none => none
      | some c => if h : ∃ j, ∃ s, c.targetAt (k := k) (corner M,u) j = some s ∧
          s ∈ c.eligible ∧ s ≠ c.active then some (Nat.find h) else none)
    (fun o => by
      cases o with
      | none => exact measurable_const
      | some c =>
        have h1 := firstNat_measurable (fun (u : Seeds) j => ∃ s,
          c.targetAt (k := k) (corner M,u) j = some s ∧ s ∈ c.eligible ∧ s ≠ c.active) fun j =>
            (targetAt_measurable (corner M) c j)
              (MeasurableSet.of_discrete (s := {v | ∃ s, v = some s ∧ s ∈ c.eligible ∧ s ≠ c.active}))
        dsimp only
        convert h1)
    (mosaicCaller_measurable (corner M) t a)
  convert this using 1
  funext u
  unfold targetPoolIndex
  cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) a <;> rfl

theorem flatMap_measurable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace (List B)]
    [Countable (List B)] [DiscreteMeasurableSpace (List B)] (l : List A) (f : A → Ω → List B)
    (hf : ∀ a, Measurable (f a)) : Measurable fun u => l.flatMap (fun a => f a u) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_of_countable (fun q : List B × List B => q.1 ++ q.2)).comp ((hf a).prodMk ih)

theorem callerKeys_measurable (a : S12.Address) :
    Measurable fun u : Seeds => callerMarkKeys (tapeAt M t (ST1.cornerMarks _,u)) a :=
  (measurable_of_countable (fun q : S12.Address × Option ℕ =>
    ((q.1,0) :: (q.2.map (fun j => (q.1,j+1))).toList : List BirthMark))).comp
      ((poolBirth_measurable a).prodMk (poolIndex_measurable a))

theorem chartKeys_tape (h : ℕ) :
    Measurable fun u : Seeds => chartMarkKeys (tapeAt M t (ST1.cornerMarks _,u)) h := by
  refine (measurable_of_countable (List.dedup : List BirthMark → List BirthMark)).comp
    (flatMap_measurable _ _ fun q => ?_)
  split
  · exact measurable_const
  · exact measurable_const
  · exact callerKeys_measurable _

/-- The area marks are not read. -/
theorem callerKeys_marks (w : Tape M) (a : S12.Address) :
    callerMarkKeys (tapeAt M t w) a = callerMarkKeys (tapeAt M t (ST1.cornerMarks _,w.2)) a := by
  have hf := mosaicCaller_marks (t := t) w (ST1.cornerMarks _,w.2) rfl
  have h1 : poolBirth (tapeAt M t w) a = poolBirth (tapeAt M t (ST1.cornerMarks _,w.2)) a := by
    unfold poolBirth
    simp only [hf]
    cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,w.2)) a <;> rfl
  have h2 : targetPoolIndex (tapeAt M t w) a =
      targetPoolIndex (tapeAt M t (ST1.cornerMarks _,w.2)) a := by
    unfold targetPoolIndex
    rw [hf]
    cases mosaicCaller (tapeAt M t (ST1.cornerMarks _,w.2)) a <;> rfl
  unfold callerMarkKeys
  rw [h1, h2]

theorem chartKeys_marks (w : Tape M) (h : ℕ) :
    chartMarkKeys (tapeAt M t w) h = chartMarkKeys (tapeAt M t (ST1.cornerMarks _,w.2)) h := by
  unfold chartMarkKeys
  simp only [callerKeys_marks w]

theorem chartKeys_measurable (h : ℕ) : Measurable fun x : PalmSample => chartMarkKeys x h := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      chartMarkKeys (tapeAt q.1 t (ST1.cornerMarks _,q.2)) h :=
    measurable_from_prod_countable_right fun M => chartKeys_tape (M := M) (t := t) h
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact chartKeys_marks (M := x.1.1) (t := t) (x.1.2,x.2) h

end CriticalFK.P536
