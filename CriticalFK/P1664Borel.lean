import CriticalFK.P1664Defs
import CriticalFK.P564DiskCode

/-! P1664: the disk at a spot is a Borel function of the marked map (with values in a countable set). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1664
open I01 S48 P564
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

section fixed
variable {k : ℕ} (y : ST1.Sample (ST4.size k))

theorem walk_measurable (fs : List Rule) (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := Option (FanCaller (ST1.representative y.1)))
      (fun u : Seeds => walk (k := k) (y,u) c fs) := by
  induction fs generalizing c with
  | nil =>
    simp only [walk]
    exact (measurable_const : Measurable fun _ : Seeds => (some c : Option (FanCaller (ST1.representative y.1))))
  | cons f fs ih =>
    let g : List (PeelEvent (ST1.representative y.1)) → Option (PeelEvent (ST1.representative y.1)) :=
      fun tr => (f (tr.map (·.step))).bind fun i => tr[i]?
    have h1 := (measurable_of_countable g).comp (callerTrace_measurable y c)
    have he : ∀ u : Seeds, walk (k := k) (y,u) c (f :: fs) =
        (g (callerTrace (k := k) (y,u) c)).bind fun e =>
          walk (k := k) (y,u) (detachedCaller (k := k) (y,u) c e) fs := by
      intro u
      simp only [walk, g, Option.bind_assoc]
      rfl
    simp only [he]
    refine measurable_varying (B := Option (FanCaller (ST1.representative y.1)))
      (f := fun (u : Seeds) (o : Option (PeelEvent (ST1.representative y.1))) =>
        o.bind fun e => walk (k := k) (y,u) (detachedCaller (k := k) (y,u) c e) fs) (fun o => ?_) h1
    cases o with
    | none => exact (measurable_const : Measurable fun _ : Seeds => (none : Option (FanCaller (ST1.representative y.1))))
    | some e =>
      exact measurable_varying (B := Option (FanCaller (ST1.representative y.1)))
        (f := fun (u : Seeds) (d : FanCaller (ST1.representative y.1)) => walk (k := k) (y,u) d fs)
        ih (detachedCaller_measurable y c e)

instance diskSpace {n : ℕ+} (M : ST1.Decorated n) : MeasurableSpace (EmbeddedDisk M) := ⊤
instance {n : ℕ+} (M : ST1.Decorated n) : DiscreteMeasurableSpace (EmbeddedDisk M) := ⟨fun _ => trivial⟩

theorem spotAt_measurable (s : Spot) (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := Option (EmbeddedDisk (ST1.representative y.1)))
      (fun u : Seeds => spotAt (k := k) (y,u) c s) := by
  cases s with
  | whole => exact (measurable_const : Measurable fun _ : Seeds => (some c.disk : Option (EmbeddedDisk (ST1.representative y.1))))
  | kid f =>
    let g : List (PeelEvent (ST1.representative y.1)) → Option (EmbeddedDisk (ST1.representative y.1)) :=
      fun tr => (f (tr.map (·.step))).bind fun i => (tr[i]?).map (·.child)
    exact (measurable_of_countable g).comp (callerTrace_measurable y c)
  | front f =>
    let g : List (PeelEvent (ST1.representative y.1)) × Option ℕ → Option (EmbeddedDisk (ST1.representative y.1)) :=
      fun z => (f (z.1.map (·.step))).bind fun l => if l = 0 ∧ c.fresh = true then none else
        (if l = 0 then some (⟨c.disk, frameAt c.disk.boundary c.sourceIndex
            (c.disk.boundary.idxOf (z.2.getD c.active))⟩ : PeelState (ST1.representative y.1))
          else (z.1[l-1]?).map (·.after)).map (·.pointedDisk)
    exact (measurable_of_countable g).comp
      ((callerTrace_measurable y c).prodMk (target_measurable y c))

theorem found_measurable (fs : List Rule) (s : Spot) (c : FanCaller (ST1.representative y.1)) :
    Measurable (β := Option (EmbeddedDisk (ST1.representative y.1)))
      (fun u : Seeds => found (k := k) (y,u) c fs s) := by
  refine measurable_varying (B := Option (EmbeddedDisk (ST1.representative y.1)))
    (f := fun (u : Seeds) (o : Option (FanCaller (ST1.representative y.1))) =>
      o.bind fun d => spotAt (k := k) (y,u) d s) (fun o => ?_) (walk_measurable y fs c)
  cases o with
  | none => exact (measurable_const : Measurable fun _ : Seeds => (none : Option (EmbeddedDisk (ST1.representative y.1))))
  | some d => exact spotAt_measurable y s d
end fixed

section marks
variable {k : ℕ} {M : ST1.F (ST4.size k)} (a a' : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds)

theorem trace_marks (c : FanCaller (ST1.representative M)) :
    callerTrace (sampleAt M (a,u)) c = callerTrace (sampleAt M (a',u)) c :=
  callerTrace_marks (a,u) (a',u) rfl c

theorem steps_marks (c : FanCaller (ST1.representative M)) :
    callerSteps (sampleAt M (a,u)) c = callerSteps (sampleAt M (a',u)) c :=
  congrArg (List.map fun e : PeelEvent (ST1.representative M) => e.step) (trace_marks a a' u c)

theorem walk_marks (fs : List Rule) (c : FanCaller (ST1.representative M)) :
    walk (sampleAt M (a,u)) c fs = walk (sampleAt M (a',u)) c fs := by
  induction fs generalizing c with
  | nil => rfl
  | cons f fs ih =>
    have h1 := trace_marks a a' u c
    have h2 := steps_marks a a' u c
    simp only [walk]
    rw [h1, h2]
    congr 1; funext i; congr 1; funext e
    exact ih _

theorem found_marks (fs : List Rule) (s : Spot) (c : FanCaller (ST1.representative M)) :
    found (sampleAt M (a,u)) c fs s = found (sampleAt M (a',u)) c fs s := by
  unfold found
  rw [walk_marks a a' u]
  congr 1; funext d
  have h1 := trace_marks a a' u d
  have h2 := steps_marks a a' u d
  cases s with
  | whole => rfl
  | kid f => simp only [spotAt]; rw [h1, h2]
  | front f =>
    have h3 : P660.stateOf (sampleAt M (a,u)) d = P660.stateOf (sampleAt M (a',u)) d := by
      funext l
      unfold P660.stateOf
      rw [h1]
      rfl
    simp only [spotAt]; rw [h2, h3]
end marks

/-- The map together with the disk at the spot. -/
def palmCode (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (x : PalmSample) : DiskCode :=
  ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩

theorem palmCode_measurable (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) :
    Measurable (palmCode red fs s) := by
  refine P191.measurable_sigma_out _ fun k => ?_
  refine measurable_from_prod_countable_left fun t => ?_
  have h1 : Measurable fun z : FiniteSample k => z.1.1 :=
    (P191.measurable_sigma_out _ fun _ => measurable_const).comp measurable_fst
  suffices h : ∀ M : ST1.F (ST4.size k), Measurable fun z : FiniteSample k =>
      (⟨k,M,palmFound ⟨k,((corner M,z.2),t)⟩ red fs s⟩ : DiskCode) by
    have h3 := measurable_varying (B := DiskCode)
      (f := fun (z : FiniteSample k) (M : ST1.F (ST4.size k)) =>
        (⟨k,M,palmFound ⟨k,((corner M,z.2),t)⟩ red fs s⟩ : DiskCode)) h h1
    convert h3 using 1
    funext z
    obtain ⟨⟨M,a⟩,u⟩ := z
    refine congrArg (fun o => (⟨k,M,o⟩ : DiskCode)) ?_
    change (embeddedCut (markedLoop ⟨k,((⟨M,a⟩,u),t)⟩)).bind _ = (embeddedCut (markedLoop ⟨k,((⟨M,a⟩,u),t)⟩)).bind _
    congr 1; funext pair
    exact found_marks a _ u _ _ _
  intro M
  have h2 : Measurable (β := Option (EmbeddedDisk (ST1.representative M)))
      fun u : Seeds => palmFound ⟨k,((corner M,u),t)⟩ red fs s := by
    set x₀ : PalmSample := ⟨k,((corner M,fun _ => 0),t)⟩ with hx
    have he : ∀ u : Seeds, palmFound ⟨k,((corner M,u),t)⟩ red fs s =
        (embeddedCut (markedLoop x₀)).bind fun pair => found (k := k) (corner M,u)
          (freshCaller (k := k) (corner M,u) (if red then pair.2 else pair.1) true)
          (fs (palmBlue x₀)) (s (palmBlue x₀)) := fun u => rfl
    simp only [he]
    cases embeddedCut (markedLoop x₀) with
    | none => exact (measurable_const : Measurable fun _ : Seeds => (none : Option (EmbeddedDisk (ST1.representative M))))
    | some pair =>
      exact measurable_varying (B := Option (EmbeddedDisk (ST1.representative M)))
        (f := fun (u : Seeds) (d : FanCaller (ST1.representative M)) =>
          found (k := k) (corner M,u) d (fs (palmBlue x₀)) (s (palmBlue x₀)))
        (found_measurable (corner M) _ _) (freshCaller_measurable (corner M) _ _)
  exact ((measurable_of_countable fun o : Option (EmbeddedDisk (ST1.representative M)) =>
    (⟨k,M,o⟩ : DiskCode)).comp h2).comp measurable_snd

end CriticalFK.P1664
