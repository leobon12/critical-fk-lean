import CriticalFK.P657Plan
import CriticalFK.P659Joint
import CriticalFK.P223Product

/-! P842: a concrete completion of the child seed tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P842
open I01 S48 P657

abbrev Tapes := ℕ → Seeds

def tapesLaw : Measure Tapes := Measure.infinitePi fun _ : ℕ => seedsLaw

instance : IsProbabilityMeasure seedsLaw := P657.seeds_probability
instance : IsProbabilityMeasure tapesLaw := by unfold tapesLaw; infer_instance
instance (k : ℕ) : IsProbabilityMeasure (fanLaw k) := by
  change IsProbabilityMeasure ((P480.crit k).prod seedsLaw)
  infer_instance

/-- The choice sees the embedded child, and no additional seed coordinates. -/
def sideOption {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :
    Option (P659.SideData D) :=
  if h : ∃ A : P659.SideData D, joinedDisk D.filling.2 = some A.cap
  then some h.choose else none

/-- The full physical coordinates of a positive detached child. -/
def copiedKey (w : Window) (x : FanInput) (i : ℕ) (q : SeedKey) : Option SeedKey :=
  match joinedDisk x.1.2 with
  | none => none
  | some J =>
    match (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? with
    | none => none
    | some ev =>
      if 0 < ev.child.filling.1 then
        (sideOption ev.child).bind fun A => P659.localKeys A.loopsMap A.births q
      else none

/-- All missing coordinates use an independent auxiliary tape at their own index. -/
def rawTapes (w : Window) (v : FanInput × Tapes) : Tapes := fun i q =>
  match copiedKey w v.1 i q with
  | none => v.2 i q
  | some r => v.1.2 r

def slot (p : ℕ) (r : ℝ) : ℕ := ((cyclicSlot p r).map Fin.val).getD 0

def visits (p : ℕ) (E : Finset ℕ) (r : ℕ → ℝ) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun n => slot p (r n) ∈ E).card

/-- Replace only the eligible slots; retain the slot jitter and all rejected values. -/
def splice (p : ℕ) (E : Finset ℕ) (s : ℕ → ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  if slot p (r j) ∈ E then
    ((s (visits p E r j) : ℝ) + Int.fract (r j * p)) / p
  else r j

/-- For an inherited root only its target tape is changed. -/
def childTapes (w : Window) (x : FanInput) (u : Tapes) : Tapes := fun i q =>
  match joinedDisk x.1.2 with
  | none => u i q
  | some J =>
    match (callerTrace (seeded J x.2) (startCaller J x.2 w))[i]? with
    | none => u i q
    | some ev =>
      match sideOption ev.child with
      | none => u i q
      | some A =>
        let c := detachedCaller (seeded J x.2) (startCaller J x.2 w) ev
        if 0 < ev.child.filling.1 ∧ c.fresh = false ∧
            q.1 = 2 ∧ q.2.1 = A.cap.interior.key then
          let E := (c.eligible.map fun t =>
            A.cap.interior.boundary.idxOf (A.names.symm t)).toFinset
          let s := fun m => A.cap.interior.boundary.idxOf
            (A.names.symm ((entry (seeded J x.2) c m).getD 0))
          splice ev.child.filling.1 E s (targetSeed (u i) A.cap.interior.key) q.2.2
        else u i q

def zipInputs (p : (ℕ → S08.Filling) × Tapes) : ℕ → FanInput :=
  fun i => (p.1 i,p.2 i)

def output (w : Window) (v : FanInput × Tapes) : FanInput × (ℕ → FanInput) :=
  (v.1,zipInputs (fillings w v.1,childTapes w v.1 (rawTapes w v)))

/-- Countable geometric history, before reading any child's birth coordinates. -/
def Events (D : S08.Filling) : Type :=
  match joinedDisk D.2 with
  | none => Unit
  | some J => List (PeelEvent (ST1.representative J.sample.1))

abbrev History := Σ D : S08.Filling, Events D
instance : MeasurableSpace History := ⊤

def history (w : Window) (x : FanInput) : History := by
  refine ⟨x.1,?_⟩
  unfold Events
  split
  · exact ()
  · rename_i J _
    exact callerTrace (seeded J x.2) (startCaller J x.2 w)

def exposure (w : Window) (x : FanInput) : History × (ℝ × (ℕ → ℝ)) :=
  (history w x,rootNumbers x)

/-- Conditional freshness before the inherited-root tapes are spliced. -/
def RawFactorization (k : ℕ) (w : Window) : Prop :=
  Measurable (exposure w) ∧ Measurable (rawTapes w) ∧
  ((fanLaw k).prod tapesLaw).map (fun v => (exposure w v.1,rawTapes w v)) =
    ((fanLaw k).map (exposure w)).prod tapesLaw

theorem zipInputs_measurable : Measurable zipInputs :=
  measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

theorem zipInputs_law (q : Record) :
    ((Measure.infinitePi fun i => P480.crit (perimeterAt q i)).prod tapesLaw).map
      zipInputs = Measure.infinitePi fun i => fanLaw (perimeterAt q i) :=
  P223.infinitePi_zip _ _

theorem sideOption_spec {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}
    {A : P659.SideData D} (h : sideOption D = some A) :
    joinedDisk D.filling.2 = some A.cap := by
  unfold sideOption at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · cases h

theorem sideOption_exists {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}
    (A : P659.SideData D) (h : joinedDisk D.filling.2 = some A.cap) :
    ∃ B, sideOption D = some B := by
  have hex : ∃ B : P659.SideData D, joinedDisk D.filling.2 = some B.cap := ⟨A,h⟩
  rw [sideOption, dite_eq_left hex]
  exact ⟨_,rfl⟩

end CriticalFK.P842

#print axioms CriticalFK.P842.zipInputs_law
#print axioms CriticalFK.P842.sideOption_spec
#print axioms CriticalFK.P842.sideOption_exists
