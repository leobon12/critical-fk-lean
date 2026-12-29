import CriticalFK.P704Colours

/-! P704. Objects for the proof that the full input tells the profiles nothing beyond the two fields (pp.151--153).
At stage j the BARE map (map and area marks) carries the profiles. The rest of the sample is the central loop, the signs of the
loops and the sources and targets of the fresh callers: this is the `history`. The tree of the limit is settled by the
history (`Settled`), and given the bare map the history has a law which in the limit is a function of the `label`:
state, loops, height, and one number which tells the colours. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

/-! The bare map and the label. -/

/-- The finite map with its three area marks, without tape and central loop. -/
abbrev Bare := Σ k : ℕ, ST1.Sample (ST4.size k)

def bareOf (z : PalmSample) : Bare := ⟨z.1,z.2.1.1⟩

/-- Blue area of the loop which cuts the sphere most evenly. In the limit there is one such loop and its two sides have
different areas, so this number tells the colours of all regions. It does not read the marks. -/
def mainBlue (b : Bare) : ℝ :=
  let M := ST1.representative b.2.1
  let even := fun a : ℝ => min a (1 - a)
  sInf {a | ∃ L : ST1.Interface M.1.val M.2, a = S03.blueArea M L ∧
    ∀ L' : ST1.Interface M.1.val M.2, even (S03.blueArea M L') ≤ even a}

/-- State, loops and height in a chart, and the blue area of the main loop. -/
abbrev Label := Core × ℝ

/-- A sample of the three area marks for every label. -/
def labelMarks (v : Label) : Measure (Fin 3 → ST1.Sphere) := ST2.threeAreaMarks (v.1.1.1.2 : Measure ST1.Sphere)

section Limit
variable {Ω : Type} [MeasurableSpace Ω]

def bare (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : Bare := bareOf (x.primary.finite j ω)

def mainLimit (x : RawSurfaceData Ω) (ω : Ω) : ℝ := limsup (fun j => mainBlue (bare x j ω)) atTop

def label (g : ReadChart) (x : RawSurfaceData Ω) (ω : Ω) : Label := (coreData g x ω,mainLimit x ω)

end Limit

/-! The history of one finite sample. -/

/-- One source and one list of targets for every address. -/
abbrev Pool := S12.Address → ℝ × (ℕ → ℝ)

def poolLaw : Measure Pool := Measure.infinitePi fun _ => seedLaw.prod (Measure.infinitePi fun _ => seedLaw)

/-- The seeds which the fresh callers of positive perimeter read; the other addresses get the extra seeds e. -/
def poolOf (z : PalmSample) (e : Pool) : Pool := fun a =>
  if h : ∃ c, finiteCaller z a = some c ∧ c.fresh = true ∧ 0 < c.disk.filling.1 then
    (sourceSeed z.2.1.2 h.choose.disk.key,fun i => targetSeed z.2.1.2 h.choose.poolKey i) else e a

/-- Area; area restricted to the blue side of the central loop; central loop; loops with sign true and with sign false;
total mass in the unit of the tree; pools. Everything in the uniformized finite sphere. -/
abbrev History := ((ST1.AreaMeasure × FiniteMeasure ST1.Sphere) × (ST3.Loop × (ST3.LoopCollection × ST3.LoopCollection))) ×
  (ℝ × Pool)

/-- The probability measure μ (a point mass if μ is none). -/
def areaOf (μ : Measure ST1.Sphere) : ST1.AreaMeasure :=
  if h : IsProbabilityMeasure μ then ⟨μ,h⟩ else ⟨Measure.dirac (Classical.arbitrary _),inferInstance⟩

/-- The simple loop with trace S. (It is unique; `none` if there is none.) -/
def simpleLoop (S : Set ST1.Sphere) : Option ST3.NonconstantLoop :=
  if h : ∃ a : ST3.NonconstantLoop, a.val.IsSimple ∧ a.val.trace = S then some h.choose else none

/-- The trace of a loop of the finite map in the uniformized sphere. -/
def finiteTrace {k : ℕ} (y : FiniteSample k) (c : ST1.Interface (ST1.representative y.1.1).1.val (ST1.representative y.1.1).2) :
    Set ST1.Sphere :=
  ST4.uniformization (ST1.representative y.1.1).1 y.1.2 '' ST1.interfaceTrace _ _ c

/-- The loops of the finite map with sign s. -/
def signedLoops {k : ℕ} (y : FiniteSample k) (s : Bool) : ST3.LoopCollection :=
  let m : Multiset ST3.NonconstantLoop := (Finset.univ.filter fun c => physicalDirection y c.out = s).val.filterMap
    fun c => simpleLoop (finiteTrace y c)
  { multiplicity := fun a => m.count a
    locallyFinite := fun ε _ => m.toFinset.finite_toSet.subset fun a h => by
      simpa only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.count_ne_zero] using h.2 }

def history (P : ℝ) (z : PalmSample) (e : Pool) : History :=
  let M := ST1.representative z.2.1.1.1
  let area := areaOf (ST4.pushedArea M.1 z.2.1.1.2)
  (((area,area.toFiniteMeasure.restrict (ST4.uniformization M.1 z.2.1.1.2 '' S03.blueSide M (markedLoop z).loop)),
    ((simpleLoop (finiteTrace z.2.1 (markedLoop z).loop)).elim (ST3.loopOf (ContinuousMap.const _ (Classical.arbitrary _))) (·.val),
      (signedLoops z.2.1 true,signedLoops z.2.1 false))),
    (pairAreaUnit P * (2 * (z.1 + 1) : ℝ),poolOf z e))

section Settled
variable {Ω : Type} [MeasurableSpace Ω]

def historyAt (x : RawSurfaceData Ω) (j : ℕ) (p : Ω × Pool) : History :=
  history (x.primary.scale j) (x.primary.finite j p.1) p.2

/-- The sample with the extra seeds. -/
def pooledLaw (x : RawSurfaceData Ω) : Measure (Ω × Pool) := x.primary.law.prod poolLaw

/-- A test of the history with values in [0,1]. -/
def IsTest (G : History → ℝ) : Prop := Continuous G ∧ ∀ v, 0 ≤ G v ∧ G v ≤ 1

/-- The event A is decided by the histories of large maps, up to small probability. (Outer measure, no measurability used.) -/
def SettledSet (x : RawSurfaceData Ω) (A : Set Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : History → ℝ, IsTest G ∧ ∀ᶠ j in atTop,
    pooledLaw x {p | ε < |A.indicator (fun _ => (1 : ℝ)) p.1 - G (historyAt x j p)|} ≤ ENNReal.ofReal ε

/-- Every event of the random variable f is settled. -/
def Settled (x : RawSurfaceData Ω) {E : Type} [MeasurableSpace E] (f : Ω → E) : Prop :=
  ∀ B : Set E, MeasurableSet B → NullMeasurableSet (f ⁻¹' B) x.primary.law ∧ SettledSet x (f ⁻¹' B)

/-- The limit of the finite cells of address a, in the chart where the marks are at 0, 1, ∞. (The cell which the extraction
gives can be larger.) -/
def trueCell (x : RawSurfaceData Ω) (a : S12.Address) (ω : Ω) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugeMap .marks (x.sphere ω).1 '' finitePrimaryCell x.primary ω j a

def cellRead (x : RawSurfaceData Ω) (a : S12.Address) (ω : Ω) : ℕ → Bool := fun i =>
  decide (trueCell x a ω ∩ ballUnion i).Nonempty

/-- Nodes strictly before a, cells before a and at a. -/
def past (x : RawSurfaceData Ω) (a : S12.Address) (ω : Ω) :
    (Fin a.length → Unit ⊕ S12.PrimaryNode) × (Fin (a.length + 1) → ℕ → Bool) :=
  (fun i => (x.primary.limit ω).tree (a.take i),fun i => cellRead x (a.take i) ω)

/-- The node at a and the cells of its children, on the event that a new source is read at a (s = true), or not. -/
def step (x : RawSurfaceData Ω) (a : S12.Address) (s : Bool) (ω : Ω) :
    Unit ⊕ ((Unit ⊕ S12.PrimaryNode) × (ℕ → ℕ → Bool)) :=
  if decide (nodeSource ((x.primary.limit ω).tree a) ≠ 0) = s then
    .inr ((x.primary.limit ω).tree a,fun k => cellRead x (childAddress a k) ω) else .inl ()

end Settled

end CriticalFK.P704
