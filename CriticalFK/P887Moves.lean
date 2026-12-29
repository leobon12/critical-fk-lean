import CriticalFK.P887Kernels

/-! P887. One map with its tape, read by a chart c at scale P' and by a moved chart at
scale P: only the rational cutoffs and the rational bands of the time marks change. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

abbrev Marked := PalmSample × MosaicMarks

/-! Moved codes and marks. -/

def moveTime (v : ℚ × ℚ → ℚ × ℚ) : MosaicTime → MosaicTime
  | .mark lo hi k => .mark (v (lo,hi)).1 (v (lo,hi)).2 k
  | t => t

/-- u moves the cutoffs of the jumps, v the bands on the clocks of the callers. Cuts of rings
are fractions of the ring and stay; addresses count in units of the central ring and stay. -/
def moveRequest (u : ℚ → ℚ) (v : ℚ × ℚ → ℚ × ℚ) : MosaicRequest → MosaicRequest
  | .sweep a t s => .sweep a (moveTime v t) (moveTime v s)
  | .terminal a t => .terminal a (moveTime v t)
  | .bridge a ε => .bridge a (u ε)
  | .face a ε => .face a (u ε)
  | .chunk a ε t s => .chunk a (u ε) t s
  | q => q

def moveCode (u : ℚ → ℚ) (v : ℚ × ℚ → ℚ × ℚ) (c : FiniteChartCode) : FiniteChartCode :=
  { c with key := ⟨Encodable.encode ((mosaicRequests c.key.requests).map (moveRequest u v)),
      c.key.marks⟩ }

def clockTimes : MosaicRequest → List MosaicTime
  | .sweep _ t s => [t,s]
  | .terminal _ t => [t]
  | _ => []

/-- The band of the clock mark number k (one band, by `MarksSeparate`). -/
def clockBand (q : MosaicRequests) (k : ℕ) : Option (ℚ × ℚ) :=
  (q.flatMap clockTimes).findSome? fun t => match t with
    | .mark lo hi i => if i = k then some (lo,hi) else none
    | _ => none

/-- The marks which cut the clocks at the same steps when the clock runs ρ times faster. -/
def moveMarks (c : FiniteChartCode) (v : ℚ × ℚ → ℚ × ℚ) (ρ : ℝ) (m : MosaicMarks) : MosaicMarks :=
  (fun key => if key.1 = 4 ∧ key.2.1 = [] then
      match clockBand (mosaicRequests c.key.requests) key.2.2 with
      | some e => (ρ * ((e.1 : ℝ) + ((e.2 : ℝ) - e.1) * m.1 key) - (v e).1) / (((v e).2 : ℝ) - (v e).1)
      | none => m.1 key
    else m.1 key, m.2)

/-- The new band contains the old one, stretched by a factor near r. -/
def GoodBands (v : ℚ × ℚ → ℚ × ℚ) (r : ℝ) : Prop :=
  ∀ lo hi : ℚ, 0 ≤ lo → lo < hi → 0 ≤ (v (lo,hi)).1 ∧ (lo = 0 → (v (lo,hi)).1 = 0) ∧
    (0 < lo → ((v (lo,hi)).1 : ℝ) < r * lo) ∧ r * hi < ((v (lo,hi)).2 : ℝ)

theorem goodBands_exist (r : ℝ) (hr : 0 < r) : ∃ v, GoodBands v r := by
  have : ∀ e : ℚ × ℚ, ∃ f : ℚ × ℚ, 0 ≤ e.1 → e.1 < e.2 → 0 ≤ f.1 ∧ (e.1 = 0 → f.1 = 0) ∧
      (0 < e.1 → (f.1 : ℝ) < r * e.1) ∧ r * e.2 < (f.2 : ℝ) := by
    intro e
    obtain ⟨b, hb⟩ := exists_rat_gt (r * e.2)
    by_cases h : 0 < e.1
    · have : (0 : ℝ) < r * e.1 := mul_pos hr (by exact_mod_cast h)
      obtain ⟨a, ha, ha'⟩ := exists_rat_btwn this
      exact ⟨(a,b), fun _ _ => ⟨by exact_mod_cast ha.le, fun h0 => absurd h0 h.ne', fun _ => ha', hb⟩⟩
    · exact ⟨(0,b), fun _ _ => ⟨le_rfl, fun _ => rfl, fun h' => absurd h' h, hb⟩⟩
  choose v hv using this
  exact ⟨v, fun lo hi h0 h1 => hv (lo,hi) h0 h1⟩

/-! Charts of one marked map. -/

/-- The marked maps on which c is realized at scale P, with bounded ranks. -/
def chartSet (c : FiniteChartCode) (bound : ℕ) (P : ℝ) : Set Marked :=
  {z | boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2}

def SamePieces (x : PalmSample) (P' : ℝ) (h' : ℕ) (m' : MosaicMarks) (P : ℝ) (h : ℕ)
    (m : MosaicMarks) : Prop :=
  (finiteMosaicPieces x P' h' m').length = (finiteMosaicPieces x P h m).length ∧
  ∀ (i : ℕ) (p' p : MosaicPiece x), (finiteMosaicPieces x P' h' m')[i]? = some p' →
    (finiteMosaicPieces x P h m)[i]? = some p →
      p'.first = p.first ∧ p'.last = p.last ∧ p'.before = p.before ∧ p'.after = p.after ∧
        p'.events = p.events ∧ p'.outerStart = p.outerStart ∧ p'.outerStop = p.outerStop

/-- c at scale P' and the moved code at scale P cut the same pieces, and the central ring has
moderate size. The window e.2 makes the change of the perimeter density bounded. -/
def shared (c : FiniteChartCode) (v : ℚ × ℚ → ℚ × ℚ) (bound : ℕ) (P' P : ℝ)
    (e : (ℚ → ℚ) × ℕ) : Set Marked :=
  {z | z ∈ chartSet c bound P' ∧ P ≤ e.2 * palmBlue z.1 ∧ palmBlue z.1 ≤ e.2 * P ∧
    let m := moveMarks c v (F05.peelingTime P' / F05.peelingTime P) z.2
    (z.1,m) ∈ chartSet (moveCode e.1 v c) bound P ∧
    SamePieces z.1 P' c.key.requests z.2 P (moveCode e.1 v c).key.requests m}

/-- Shared by the move e and by no earlier one. -/
def newShared (c : FiniteChartCode) (v : ℚ × ℚ → ℚ × ℚ) (bound : ℕ) (P' P : ℝ)
    (U : ℕ → (ℚ → ℚ) × ℕ) (k : ℕ) : Set Marked :=
  shared c v bound P' P (U k) \ ⋃ i ∈ Finset.range k, shared c v bound P' P (U i)

/-- Parameter, entry modes, continuations and payload of block b of the chart at scale P,
written in the units of scale S; the labels of the entries are not yet renumbered. -/
def readAt (q : LocalChartType) (P S : ℝ) (g : LocalReading q.1 q.2) (z : Marked) : LocalRead :=
  let a := actualBlockAtom q.1 q.2 z.1 P z.2
  ((blockParameter a S,(finiteChartCut q.1 z.1 P z.2).2.1 (some q.2),
    fun i => ((cutEntry q.1 z.1 P z.2 (some q.2) i).map
      fun d => callerTree z.1.2.1 d S (pairAreaUnit S)).getD S12.emptyPrimary),
    blockPayload a (actualBlockSeeds q.1 q.2 z.1 P z.2) S g)

def markedLaw (P : ℝ) : Measure Marked := (pairLaw P).prod mosaicMarkLaw

/-- Two free surfaces read by one local family on scales of ratio r. -/
def FreePair {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (F : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω')
    (r : ℝ) : Prop :=
  0 < r ∧ Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) ∧
  LocalFamily F ∧ (∃ T, IsSurfaceBlocks .free x T F L) ∧ ∃ T, IsSurfaceBlocks .free y T F N

/-- At finite size the chart (c,b) of y is, up to small mass, a sum of charts of x of the same
local type, with bounded densities which converge to functions of the marked input. -/
def Approximated {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (F : LocalReaders) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound : ℕ) : Prop :=
  ∃ (q : ℕ → LocalChartType) (w : ℕ → ℕ → Marked → ℝ≥0∞)
    (h : ℕ → SurfaceInput × MosaicMarks → ℝ≥0∞),
    (∀ k, (q k).1.Separable ∧ SameLocal (q k) ⟨c,b⟩ ∧ Measurable (h k) ∧
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j z, w k j z ≤ C) ∧ (∀ j, Measurable (w k j)) ∧
      ∀ᵐ z ∂limitChartMeasure x.primary (q k).1 bound,
        Tendsto (fun j => w k j (x.primary.finite j z.1,z.2)) atTop (𝓝 (h k (markedInput x z)))) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K₀, ∀ K ≥ K₀, ∀ᶠ j in atTop, ∃ θ : Measure LocalRead, θ univ ≤ ε ∧
      ((markedLaw (y.primary.scale j)).restrict (chartSet c bound (y.primary.scale j))).map
          (readAt ⟨c,b⟩ (y.primary.scale j) (y.primary.scale j) (F j c b)) =
        (∑ k ∈ Finset.range K, (((markedLaw (x.primary.scale j)).restrict
            (chartSet (q k).1 bound (x.primary.scale j))).withDensity (w k j)).map
          (readAt (q k) (x.primary.scale j) (y.primary.scale j) (F j (q k).1 (q k).2))) + θ

end CriticalFK.P887
