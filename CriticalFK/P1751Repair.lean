import CriticalFK.P1402Main

/-! P1751: `P1402.FixedMarks` with one more clause in the good event: no step is forgotten between two
pieces of one caller. A bridge step which cuts off a disk without a triangle
is covered by the closed cells of the other pieces, so a chart may leave it out; then neither the key nor the
scales see it, but the mass at fixed marks does. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1751
open I01 P1299 P1402

/-- The cut at which a request begins, and the cut at which it ends. -/
def beginsAt : MosaicRequest → Option MosaicTime
  | .sweep _ t _ | .terminal _ t | .chunk _ _ t _ | .central t _ => some t
  | _ => none
def endsAt : MosaicRequest → Option MosaicTime
  | .sweep _ _ u | .chunk _ _ _ u | .central _ u => some u
  | _ => none

/-- A mark which begins a piece ends another one: two different marks do not stand for one cut. This is
syntax of the requests. -/
def Linked (q : MosaicRequests) : Prop :=
  ∀ r ∈ q, ∀ (lo hi : ℚ) (k : ℕ), beginsAt r = some (.mark lo hi k) →
    ∃ r' ∈ q, endsAt r' = some (.mark lo hi k)

/-- A piece which begins after the start of its caller begins where a sweep or a jump of the same caller
ends. -/
def NoGap {x : PalmSample} (l : List (MosaicPiece x)) : Prop :=
  ∀ p ∈ l, 0 < p.first → ∃ q ∈ l, q.request.address = p.request.address ∧
    (q.request.isSweep = true ∨ q.request.isJump = true) ∧ q.last = p.first

/-- The proposed text of `P1300.Balanced`: the old one, `Linked` and `NoGap`. -/
def Balanced (c : FiniteChartCode) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  P1300.Balanced c P x m ∧ Linked (mosaicRequests c.key.requests) ∧
    NoGap (finiteMosaicPieces x P c.key.requests m)

theorem noGap_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => NoGap (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine P1302.pieces_reader c P (fun x l => NoGap l) fun M t u v l => ?_
  refine propext ⟨fun h p hp h0 => ?_, fun h p hp h0 => ?_⟩
  · obtain ⟨q, hq, h1⟩ := h _ (List.mem_map_of_mem hp) h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact ⟨q', hq', h1⟩
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q, hq, h1⟩ := h p' hp' h0
    exact ⟨_, List.mem_map_of_mem hq, h1⟩

theorem balanced_measurable (c : FiniteChartCode) (P : ℝ) :
    MeasurableSet {z : PalmSample × MosaicMarks | Balanced c P z.1 z.2} :=
  (P1300.balanced_measurable c P).inter ((MeasurableSet.const _).inter
    (measurableSet_setOfPred.2 (noGap_measurable c P)))

/-- `P1300.mapsAt` and `P1300.markCell` with the repaired event. -/
def mapsAt (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) (m : MosaicMarks) : Set PalmSample :=
  {x | (c.Realized x P m ∧ Balanced c P x m) ∧ rawChartKey c x P m = k}

def markCell (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set MosaicMarks :=
  {m | boundedChartMarks c bound m ∧ pairLaw P (mapsAt c P k m) ≠ 0}

/-- `P1402.FixedMarks`, word for word, for the repaired event. -/
def FixedMarks : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (β : ChartScales → ℝ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn β U ∧ (∀ s ∈ U, 0 ≤ β s) ∧
    ∀ s ∈ U, ∀ K > 0, ∀ δ > 0, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k ∧ ok j k →
      (keyPair c (P j) k).1 ∈ V → keyPair c (P j) k ∈ tube (chunkScale c) K →
      ∀ m ∈ markCell c bound (P j) k,
        |(pairLaw (P j)).real (mapsAt c (P j) k m) -
          β (keyPair c (P j) k).1 * gaussRatio (chunkScale c (keyPair c (P j) k).1) (keyPair c (P j) k).2 *
            (P1300.markUnit c (P j) * weight c (P j) k)| ≤ δ * (P1300.markUnit c (P j) * weight c (P j) k)

/-- What `P1402.FixedMarks` claims for TWO marks of one key: nearly the same mass. -/
theorem same_mass (h : P1402.FixedMarks) : OnScales fun c bound P =>
    ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
      ∀ s ∈ U, ∀ K > 0, ∀ δ > 0, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k ∧ ok j k →
        (keyPair c (P j) k).1 ∈ V → keyPair c (P j) k ∈ tube (chunkScale c) K →
        ∀ m ∈ P1300.markCell P1300.At.now c bound (P j) k, ∀ m' ∈ P1300.markCell P1300.At.now c bound (P j) k,
          |(pairLaw (P j)).real (P1300.mapsAt P1300.At.now c (P j) k m) -
            (pairLaw (P j)).real (P1300.mapsAt P1300.At.now c (P j) k m')| ≤
              2 * δ * (P1300.markUnit c (P j) * weight c (P j) k) := by
  intro c hc bound P hP hlim
  obtain ⟨ok, β, U, h1, h2, -, -, h3⟩ := h c hc bound P hP hlim
  refine ⟨ok, U, h1, h2, fun s hs K hK δ hδ => ?_⟩
  obtain ⟨V, o, hV, ev⟩ := h3 s hs K hK δ hδ
  refine ⟨V, o, hV, ev.mono fun j hj k hk h4 h5 m hm m' hm' => ?_⟩
  have a := abs_le.1 (hj k hk h4 h5 m hm)
  have b := abs_le.1 (hj k hk h4 h5 m' hm')
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

#print axioms balanced_measurable
#print axioms same_mass
end CriticalFK.P1751
