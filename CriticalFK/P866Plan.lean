import CriticalFK.P866Affine

/-! P866: `P550.Gap3` from eight pieces. Pieces 2 to 4 say that a code which holds from some size on
fixes the finite history of its samples; pieces 5 to 8 are finite and speak about ONE code; piece 1
is the only one which may change the schedule. The assembly is proved (here and in `P866Affine`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P866
open I01

/-- FRESH DISKS RETAINED AT BIRTH. PROVED in this tree, where the change is installed: `P865.startSafe` (P865Start),
with the same schedule, so `P550.Gap3` needs no clean protected sets. Then all support clauses must be proved again, also the constant ownership. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law, P550.SupportedCharts p b ω P550.SizeRows →
        P550.SupportedCharts p b ω (fun c => P550.SizeRows c ∧ StartSafe c)

/-- THE CODE FIXES THE HISTORY OF EVERY CALLER (`Steady` in P866Defs).
Idea: for almost every sample the requests of one caller are linked in the syntax: the end of an
operation and the begin of the next are the same mark, `.beforeJump i` or `.afterJump i`. Otherwise two
different marks, or a mark and a macroscopic jump, or two such jumps, would have the same step for all large
sizes; marks are independent of the sample, and `PrimaryLabels`, `PrimaryRequests` separate the jumps.
The same holds for the slices of a ring. Linked requests have the same order and leave no step out
in EVERY realization. Side of a jump: port number 0 or 1 which holds the paired slot (bridge), place of
the next active slot at the first or last new slot (ring). Mothers: which outputs a caller consumes,
`c.ports`, `c.transports`. Freshness: `c.key.marks`. Use P1300Source (reading a port signature),
P874Trace, P872Geometry, P1312Pieces, P532Coordinates. -/
def Gap2 : Prop := OnStable Steady

/-- THE CODE FIXES THE LIFTS OF A ROW (`Lifts` in P866Defs).
Idea: every source, every paired slot and the target of every explored caller is an end of an interface
(the first slot of an input, the last slot of a bridge input or of the left input of a terminal), so
`c.ports` gives its rank among all ends on every source interface. The slots of one branch form an
interval between such ends. Whether the first of them lies before or after the source on the rim of a
caller, and on which side of the target, is a statement about these ranks and about the order of the
operations (`Steady`). Coincidences of ends which are not forced do not hold for all large sizes at
almost every sample. Use `P1300.head_mem_of_signature`, `values_eq`, `witness_exists`, `wit_mem`. -/
def Gap3 : Prop := OnStable fun c => Steady c → Lifts c

/-- THE COMPILER TAKES THE REAL DIRECTION (`Directed` in P866Defs).
Idea: along one lift the consumer position is plus or minus the source position plus a constant, with the
sign of `Row.natural`; there are at most a few lifts. So the real direction has few branches and the other
one has about as many branches as common slots. If there are many common slots, `transportReversed` takes the
real one. For almost every sample few common slots occur for all large sizes only if they are the
active slot of the consumer or the two slots of a bridge, both at position zero; the ranks of the ends in
`c.ports` and the number of branches in `c.transports` carry this over to all realizations.
Use `values_eq`, P866Heights, the ends of Gap3. -/
def Gap4 : Prop := OnStable fun c => Steady c → Lifts c → Directed c

/-- THE LENGTH LEDGER (`Ledger` in P866Defs), for one code, no limit.
Idea: go through the operations of a caller in their order, which is the same in all realizations
(`Steady`), with no step left out (`Gapless`). A sweep adds its two coordinates, a bridge with k slots
takes k+2 from its side, a ring adds the sum of its outer slices minus 2 (`S08.lengthStep`,
`P533.step_length`). Perimeter at birth: k for a bridge, the sum of outer plus discrepancy over the
slices for a ring, the sums over the central slices for the two roots; the slices are a partition because
the pieces cover the sphere. Source: the coordinate `.freshMark` of a fresh caller which is explored
(`callerMarkKeys`, `birthMarkValue`), index 0 for a caller which is not fresh.
Use `AffineOn.sum`, P532Coordinates, P1311Coords, P872Owner. -/
def Gap5 : Prop := ∀ c, Steady c → Ledger c

/-- FROM THE SOURCE TO THE FIRST RIM, for one code.
The slot of the row lies on the rim of `a` and of no shorter prefix. Three cases for the creating piece:
a central slice (`S03.ringBase`: blue rank i has index i, red rank i has index (l-i) mod l); the inner side
of a slice of a designated ring (`faceBase`: rank i has index (p-i) mod p; right rings run backwards,
`runWord`); a sweep or an outer side of the caller which has `a` as bridge child: then the height above the
target is constant (`P866.height_kept`) and the child takes over distance d as index d-1 (left) or
k-d (right), `P799.bridgeBoundaries_of`. The start of a slice is the sum of the slices before it; whether
the rank is zero is `SameLift.first` and an empty earlier interface in `c.ports`. -/
def Gap6 : Prop := ∀ c, Steady c → Lifts c → Ledger c → ∀ q : Row, q.In c →
  ∀ a, a <+: q.address c → OnRim c q a → (∀ a', a' <+: a → a' ≠ a → OffRim c q a') →
    AffineOn c fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m

/-- FROM RIM TO RIM, for one code.
The slot is on the rim of a caller and is consumed by a descendant of its child number n. This child is cut
off by one designated bridge, the same in all realizations (`SameWalk.born`), of the same side
(`SameWalk.side`). `frameAt`: the distance of rim index i from the source s is i-s or i-s+p on the left,
s-i or s-i+p on the right; `SameLift.lift` decides. Its height above the target is constant until the bridge
(`P866.height_kept`), the change of the length is in `Ledger.before`; then index d-1 or k-d as in Gap6, with
the coordinate `.bridge i` for k. A ring child has only new slots (`P961.face_child_new`). The red
root is no child of the blue one; there the hypotheses contradict each other. -/
def Gap7 : Prop := ∀ c, Steady c → Lifts c → Ledger c → ∀ q : Row, q.In c →
  ∀ a n, a ++ [n] <+: q.address c → OnRim c q a → OnRim c q (a ++ [n]) ∧
    AffineOn c fun x P m => rimPos x (a ++ [n]) (slot c q x P m) - rimPos x a (slot c q x P m)

/-- THE CONSUMER, for one code.
First part: the slot is on the rim of the consuming caller. Second part: it was created by an earlier
operation of the same caller (sweep: position = distance; outer side of a ring: distance r-1 on the left,
k-1-r on the right for word rank r). In both parts the height above the target is constant until the
consumer (`P866.height_kept`), so the distance changes by the change of the length (`Ledger`). Position in the
consumer: the distance itself; the target of a terminal has distance left+1; both slots of a bridge have
position 0, and `SameLift.head` says which of them it is (distance 0 or k+1). A fresh disk
retained at birth is read from its own root (`StartSafe`), so there the difference is 0. -/
def Gap8 : Prop := ∀ c, StartSafe c → Steady c → Lifts c → Ledger c → ∀ q : Row, q.In c →
  (OnRim c q (q.address c) → AffineOn c fun x P m =>
    consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m)) ∧
  ((∀ a, a <+: q.address c → OffRim c q a) → AffineOn c fun x P m =>
    consumerPos c q x P m - sourcePos c q x P m)

/-- Leaving out a null set of marks does not harm a supported chart. -/
theorem supported_ae {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω) {R Q : FiniteChartCode → Prop}
    (hQ : ∀ᵐ m ∂mosaicMarkLaw, ∀ c : FiniteChartCode,
      (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) → Q c)
    (H : P550.SupportedCharts p b ω R) : P550.SupportedCharts p b ω (fun c => R c ∧ Q c) := by
  obtain ⟨h, E, hE, hpos, H⟩ := H
  set N := toMeasurable mosaicMarkLaw {m | ¬ ∀ c : FiniteChartCode,
    (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) → Q c} with hN
  have hN0 : mosaicMarkLaw N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hQ)
  have hs : mosaicMarkLaw (E \ N) = mosaicMarkLaw E := measure_sdiff_null hN0
  refine ⟨h, E \ N, hE.diff (measurableSet_toMeasurable _ _), ?_, fun m hm => ?_⟩
  · unfold S12.positiveChartSupport at hpos ⊢
    rw [hs]; exact hpos
  · obtain ⟨c, hR, h1, h2, h3⟩ := H m hm.1
    have hm' : ∀ c : FiniteChartCode,
        (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) → Q c := by
      by_contra hc
      exact hm.2 (subset_toMeasurable _ _ hc)
    exact ⟨c, ⟨hR, hm' c (h3.mono fun _ hj => hj.2.2.1)⟩, h1, h2, h3⟩

/-- The finite half: rows of a code with a fixed history compile. -/
theorem compile_of (g5 : Gap5) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) {c : FiniteChartCode}
    (h1 : StartSafe c) (h2 : Steady c) (h3 : Lifts c) (h4 : Directed c) : P550.TransportRows c := by
  have h5 := g5 c h2
  exact transportRows_of h4 fun q hq => positions_of h3 hq (g8 c h1 h2 h3 h5 q hq).2
    (g6 c h2 h3 h5 q hq) (g7 c h2 h3 h5 q hq) (g8 c h1 h2 h3 h5 q hq).1

theorem Gap3_plan (g1 : CriticalFK.P866.Gap1) (g2 : CriticalFK.P866.Gap2)
    (g3 : CriticalFK.P866.Gap3) (g4 : CriticalFK.P866.Gap4) (g5 : CriticalFK.P866.Gap5)
    (g6 : CriticalFK.P866.Gap6) (g7 : CriticalFK.P866.Gap7) (g8 : CriticalFK.P866.Gap8) :
    CriticalFK.P550.Gap3 := by
  intro _ _ Ω _ p hp hm B b hb
  filter_upwards [g1 Ω p hp hm B b hb, g2 Ω p hp hm, g3 Ω p hp hm, g4 Ω p hp hm] with ω h1 h2 h3 h4 hs
  have hQ : ∀ᵐ m ∂mosaicMarkLaw, ∀ c : FiniteChartCode,
      (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) →
        Steady c ∧ Lifts c ∧ Directed c := by
    filter_upwards [h2, h3, h4] with m a2 a3 a4 c hc
    exact ⟨a2 c hc, a3 c hc (a2 c hc), a4 c hc (a2 c hc) (a3 c hc (a2 c hc))⟩
  exact P550.SupportedCharts.mono p b ω (supported_ae p b ω hQ (h1 hs))
    fun c hc => ⟨hc.1.1, compile_of g5 g6 g7 g8 hc.1.2 hc.2.1 hc.2.2.1 hc.2.2.2⟩

#print axioms Gap3_plan

end CriticalFK.P866
