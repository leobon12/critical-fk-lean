import CriticalFK.S49DefsTree
import CriticalFK.S41StatementsSecond
import CriticalFK.S44StatementsNest
import CriticalFK.S45StatementsCurve
import CriticalFK.P614Local

/-! S49, statements E2: in the marked critical disk, the inside of a CLE4 loop around the mark is
a free disk, given the outside.

Plan. (1) `E2_reach`: the mark lies in one disk of the tree. (2) `E2_loops`: loops and tree. (3) `E2_free`: given all other pieces on the way, this disk is
free. (4) `E2_paste`, `E2_tree`: the outside of the disk is a function of these pieces (uniqueness of the welding; comparison of two surfaces).
(5) value 0: two new marks (`E2_remark`, `E2_marks`), next round; `E2_success`: after finitely many rounds a loop is reached. (6) `E2_ring`: back to
the disk with the mark at 0. Together `E2_first`, and by repetition `E2_deep`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-! ## The tree and the mark (HE1) -/

/-- **The marked half-plane is the marked disk**: `D_2` with a mark from the area, in the chart of the mark, is `∫ dl l⁻² ∫_0^l db D°(l)`; `b` is the
length of the right side, that is, of the arc from the root counterclockwise to the second mark. (`l⁻¹ dl` for the total length: from
`|D_2(a,b)| = (a+b)⁻²`.)
from: `S41.Q3_disk`, `S44.Q15_roots` (second clause), E1_marks. -/
def E2_marks : Prop := AEMeasurable (fun p : MDuo => (chg 2 pWin (rootH p.2) p.1.1, (S41.sideLens 2 p.1.1).2)) markedLaw ∧
  ∀ F : PField × ℝ → ℝ≥0∞, Measurable F → ∫⁻ p, F (chg 2 pWin (rootH p.2) p.1.1, (S41.sideLens 2 p.1.1).2) ∂markedLaw =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-2 : ℝ)) * ∫⁻ b in Ioo 0 l, (∫⁻ h, F (h, b) ∂discLaw 2 l)

/-- **HE1, one round ends**: almost surely the mark is in exactly one disk of the tree.
Proof (H06, E2): let `u` be the harmonic measure of the old side seen from the mark. The next line cuts the mark off with a probability `p ≥ u` (mean of ψ),
and `u' ≥ u` in the next bead, because it is smaller and its trunk side is a part of the old one. So the mark is left after `n` lines with
probability at most `(1-u₀)^n`. The trunk and the lines have area 0.
from: `S44.Q14_beads` (law of ψ in the beads), `S41.Q5_line`, harmonic extension of `S44.beadData`. -/
def E2_reach : Prop := ∀ᵐ p ∂markedLaw, p.2 ∈ H ∧ ∃! j : Side × List ℕ, p ∈ At j.1 j.2

/-- Perimeter; sum of the squares of the perimeters of the disks of value 0. -/
def wholeLen (x : S44.Duo) : ℝ≥0∞ := S41.len 2 .left x.1 + S41.len 2 .right x.1
def zeroSquares (x : S44.Duo) : ℝ≥0∞ := ∑' j : Side × List ℕ, if Even j.2.length then 0 else
  (S44.cell j.1 x j.2).elim 0 fun v => wholeLen v.duo ^ 2

/-- **HE1, a loop is reached after finitely many rounds**: with two typical marks the disks of value 0 carry at most the fraction `1-q < 1` of `l²`. By
E1_marks the disk around the mark with a perimeter `m` has the area density `m² dv/v`, so after `k` rounds the mass of "no loop so far, area of the
disk in `[ε,1/ε]`" is at most `2 (1-q)^k l² log(1/ε)`; and the area of the disk never falls below the area inside the first loop around the mark.
from: E2_marks, E1_polar (for large areas the disk around the mark has almost the whole area, and its value does not depend on the radial part; so
equality holds, with `q` = probability of value ±2λ), `S44.Q14_family`, `S44.Q14_cells`. -/
def E2_success : Prop := ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ AEMeasurable zeroSquares S44.duoLaw ∧ ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
  ∫⁻ x, f (wholeLen x) * zeroSquares x ∂S44.duoLaw ≤ ENNReal.ofReal (1 - q) * ∫⁻ x, f (wholeLen x) * wholeLen x ^ 2 ∂S44.duoLaw

/-- **Loops and tree**: there is a reader of the nested CLE4 of ψ which is compatible with all cuts: the loops of a bead are those of its pieces; the disks of
even level contribute their boundary; in every disk of the tree the loops are read from ψ minus its value in the same way.
from: `S43.U6_1a`, `S43.NestedDisk`, `P25.unique`, `monotone` (the lines stay in the two-valued set `±2λ`), `S41.Q5_line`, `S44.Q14_beads`;
exact covariance under dilations by a chart which is chosen from the field `h` (independent of ψ). -/
def E2_loops : Prop := ∃ R : Reader, Reads R

/-- **HE2, the disk around the mark is free**: given all labels along the way, all other pieces, and its two lengths.
from: `S41.C1`, `S41.C2` along the way (`S44.Q14_beads`), canonical numbering is a function of the lengths; the mark: area of the disk is a function of the
disk. -/
def E2_free : Prop := ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
  (NullMeasurableSet (At s σ) markedLaw ∧ AEMeasurable (content s σ) (markedLaw.restrict (At s σ)) ∧
    ∀ i, AEMeasurable (fun p : MDuo => offPath s σ p.1 i) markedLaw) ∧
  ∀ (S : Finset (ℕ × Side × ℕ)) (F : ℕ × Side × ℕ → ℝ × Option S44.Duo → ℝ≥0∞) (G : ℝ × ℝ → ℝ≥0∞) (g : MDuo → ℝ≥0∞),
    (∀ i, Measurable (F i) ∧ ∀ l x (a : ℝ), 0 < a → F i (l, some (dilDuo a x)) = F i (l, some x)) → Measurable G →
    Measurable g → (∀ x u (a : ℝ), 0 < a → g (dilDuo a x, u / a) = g (x, u)) →
    let off := fun p : MDuo => (∏ i ∈ S, (offPath s σ p.1 i).elim 1 (F i)) * G (S41.sideLens 2 (content s σ p).1.1)
    ∫⁻ p in At s σ, off p * g (content s σ p) ∂markedLaw = ∫⁻ p in At s σ, off p * refreshCell g (content s σ p) ∂markedLaw

/-! ## Comparison of two surfaces (HU5 with a hole; deterministic) -/

/-- **One cut**: two cut surfaces with the same pieces but one, which agree outside a hole in this one, agree outside the image of the hole, together with
their loops, and points on the edge of the hole correspond.
from: `S41.U4_outside`, that is, `P439.outside` with its map `psi`, which carries every piece to its partner and is a homeomorphism up to the curve
(`P439Way`, `P439Glue`); loops: `SplitLoops`. -/
def E2_paste : Prop := ∀ (x y : Decor) (c c' : Curve) (d e : Side → CutData) (Δ Δ' : Side → ℕ → LoopCollection),
  S41.IsCut 2 (S41.Cut.raw (x.1, c)) d → S41.IsCut 2 (S41.Cut.raw (y.1, c')) e →
  S41.Weldable2 (S41.Cut.weld (x.1, c) d) → S41.Weldable2 (S41.Cut.weld (y.1, c') e) → S41.PairRem H c.finiteTrace c'.finiteTrace →
  SplitLoops x.2 d Δ → SplitLoops y.2 e Δ' → ∀ (s : Side) (m : ℕ), ((d s).out m).isSome →
  (∀ t j, (((d t).out j).isSome ↔ ((e t).out j).isSome) ∧ lab (d t).out j = lab (e t).out j ∧
    ((t, j) ≠ (s, m) → ((d t).out j).isSome → SameDecor (fieldAt (d t).out j, Δ t j) (fieldAt (e t).out j, Δ' t j))) →
  ∀ (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ), ξ ∈ S41.closedH → ξ' ∈ S41.closedH →
    DMatch (fieldAt (d s).out m, Δ s m) (fieldAt (e s).out m, Δ' s m) K K' ξ ξ' φ →
    Clear x.2 (S41.inSurface ((d s).piece m) K) → Clear y.2 (S41.inSurface ((e s).piece m) K') →
    ∃ ψ, DMatch x y (S41.inSurface ((d s).piece m) K) (S41.inSurface ((e s).piece m) K')
      (localCoord ((d s).piece m).F ξ) (localCoord ((e s).piece m).F ξ') ψ

/-- **All cuts of a round**: two surfaces with the same way to a disk, the same other pieces, and disks which agree outside a hole, agree outside
the image of the hole.
from: E2_paste, induction from the last line to the trunk; loops are disjoint, so no loop crosses the hole. -/
def E2_tree : Prop := ∀ (R : Reader), Reads R → ∀ 𝒞 : Set (Set ℂ), S41.RemClass 𝒞 → ∀ (x y : S44.Duo) (s : Side) (σ : List ℕ), σ ≠ [] →
  GoodPath R 𝒞 s σ x → GoodPath R 𝒞 s σ y → (∀ i, SameOff (offPath s σ x i) (offPath s σ y i)) →
  ∀ v v', S44.cell s x σ = some v → S44.cell s y σ = some v' → ∀ (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ), StartHole σ.length K K' ξ ξ' →
    DMatch (v.duo.1, R.cell s σ.length v.duo) (v'.duo.1, R.cell s σ.length v'.duo) K K' ξ ξ' φ →
    ∃ ψ, DMatch (x.1, R.disk x) (y.1, R.disk y) (inNode v K) (inNode v' K') (localCoord v.chart ξ) (localCoord v'.chart ξ') ψ

/-- **New marks**: surfaces which agree outside a compact hole still do so when one mark is moved by the same length in both.
from: `P439.corr_real` (points at equal lengths correspond), `P439Infinity`, definitions of `S41.moveStart`, `S41.moveEnd`. -/
def E2_remark : Prop := ∀ (x y x' y' : Decor) (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ), FineLengths x.1 → FineLengths y.1 →
  IsCompact K → K ⊆ H → IsCompact K' → K' ⊆ H → ξ ∈ H → ξ' ∈ H → DMatch x y K K' ξ ξ' φ →
  ∀ (e : Bool) (s : Side) (b : ℝ), 0 < b → ENNReal.ofReal b < S41.len 2 s x.1 → Moved e s b x x' → Moved e s b y y' →
    SeenMoved e s b x.1 x'.1 → SeenMoved e s b y.1 y'.1 →
    ∀ η η' : ℂ, markMove e s b x.1 (pt η) = pt ξ → markMove e s b y.1 (pt η') = pt ξ' →
    ∃ ψ, DMatch x' y' (flat (markMove e s b x.1 ⁻¹' (pt '' K))) (flat (markMove e s b y.1 ⁻¹' (pt '' K'))) η η' ψ

/-- **Back to the disk**: if two surfaces agree outside the closed insides of two loops, then the outsides of these loops in the charts of S49DefsCut are equal.
from: uniqueness of ring charts (Schwarz reflection, automorphisms of a ring), Carathéodory for the edge; simple loops with equal traces are equal. -/
def E2_ring : Prop := ∀ (x y : Decor) (K K' : Set ℂ) (ξ ξ' w w' : ℂ) (φ : ℂ → ℂ), FineLengths x.1 → FineLengths y.1 →
  x.2.IsSimpleDisjoint → y.2.IsSimpleDisjoint → (∀ i : Occurrence x.2, (occurrenceLoop i).trace ⊆ half) →
  (∀ i : Occurrence y.2, (occurrenceLoop i).trace ⊆ half) →
  IsCompact K → K ⊆ H → IsCompact K' → K' ⊆ H → w ∈ interior K → w' ∈ interior K' → DMatch x y K K' ξ ξ' φ →
  ∀ (L L' : Loop) (p p' : ℂ) (O O' : Rim) (I I' : Core), rootH w '' (flat L.trace) = frontier K → rootH w' '' (flat L'.trace) = frontier K' →
    rootH w p = ξ → rootH w' p' = ξ' →
    LoopHole pWin (pt 1) (discView w x).1 (discView w x).2 L p O I → LoopHole pWin (pt 1) (discView w' y).1 (discView w' y).2 L' p' O' I' → O = O'

/-! ## The first loop and all loops -/

/-- **The law of a cut is unique** in the marked disk or two-ended sphere. Arbitrary windows can have distinct prime ends at the same outer mark.
from: uniqueness of `RingChart` in these two windows, simple loops with equal traces are equal; atom-free length does not depend on the root. -/
def Cut_unique : Prop := ∀ (W : Window) (ρ : Sph),
  (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole) →
  ∀ (M : Measure (Fld W)) (ν : Measure LoopCollection) (N : Set (LoopCollection × Loop))
    (J J' : Measure (Rec W)), SFinite M → SFinite ν → CutLaw W ρ M ν N J → CutLaw W ρ M ν N J' → J = J'

/-- **The kinds of loops are measurable**, and in the unit disk every loop around 0 has a finite depth.
from: `P170Count`, `P170Maps` (method), local finiteness, S43.NestedDisk. -/
def E2_count : Prop := Measurable (counting around) ∧ (∀ n, Measurable (counting (aroundAt n))) ∧
  (∀ᵐ Γ ∂nest, Γ.IsSimpleDisjoint ∧ counting around Γ = Measure.sum fun n => counting (aroundAt n) Γ) ∧
  ∀ᵐ Γ ∂nest, ∀ n, ∃! L, counting (aroundAt n) Γ = Measure.dirac L

/-- **The cut exists**: the first loop around the mark can almost surely be cut at every point, with the same length from both sides.
from: `S41.C1`, `S41.C2` (seams, arc by arc), E2_loops, E2_reach, E2_success, `P291.cg_chart`, `P291.ag_chart` (all charts at once), E1_marks;
outside length dominates inside length; E1_loops and `S43.WholePlaneMobius` exchange the sides by inversion, giving equality. -/
def E2_hole : Prop := ∀ l : ℝ, 0 < l → ∀ᵐ x ∂(discLaw 2 l).prod nest,
  ∀ i : Occurrence x.2, (x.2, occurrenceLoop i) ∈ aroundAt 0 →
    ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole pWin (pt 1) x.1 x.2 (occurrenceLoop i) p O I

/-- **HE2 for the first loop**: the inside of the outermost loop around the mark is free, given the outside.
from: E2_marks, E2_reach, E2_loops, E2_free, E2_tree, E2_success, E2_hole, E2_ring, E2_count, E1_marks, E1_gauge, LoopNames,
`S44.Q14_beads`; `S41.Q3_reflect`, `S41.Q7_marks`, `S04.U4_3_charge_factor_repaired` supply SeenMoved for E2_remark (new marks).
`S41.C2` and `S44.Numbered` supply the last clause of GoodPath; `S41.LinesRemovable` (proved: `P302.linesRemovable`);
existence of the second surface: `S41.U4_many`. Sum over the number of rounds and the addresses (`InsideFree.sum`); sample a fresh ψ each round. -/
def E2_first : Prop := ∀ l : ℝ, 0 < l → ∃ J, DiskCut l (aroundAt 0) J ∧ InsideFree J

/-- **Loops are removable (HU6, U5)**: there is a class of locally regular closed curves, any two of which are a removable pair, which contains almost surely all loops.
Proof: a first loop is an arc of one line and an arc of the line before it (E2_loops), both good, up to their two common points, which are removable for a
homeomorphism; conformal images and deeper loops: `P302.Mild.image`; whole plane: the loops inside a larger loop.
from: `P302.ae_nice` (the lines), `P302.Nice.mild`, `P302.Mild.mono`, `Mild.part`, `Mild.image`, `Mild.pair_at` (P302WeldLocal; proved); E2_reach, E2_loops, E2_success,
LoopNames; `P614.Regular` exposes local mildness off countably many joining points, for mixed comparisons with SLE arcs in F2.
The way through `S45.GoodChord`, `S45.U1`, `S45.GoodPart`, `S45.GoodLocal`, `S45.GoodImage` is the older one and is not needed. -/
def LoopsRemovable : Prop := ∃ 𝒞 : Set (Set ℂ), (∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, S41.PairRem univ c c') ∧
  (∀ c ∈ 𝒞, P614.Regular c) ∧
  (∀ᵐ Γ ∂nest, ∀ i : Occurrence Γ, flat (occurrenceLoop i).trace ∈ 𝒞) ∧ ∀ᵐ Γ ∂whole, ∀ i : Occurrence Γ, flat (occurrenceLoop i).trace ∈ 𝒞

/-- **Two loops inside each other** (deterministic): the outside of an inner loop is a function of the outside of the outer loop and of the ring between them.
`a` is the chart of the inside of the outer loop.
from: `S41.PairRem` for the outer loop in the ring; `MoT.S15O1.field_unique`; uniqueness of ring charts. -/
def E2_next : Prop := ∀ (W : Window) (ρ : Sph), (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole) →
  ∀ (h h' : Fld W) (Γ Γ' : LoopCollection) (L L' M M' M₁ M₁' : Loop) (p p' q q' : ℂ) (O U U₁ U₁' : Rim) (I I' V V' V₁ V₁' : Core) (a a' : ℂ → ℂ),
  LoopHole W ρ h Γ L p O I → LoopHole W ρ h' Γ' L' p' O I' → LoopHole pWin (pt 1) I.1 I.2 M q U V → LoopHole pWin (pt 1) I'.1 I'.2 M' q' U V' →
  Charted I.1 → Charted I'.1 →
  (∃ i : Occurrence Γ, occurrenceLoop i = L) → (∃ i : Occurrence Γ', occurrenceLoop i = L') → Γ.IsSimpleDisjoint → Γ'.IsSimpleDisjoint →
  S41.PairRem univ (flat L.trace) (flat L'.trace) → S15O1.IsThin W (flat L.trace) → S15O1.IsThin W (flat L'.trace) →
  NegSobolev (1 / 8) h → NegSobolev (1 / 8) h' →
  RingChart 0 (inside L) (flat L.trace) p a → RingChart 0 (inside L') (flat L'.trace) p' a' →
  M₁.trace = pt '' (a '' flat M.trace) → M₁'.trace = pt '' (a' '' flat M'.trace) →
  LoopHole W ρ h Γ M₁ (a q) U₁ V₁ → LoopHole W ρ h' Γ' M₁' (a' q') U₁' V₁' → U₁ = U₁'

/-- **HE2 for all loops around the mark.**
from: E2_first for the inside of the loop of depth `n` (it is again `D°(m)` with `nest`), E2_hole, E1_charted, E2_next, LoopsRemovable, E2_count,
E1_marks, E1_gauge, LoopNames; `MoT.S15O1.ae_thin_chord`. -/
def E2_deep : Prop := ∀ l : ℝ, 0 < l → ∃ J, DiskCut l around J ∧ InsideFree J

end CriticalFK.S49
