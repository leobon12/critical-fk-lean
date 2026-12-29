import CriticalFK.S49DefsCut
import CriticalFK.S44DefsNest
import CriticalFK.S41StatementsWeld

/-! S49, definitions 3 (packets HE1, HE2): the cuts which lead from the boundary of a marked disk to the first loop around the mark.

One ROUND: put two typical marks on the boundary and cut by the trunk and the lines in its beads (tree of S44) until the mark `w` is in a
disk of the tree (`S44.cell`). If its value is ±2λ (even level), its boundary is the outermost loop around `w`. If its value is 0 (odd level) it is a
critical disk without a loop around the mark so far: next round in it. A disk of value 0 shares an arc with the old boundary, so its outside
is not a ring. Therefore the rounds are followed in the half-plane, by comparison of two surfaces which agree outside a hole
(`DMatch`, from `S41.OutsideMatch`); ring charts come in only for the loop at the end (`E2_ring`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-! ## Surfaces on the half-plane with loops -/

/-- Field on `ℍ` (marks 0, ∞) with loops in the closed half-plane. -/
abbrev Decor := HField × LoopCollection

/-- The surface `x` in the chart `z ↦ a z`. -/
def dilDuo (a : ℝ) (x : S44.Duo) : S44.Duo := (chg 2 hWin (mulChart a) x.1, pullAdd hWin (mulChart a) (fun _ => 0) x.2)
/-- Same surface up to a dilation: `S44.DuoInvariant` tests do not separate them. -/
def SameDuo (x y : S44.Duo) : Prop := ∃ a : ℝ, 0 < a ∧ y = dilDuo a x
def SameDecor (x y : Decor) : Prop := ∃ a : ℝ, 0 < a ∧ y.1 = chg 2 hWin (mulChart a) x.1 ∧ LoopsBy (dilation a) univ univ x.2 y.2

/-- The loops `Γ` together with the boundary of the half-plane, which is the loop of a disk of value ±2λ. -/
def WithEdge (Γ Δ : LoopCollection) : Prop := ∃ b : Option (Occurrence Γ) ≃ Occurrence Δ,
  (∀ i, occurrenceLoop (b (some i)) = occurrenceLoop i) ∧ (occurrenceLoop (b none)).IsSimple ∧ (occurrenceLoop (b none)).trace = frontier half
def withEdge (Γ : LoopCollection) : LoopCollection := Classical.epsilon (WithEdge Γ)

/-- All lengths are positive, finite, without atoms, with full support. -/
def FineLengths (h : HField) : Prop := ∀ s, 0 < S41.len 2 s h ∧ S41.len 2 s h < ⊤ ∧ diffuseSupport (Ioi 0) (S41.bank 2 h s)

/-! ## Two surfaces which agree outside a hole -/

/-- Real points at the same length from 0 on the same ray. -/
def RealMates (h h' : HField) (ξ ξ' : ℂ) : Prop := (ξ = 0 ∧ ξ' = 0) ∨ ∃ (s : Side) (x x' : ℝ), 0 < x ∧ 0 < x' ∧
  ξ = ((s.sign * x : ℝ) : ℂ) ∧ ξ' = ((s.sign * x' : ℝ) : ℂ) ∧ S41.bank 2 h s (Ioc 0 x) = S41.bank 2 h' s (Ioc 0 x')

/-- Every loop is outside or contained in the hole. -/
def Clear (Γ : LoopCollection) (K : Set ℂ) : Prop := ∀ i : Occurrence Γ,
  flat (occurrenceLoop i).trace ⊆ S41.closedH \ K ∨ flat (occurrenceLoop i).trace ⊆ K

/-- `φ` carries the surface `x` with its loops outside `K` to `y` outside `K'`, and the point `ξ` of the edge of `K` to `ξ'`. -/
structure DMatch (x y : Decor) (K K' : Set ℂ) (ξ ξ' : ℂ) (φ : ℂ → ℂ) : Prop where
  surf : S41.OutsideMatch x.1 y.1 K K' φ
  loops : ∃ e : {i : Occurrence x.2 // flat (occurrenceLoop i).trace ⊆ S41.closedH \ K} ≃
      {i : Occurrence y.2 // flat (occurrenceLoop i).trace ⊆ S41.closedH \ K'},
    ∀ i, flat (occurrenceLoop (e i).1).trace = φ '' flat (occurrenceLoop i.1).trace
  clear : Clear x.2 K ∧ Clear y.2 K'
  root : Tendsto φ (𝓝[S41.closedH \ K] ξ) (𝓝 ξ') ∧ ((ξ ∈ H ∧ ξ' ∈ H) ∨ RealMates x.1 y.1 ξ ξ')

/-- The loops of a cut surface are the loops of its pieces, `Δ s m` those of the piece `m` on the side `s`. -/
def SplitLoops (Γ : LoopCollection) (d : Side → CutData) (Δ : Side → ℕ → LoopCollection) : Prop :=
  (∀ s m, ((d s).out m).isSome → LoopsBy ((d s).piece m).F (closure half) (closure ((d s).piece m).U) Γ (Δ s m)) ∧
  ∀ i : Occurrence Γ, ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (occurrenceLoop i).trace ⊆ closure ((d q.1).piece q.2).U

/-! ## The nodes of the tree with their loops -/

/-- The two canonical lists of a node of level `n` on the side `s` of the trunk, as in `S44.bead` and `S44.cell`. -/
def nodeLists (s : Side) (n : ℕ) (v : S44.Node) (t : Side) : CutData :=
  S44.cutList t (if n = 0 then t.opp else s.opp) v.duo (S44.nodeLine s n v.duo.2)
/-- The piece `k` of such a list. -/
def pieceDuo (d : CutData) (x : S44.Duo) (k : ℕ) : S44.Duo := (fieldAt d.out k, S41.psiIn (d.piece k) x.2)

/-- A way to read the loops: in the disk of value 0 (`disk`), in the beads of level `n ≥ 1` on the side `s` (`bead`). -/
structure Reader where
  disk : S44.Duo → LoopCollection
  bead : Side → ℕ → S44.Duo → LoopCollection
namespace Reader
variable (R : Reader)
/-- ψ minus its value on a disk of level `n`. -/
def level (s : Side) (n : ℕ) (y : S44.Duo) : S44.Duo := (y.1, shift y.2 (-S44.cellValue s n))
/-- Loops in the closure of a disk of level `n ≥ 1`: on even levels its boundary is a loop, too. -/
def cell (s : Side) (n : ℕ) (y : S44.Duo) : LoopCollection :=
  if Even n then withEdge (R.disk (level s n y)) else R.disk (level s n y)
/-- Loops of a node of level `n`. -/
def node (s : Side) (n : ℕ) (y : S44.Duo) : LoopCollection := if n = 0 then R.disk y else R.bead s n y
/-- Loops of the piece `k` on the side `t` of a node. -/
def piece (s : Side) (n : ℕ) (v : S44.Node) (t : Side) (k : ℕ) : LoopCollection :=
  let y := pieceDuo (nodeLists s n v t) v.duo k
  if n = 0 then R.bead t 1 y else if t = s then R.cell s n y else R.bead s (n + 1) y
end Reader

/-- The loops of the half-plane in the disk with the mark `w` at 0 and the mark 0 at 1. -/
def pull (w : ℂ) (Γ : LoopCollection) : LoopCollection := Classical.epsilon (LoopsThrough (rootH w) IGBlueprint.D univ Γ)
def discView (w : ℂ) (x : Decor) : Core := (chg 2 pWin (rootH w) x.1, pull w x.2)

/-- **`R` reads the nested CLE4 of ψ.** In the chart of any mark `w` it is `nest`, independent of the field. -/
structure Reads (R : Reader) : Prop where
  meas : Measurable R.disk ∧ ∀ s n, Measurable (R.bead s n)
  dil : ∀ (x : S44.Duo) (a : ℝ), 0 < a → LoopsBy (dilation a) univ univ (R.disk x) (R.disk (dilDuo a x)) ∧
    ∀ s n, LoopsBy (dilation a) univ univ (R.bead s n x) (R.bead s n (dilDuo a x))
  law : ∀ w ∈ H, ∀ (F : HField → ℝ≥0∞) (G : LoopCollection → ℝ≥0∞), Measurable F → Measurable G →
    ∫⁻ x, F x.1 * G (pull w (R.disk x)) ∂S44.duoLaw = (∫⁻ x, F x.1 ∂S44.duoLaw) * ∫⁻ Γ, G Γ ∂nest
  split : ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.bead s x σ = some v → (R.node s σ.length v.duo).IsSimpleDisjoint ∧
    SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v) (R.piece s σ.length v)
  inside : ∀ᵐ x ∂S44.duoLaw, ∀ i : Occurrence (R.disk x), (occurrenceLoop i).trace ⊆ half

/-! ## The marked half-plane and the path to the mark -/

/-- `D_2` with ψ and a mark from the area. -/
abbrev MDuo := S44.Duo × ℂ
def markedLaw : Measure MDuo := S44.duoLaw.bind fun x => (S41.area 2 x.1).map (Prod.mk x)

/-- The mark is in the disk of the bead `σ`. -/
def At (s : Side) (σ : List ℕ) : Set MDuo := {p | ∃ v, S44.cell s p.1 σ = some v ∧ p.2 ∈ v.region}

/-- This disk: field, ψ minus its value, the mark, in the chart of the disk. -/
def content (s : Side) (σ : List ℕ) (p : MDuo) : MDuo := (S44.cell s p.1 σ).elim p fun v =>
  (Reader.level s σ.length v.duo, Function.invFunOn (localCoord v.chart) H p.2)

/-- The bead of level `n` on the way to `σ`. -/
def pathBead (s : Side) (σ : List ℕ) (x : S44.Duo) (n : ℕ) : Option S44.Node := S44.bead s x (σ.drop (σ.length - n))
/-- The piece `(n,t,k)` (level, side of the line, number) is on the way: the next bead, at the end the disk. -/
def OnPath (s : Side) (σ : List ℕ) (n : ℕ) (t : Side) (k : ℕ) : Prop :=
  if n < σ.length then t = (if n = 0 then s else s.opp) ∧ σ[σ.length - 1 - n]? = some k else t = s
/-- **Everything except the disk**: labels of all pieces along the way, and the surfaces of those which are not on the way. -/
def offPath (s : Side) (σ : List ℕ) (x : S44.Duo) (i : ℕ × Side × ℕ) : Option (ℝ × Option S44.Duo) :=
  if σ.length < i.1 then none else (pathBead s σ x i.1).bind fun v =>
    let d := nodeLists s i.1 v i.2.1
    (d.out i.2.2).map fun p => (p.1, if OnPath s σ i.1 i.2.1 i.2.2 then none else some (pieceDuo d v.duo i.2.2))

/-- Equal labels and the same surfaces. -/
def SameOff (u u' : Option (ℝ × Option S44.Duo)) : Prop := (u = none ∧ u' = none) ∨
  ∃ l z z', u = some (l, z) ∧ u' = some (l, z') ∧ ((z = none ∧ z' = none) ∨ ∃ y y', z = some y ∧ z' = some y' ∧ SameDuo y y')

/-- The way to `σ` exists, its lines have traces in `𝒞` and cut well, the loops split. -/
def GoodPath (R : Reader) (𝒞 : Set (Set ℂ)) (s : Side) (σ : List ℕ) (x : S44.Duo) : Prop := ∀ n ≤ σ.length,
  ∃ v, pathBead s σ x n = some v ∧ let c := S44.nodeLine s n v.duo.2; let d := nodeLists s n v
    S41.IsCut 2 (S41.Cut.raw (v.duo.1, c)) d ∧ S41.Weldable2 (S41.Cut.weld (v.duo.1, c) d) ∧ c.finiteTrace ∈ 𝒞 ∧
    (R.node s n v.duo).IsSimpleDisjoint ∧ SplitLoops (R.node s n v.duo) d (R.piece s n v) ∧
    (n = σ.length → ∀ k, ((d s).out k).isSome → k = 0)

/-- A closed set of the chart of a vertex, seen in the first half-plane. -/
def inNode (v : S44.Node) (K : Set ℂ) : Set ℂ := flat (closure (v.chart '' (pt '' (K ∩ S41.closedH))))

/-- The two kinds of holes with which a round begins (its last disk): the whole disk, of value ±2λ, with its mark 0; or a compact hole inside. -/
def StartHole (n : ℕ) (K K' : Set ℂ) (ξ ξ' : ℂ) : Prop :=
  (Even n ∧ K = S41.closedH ∧ K' = S41.closedH ∧ ξ = 0 ∧ ξ' = 0) ∨ (IsCompact K ∧ K ⊆ H ∧ IsCompact K' ∧ K' ⊆ H ∧ ξ ∈ H)

/-- Mean over the marked disk `D_2` with the lengths `(left, right)` and ψ with zero boundary values. -/
def cellMean (q : ℝ × ℝ) (g : MDuo → ℝ≥0∞) : ℝ≥0∞ := S44.cellKernel 0 q fun y => ∫⁻ u, g (y, u) ∂S41.area 2 y.1
/-- Replace the disk by a fresh one with the same two lengths. -/
def refreshCell (g : MDuo → ℝ≥0∞) (p : MDuo) : ℝ≥0∞ :=
  gauge p.1.1 / cellMean (S41.sideLens 2 p.1.1) (fun p' => gauge p'.1.1) * cellMean (S41.sideLens 2 p.1.1) g

/-! ## New marks -/

/-- The change of chart of `S41.moveEnd` (`e = true`) and `S41.moveStart`. -/
def markMove (e : Bool) (s : Side) (b : ℝ) (h : HField) : SphereMap :=
  if e then exchange ∘ translate (S41.pointAt 2 s.opp ((S41.len 2 s h).toReal - b) (S41.turnField 2 h)) ∘ exchange
  else translate (S41.pointAt 2 s b h)

/-- Real-coordinate form of the change of chart of a moved mark. -/
def moveReal (e : Bool) (s : Side) (b : ℝ) (h : HField) (x : ℝ) : ℝ :=
  if e then -(-x⁻¹ + S41.pointAt 2 s.opp
    ((S41.len 2 s h).toReal - b) (S41.turnField 2 h))⁻¹
  else x + S41.pointAt 2 s b h

/-- The turned and moved charts read the original boundary length. -/
def SeenMoved (e : Bool) (s : Side) (b : ℝ) (h h' : HField) : Prop :=
  (S41.lenM 2 (S41.turnField 2 h)).map (fun x : ℝ => -x⁻¹) = S41.lenM 2 h ∧
  (S41.lenM 2 h').map (moveReal e s b h) = S41.lenM 2 h
/-- `x'` is `x` with one mark moved to the length `b` on the bank `s`. -/
def Moved (e : Bool) (s : Side) (b : ℝ) (x x' : Decor) : Prop :=
  x'.1 = (if e then S41.moveEnd 2 s b x.1 else S41.moveStart 2 s b x.1) ∧ LoopsBy (markMove e s b x.1) univ univ x.2 x'.2

/-! ## Checks -/

example (s : Side) (x : S44.Duo) (k : ℕ) : pathBead s [k] x 0 = some ⟨0, x, id⟩ := by simp [pathBead, S44.bead]
example (s : Side) (x : S44.Duo) (k j : ℕ) : pathBead s [k, j] x 1 = S44.bead s x [j] := by simp [pathBead]
example (s : Side) (x : S44.Duo) (k j : ℕ) : pathBead s [k, j] x 2 = S44.bead s x [k, j] := by simp [pathBead]
/-- On the first level the bead number `j` is on the way to `[k, j]`, on the second one the bead `k`. -/
example (s : Side) (k j m : ℕ) : OnPath s [k, j] 0 s m ↔ j = m := by simp [OnPath]
example (s : Side) (k j m : ℕ) : OnPath s [k, j] 1 s.opp m ↔ k = m := by simp [OnPath]
example (s : Side) (k j m : ℕ) (t : Side) : OnPath s [k, j] 2 t m ↔ t = s := by simp [OnPath]
/-- The beads of S44 are the pieces of `nodeLists`. -/
theorem bead_cons (s : Side) (x : S44.Duo) (k : ℕ) (σ : List ℕ) : S44.bead s x (k :: σ) = (S44.bead s x σ).bind fun v =>
    let t := if σ = [] then s else s.opp
    let d := nodeLists s σ.length v t
    (d.out k).map fun p => ⟨p.1, (p.2, S41.psiIn (d.piece k) v.duo.2), v.chart ∘ (d.piece k).F⟩ := by
  cases σ with
  | nil => rfl
  | cons a τ => simp [S44.bead, S44.Node.piece, nodeLists]

end CriticalFK.S49
