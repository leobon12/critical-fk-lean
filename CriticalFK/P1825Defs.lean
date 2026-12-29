import CriticalFK.P1786Law
import CriticalFK.P1786Explicit
import CriticalFK.P1785Shape
import CriticalFK.P1291Paths
import CriticalFK.P1783Record

/-! P1825: one route to the nodes below the root of an entry which is not fresh. The tree T of the entry is compared with the
tree Q of a question to the same disk with finitely many small windows, one around each of the first labels of the entry. The node a
of T is found in Q at an address a' of the same length; the ranks can differ, since the end of the route of the question is
not controlled. Definitions only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559
open P1294 (Labels FirstLabel RankedJump jumpSize nodeLife nodePath nodeLabels nodeMarks)
open P1295 (nodePerim)
open P1786 (Zero anyLabels orderOf)

/-! ### Questions with finitely many windows -/

/-- A window, the number of a label of the entry in it, the number of the first label of the pool of the disk in it. -/
abbrev Plan := List ((ℚ × ℚ) × ℕ × ℕ)

/-- The tree of the question with source zero and these windows, read from the payload. -/
def asked (u : BlockPayload) (i : ℕ) (w : Plan) : S12.PrimaryInput := payloadTree u i (windowsCode (w.map (·.1)) + 1)

/-- The labels of the pool of the disk i itself. A question shows them at its root, whatever its windows are. -/
def own (u : BlockPayload) (i : ℕ) : Labels := anyLabels (asked u i [] [])

/-- The windows are shorter than ε and follow the labels `l` of the entry in their order; in each window lies a label of
the pool `lam` of the disk; labels of the entry which are left out are outside of the disk, up to ε. -/
structure Fit (ε : ℝ) (l lam : Labels) (w : Plan) : Prop where
  raw : (w.map (·.2.1)).Pairwise (· < ·)
  hit : (w.map (·.2.2)).Pairwise (· < ·)
  win : ∀ s ∈ w, (0 : ℝ) ≤ s.1.1 ∧ (s.1.2 : ℝ) ≤ 1 ∧ (s.1.2 : ℝ) - s.1.1 < ε ∧
    (∃ x, l s.2.1 = .inr x ∧ (s.1.1 : ℝ) < x ∧ x < s.1.2) ∧ ∃ y, lam s.2.2 = .inr y ∧ (s.1.1 : ℝ) < y ∧ y < s.1.2
  first : ∀ s ∈ w, ∀ j < s.2.2, ∃ y, lam j = .inr y ∧ (y < s.1.1 ∨ (s.1.2 : ℝ) < y)
  rest : ∀ s ∈ w, ∀ n < s.2.1, (∀ s' ∈ w, s'.2.1 ≠ n) → ∃ x, l n = .inr x ∧ 1 - ε < x

/-! ### Two nodes which belong to the same disk -/

/-- Both nodes continue a list. The routes make the same steps until time δ before the end of the first one; labels in one
window are close. All conditions are closed. -/
structure Soft (δ : ℝ) (w : Plan) (v v' : S12.PrimaryNode) : Prop where
  signs : (v.2.1, v.2.2.1) = (v'.2.1, v'.2.2.1)
  source : v.2.2.2.1 = 0 ∧ v'.2.2.2.1 = 0
  area : nodeArea (.inr v) = nodeArea (.inr v')
  perim : nodePerim (.inr v) = nodePerim (.inr v')
  route : ∀ s : ℝ≥0, (s : ℝ≥0∞) + ENNReal.ofReal δ < nodeLife v → P1291.Agreeing s (nodePath v, nodePath v', nodeLife v')
  labels : ∀ s ∈ w, ∃ x y, nodeLabels v s.2.1 = .inr x ∧ nodeLabels v' s.2.2 = .inr y ∧ |x - y| ≤ δ

/-- The node a of T and the node a' of Q belong to the same disk, and so do all nodes above them: up to a level r both continue a
list; at r a disk with a new source begins (its source is not near zero), from there on the trees are equal, ranks included.
The perimeters are not small. -/
def Matched (κ δ : ℝ) (w : Plan) (T Q : S12.PrimaryInput) (a a' : S12.Address) : Prop :=
  a'.length = a.length ∧ ∃ r, 1 ≤ r ∧ a'.drop r = a.drop r ∧ ∀ n, 1 ≤ n → n ≤ a.length →
    ∃ v v', T (a.take n) = .inr v ∧ Q (a'.take n) = .inr v' ∧
      (n < r → Soft δ w v v') ∧ (r ≤ n → v.2 = v'.2) ∧ (n = r → κ ≤ v'.2.2.2.1) ∧ κ ≤ nodePerim (.inr v')

/-- **The link of an entry with its payload.** The number K of windows comes first, then their size. Only the entry decides about
K, κ, ε, so two entries with one payload and one mode can use the same question. -/
def Link (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop :=
  ∀ a : S12.Address, a ≠ [] → ∀ δ : ℝ, 0 < δ → ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ κ : ℝ, 0 < κ ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ w : Plan, w.length = K → Fit ε e.2.2.1 (own u i) w → ∃ a', Matched κ δ w T (asked u i w) a a'

/-! ### Facts on one record -/

/-- A route with a target among its labels: start, sides before the end, sides near and after the end. -/
structure Run (v : S12.PrimaryNode) : Prop where
  start : ∃ j r, FirstLabel (nodeLabels v) j r ∧ nodePath v 0 = nodePerim (.inr v) • P1785.vec r
  up : ∀ t : ℝ≥0, (t : ℝ≥0∞) < nodeLife v → ∃ ρ > 0, P1291.Held (nodePath v) t ρ
  low : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ q : ℝ≥0, nodeLife v ≤ ((q + ρ : ℝ≥0) : ℝ≥0∞) →
    ∀ a : Fin 2, |nodePath v q a| ≤ ε

/-- What the tree of an entry satisfies by itself, at the nodes which continue its list: the child k has the size of the
jump of rank k; labels outside of the entry are outside; the order is the order of the positions; the route is regular. -/
structure Reg (e : EntryMode) (T : S12.PrimaryInput) : Prop where
  kids : ∀ b, Zero T b → ∀ v k v', T b = .inr v → T (b ++ [k]) = .inr v' →
    ∃ s, RankedJump (nodePath v) (nodeLife v) k s ∧ nodePerim (.inr v') = jumpSize (nodePath v) s
  out : ∀ b, b ≠ [] → Zero T b → ∀ v, T b = .inr v → ∀ m, e.2.2.1 m = .inr 1 → nodeLabels v m = .inr 1
  order : ∀ b, b ≠ [] → Zero T b → ∀ v, T b = .inr v → (nodeMarks v).2.2.2 = orderOf (nodeLabels v)
  run : ∀ b, b ≠ [] → Zero T b → ∀ v, T b = .inr v → Run v

/-- Numbers, source of the root, no node of perimeter zero. -/
structure Plain (T : S12.PrimaryInput) : Prop where
  number : P1294.Numbered T
  root : ∃ v, T [] = .inr v ∧ v.2.2.2.1 = 0
  pos : ∀ a, a ≠ [] → T a = .inl () ∨ 0 < nodePerim (T a)

/-- In the tree of one question two different children of one node have different perimeters, or both have perimeter 0. -/
def NoTies (i : ℕ) (u : BlockPayload) : Prop :=
  ∀ (w : Plan) (b : S12.Address) (k k' : ℕ), k ≠ k' →
    nodePerim (asked u i w (b ++ [k])) = nodePerim (asked u i w (b ++ [k'])) → nodePerim (asked u i w (b ++ [k])) ≤ 0

/-- Labels of the entry: positions in (0,1], infinitely many of them inside. Labels of the pool of the disk: irrational, dense, and
none is a label of the entry. -/
structure Spread (l lam : Labels) : Prop where
  inside : ∀ m, ∃ x, l m = .inr x ∧ 0 < x ∧ x ≤ 1
  many : ∀ n, ∃ m ≥ n, ∃ x, l m = .inr x ∧ x < 1
  real : ∀ j, ∃ y, lam j = .inr y ∧ Irrational y
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j y, lam j = .inr y ∧ a < y ∧ y < b
  apart : ∀ j m, lam j ≠ l m

/-- Everything which is used of one entry of one record. -/
structure Facts (i : ℕ) (u : BlockPayload) (e : EntryMode) (T : S12.PrimaryInput) : Prop where
  fresh : e.1 = true → ∀ a, a ≠ [] → payloadTree u i 0 a = T a
  plain : e.1 = false → Plain T
  reg : e.1 = false → Reg e T
  link : e.1 = false → Link i u e T
  ties : e.1 = false → NoTies i u
  spread : e.1 = false → Spread e.2.2.1 (own u i)

/-- A property of every entry which is not fresh, for almost every joint record. -/
def OnOld (S : ℕ → BlockPayload → EntryMode → S12.PrimaryInput → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c, c.Separable → ∀ (b : Fin c.blocks) i, ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false →
      S i (localInput c b x).1 ((localInput c b x).2 i) (continuation c b i x)

/-! ### The certificate of an entry in a finite map -/

section Finite
variable {k : ℕ} (x : FiniteSample k)

/-- A caller c which uses the list of the entry d. Steps are in units of the peeling time of P. Large rim; before its first label on the
rim, fewer than K labels of the list are on the rim of d; both sides are long until time θ before the end, one step more
included (so a question makes this step too). -/
structure Firm (P κ θ : ℝ) (K : ℕ) (d c : FanCaller (ST1.representative x.1.1)) : Prop where
  old : c.fresh = false
  start : c.sourceIndex = 0
  size : κ * P + 2 ≤ c.disk.filling.1
  first : ∃ n t, d.targetAt x n = some t ∧ t ∈ c.eligible ∧ (∀ m < n, ∀ s, d.targetAt x m = some s → s ∉ c.disk.boundary) ∧
    ((Finset.range n).filter fun m => ∃ s, d.targetAt x m = some s ∧ s ∈ d.disk.boundary).card < K
  held : ∀ (s : ℕ) e, (callerTrace x c)[s]? = some e → (s : ℝ) + θ * F05.peelingTime P ≤ (callerTrace x c).length →
    κ * P ≤ e.after.frame.lengths.left ∧ κ * P ≤ e.after.frame.lengths.right

/-- The callers on the way to a are firm as long as they use the list of d, and the next one is cut off earlier than time θ
before the end; the first caller with a new source has its source not near zero, and the way goes on below it through nodes
which are not small. -/
def Along (P κ θ : ℝ) (K : ℕ) (d : FanCaller (ST1.representative x.1.1)) : FanCaller (ST1.representative x.1.1) → List ℕ → Prop
  | c, [] => Firm x P κ θ K d c
  | c, i :: a => Firm x P κ θ K d c ∧ ∃ (s : ℕ) (e : PeelEvent (ST1.representative x.1.1)), (callerTrace x c)[s]? = some e ∧
      (s : ℝ) + 1 + θ * F05.peelingTime P ≤ (callerTrace x c).length ∧
      (callerChildren x c)[i]? = some (detachedCaller x c e) ∧
      (if (detachedCaller x c e).fresh = true then 0 < (detachedCaller x c e).disk.filling.1 ∧
          κ ≤ sourceSeed x.2 (detachedCaller x c e).disk.key ∧
          ∀ b, b <+: a → κ ≤ nodePerim (callerTree x (detachedCaller x c e) P 1 b)
        else Along P κ θ K d (detachedCaller x c e) a)

/-- The slots s and t of the rim of D are at most ε times the perimeter apart. -/
def Close (ε : ℝ) (D : EmbeddedDisk (ST1.representative x.1.1)) (s t : ℕ) : Prop :=
  |(D.boundary.idxOf s : ℝ) - D.boundary.idxOf t| ≤ ε * D.filling.1

/-- The first N labels of the list of d: at least K of them are on the rim of d, not near its slot 0; all slots near them are eligible
for d; and for every caller on the way to a which uses this list, the slots near a label are all on its rim or all not
on its rim, and its active slot is not among them. The bound of ε by the scale is wanted later. -/
structure Clear (P κ ε ρ : ℝ) (K N : ℕ) (d : FanCaller (ST1.representative x.1.1)) (a : List ℕ) : Prop where
  fine : ε ≤ κ
  small : ε * d.disk.filling.1 ≤ ρ * P
  many : K ≤ ((Finset.range N).filter fun m => ∃ s, d.targetAt x m = some s ∧ s ∈ d.disk.boundary).card
  inner : ∀ m < N, ∀ t ∈ d.disk.boundary, d.targetAt x m = some t →
    κ * d.disk.filling.1 ≤ d.disk.boundary.idxOf t ∧ (d.disk.boundary.idxOf t : ℝ) ≤ (1 - κ) * d.disk.filling.1 ∧
      ∀ s ∈ d.disk.boundary, Close x ε d.disk s t → s ∈ d.eligible
  apart : ∀ b, b <+: a → ∀ c, descendCaller x d b = some c →
    (∀ b', b' <+: b → ∀ c', descendCaller x d b' = some c' → c'.fresh = false) →
    ∀ m < N, ∀ t ∈ d.disk.boundary, d.targetAt x m = some t → ∀ s ∈ d.disk.boundary, Close x ε d.disk s t →
      s ≠ c.active ∧ (s ∈ c.disk.boundary ↔ t ∈ c.disk.boundary)

end Finite
end CriticalFK.P1825
