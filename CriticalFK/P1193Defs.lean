import CriticalFK.P564Along
import CriticalFK.P1230Slots
import CriticalFK.P909Data
import CriticalFK.P661J1

/-! P1193: the canonical tree of ONE entry (`P564.entryTree`), its law, and the first step of the exploration of an
entry with a FIXED list of labels: split, word, the modes of the detached disks, the root node. Definitions only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1193
open I01 P564

abbrev Word := S08.SideLengths × List F14.Step

/-- Law of the canonical tree of an entry of perimeter `n` with the mode `m`, in units of `P`. -/
def entryLaw (P : ℝ) (n : ℕ) (m : EntryMode) : Measure S12.PrimaryInput :=
  (freshDisk (some n)).map fun v => entryTree P v.1 v.2 m

/-- Finite entry data which converge to `(r, m, e)`. -/
structure Toward (P : ℕ → ℝ) (n : ℕ → ℕ) (m' : ℕ → EntryMode) (r : ℝ) (m : EntryMode) (e : EntryExtra) : Prop where
  scale : Tendsto P atTop atTop
  size : Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 r)
  mode : Tendsto m' atTop (𝓝 m)
  extra : Tendsto (fun j => entryExtra (m' j)) atTop (𝓝 e)

/-- Regular data of an entry which is present; the size plays no role. -/
def Reg (m : EntryMode) (e : EntryExtra) : Prop := RegularEntry (.inr 1) m e

/-- The nodes at finitely many addresses. -/
def look (I : Finset S12.Address) (t : S12.PrimaryInput) : I → Unit ⊕ S12.PrimaryNode := fun a => t a

/-- The nodes at depth `< d` have a limit law, which depends on the limit data only. -/
def Claim (d : ℕ) : Prop :=
  ∀ m e, Reg m e → ∀ r : ℝ, 0 < r → ∃ ν : Measure S12.PrimaryInput, IsProbabilityMeasure ν ∧
    ∀ P n m', Toward P n m' r m e → ∀ I : Finset S12.Address, (∀ a ∈ I, a.length < d) →
      ∀ f : (I → Unit ⊕ S12.PrimaryNode) →ᵇ ℝ,
        Tendsto (fun j => ∫ t, f (look I t) ∂entryLaw (P j) (n j) (m' j)) atTop (𝓝 (∫ t, f (look I t) ∂ν))

/-- The limit law of a fresh entry; the mode gives sign and direction of the root only. -/
def FreshLimit : Prop :=
  ∀ m : EntryMode, m.1 = true → ∀ r : ℝ, 0 < r → ∃ ν : Measure S12.PrimaryInput, IsProbabilityMeasure ν ∧
    ∀ (P : ℕ → ℝ) (n : ℕ → ℕ), Tendsto P atTop atTop → Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 r) →
      ∀ f : S12.PrimaryInput →ᵇ ℝ,
        Tendsto (fun j => ∫ t, f t ∂entryLaw (P j) (n j) m) atTop (𝓝 (∫ t, f t ∂ν))

/-! The first step at a fixed list. Slots are counted from the source; the slot `n` stands for a label outside. -/

def slotOf (n : ℕ) : Unit ⊕ ℝ → ℕ
  | .inl _ => n
  | .inr r => min ⌊r * n⌋₊ n

/-- The first target: slot of the first label which is on the rim and not at the source; 0 if there is none. -/
def aim (n : ℕ) (m : EntryMode) : ℕ :=
  if h : ∃ j, 0 < slotOf n (m.2.2.1 j) ∧ slotOf n (m.2.2.1 j) < n then slotOf n (m.2.2.1 (Nat.find h)) else 0

def splitAt (n : ℕ) (m : EntryMode) : S08.SideLengths := ⟨aim n m - 1, n - aim n m - 1⟩

/-- The word of the root: a peeling with the split of the first target. -/
def rootLaw (n : ℕ) (m : EntryMode) : Measure Word :=
  (S08.peelingSequenceLaw (splitAt n m)).map fun s => (splitAt n m, S48.stopWord s)

/-- Side of a slot of the root, and its number on this side, counted from the target (inverse of `P1230.place`). -/
def spot (b : S08.SideLengths) (s : ℕ) : Option (F14.Side × ℕ) :=
  if 0 < s ∧ s ≤ b.left then some (.left, b.left - s)
  else if b.left + 2 ≤ s ∧ s < b.perimeter then some (.right, s - (b.left + 2)) else none

/-- Slot of the detached disk `i` at which the slot `s` of the root is found, if it is there (`P1230.keeps_iff`,
`P799.BridgeBoundaries`). -/
def childSpot (q : Word) (i s : ℕ) : Option ℕ :=
  match spot q.1 s, q.2[i]?, S08.runLengths q.1 (q.2.take i) with
  | some (a, h), some (.bridge a' j), some d =>
    if a = a' ∧ d.get a - j ≤ h ∧ h < (P1230.kept q.1 q.1 q.2 i).get a then
      some (match a with | .left => d.left - 1 - h | .right => h - (d.right - j)) else none
  | _, _, _ => none

/-- Sign and direction of a detached disk with a new source. -/
def signOf (q : Word) (i : ℕ) : Bool × Bool :=
  match q.2[i]? with
  | some (.face s _) => (true, decide (s = .right))
  | _ => (false, false)

/-- Mode of the caller of the detached disk `i`. -/
def childMode (n : ℕ) (m : EntryMode) (q : Word) (i : ℕ) : EntryMode :=
  let k := P909.sizeAt q i
  let p := fun j => childSpot q i (slotOf n (m.2.2.1 j))
  if ∃ j, (p j).isSome then
    (false, (false, false), (fun j => .inr ((p j).elim 1 fun s => (s : ℝ) / k)),
      fun j => .inr (if (p j.unpair.1).getD k ≤ (p j.unpair.2).getD k then 0 else 1))
  else (true, signOf q i, freshMode.2.2)

/-- Perimeter of what is left at the end. -/
def survivor (q : Word) : ℕ := ((S08.runLengths q.1 q.2).map S08.SideLengths.perimeter).getD 0

/-- The root node of an inherited entry of volume `V`. -/
def rootNode (P : ℝ) (n : ℕ) (m : EntryMode) (q : Word) (V : ℕ) : S12.PrimaryNode :=
  (Encodable.encode ([] : List ℕ), false, false, 0, ENNReal.ofReal (q.2.length / F05.peelingTime P),
    ENNReal.ofReal (pairAreaUnit P * V), P661.sidesPath P (fun i => (S08.runLengths q.1 (q.2.take i)).getD q.1),
    (fun j => .inr ((slotOf n (m.2.2.1 j) : ℝ) / n)),
    fun j => .inr (if slotOf n (m.2.2.1 j.unpair.1) ≤ slotOf n (m.2.2.1 j.unpair.2) then 0 else 1))

/-- A node with the number of its address. -/
def rebirth (a : List ℕ) : Unit ⊕ S12.PrimaryNode → Unit ⊕ S12.PrimaryNode :=
  Sum.map id fun x => (Encodable.encode a, x.2)

/-- What the first step says about a disk `x`, its word `q` and its detached disks `y`; for the ranks `i` which exist. -/
def Splits (n : ℕ) (m : EntryMode) (x : S08.Filling × Seeds) (q : Word) (y : ℕ → S08.Filling × Seeds) : Prop :=
  (∑ i ∈ Finset.range q.2.length, S03.diskVolume (y i).1.2 ≤ S03.diskVolume x.1.2) ∧
  ∀ P : ℝ, entryTree P x.1 x.2 m [] = .inr (rootNode P n m q (S03.diskVolume x.1.2)) ∧
    ∀ i, i < q.2.length → survivor q < P909.sizeAt q (P909.pick q i) → ∀ a : List ℕ,
      entryTree P x.1 x.2 m (i :: a) = rebirth (i :: a)
        (entryTree P (y (P909.pick q i)).1 (y (P909.pick q i)).2 (childMode n m q (P909.pick q i)) a)

/-- Given the word, the detached disks are fresh, with fresh tapes; their modes are read from word and labels. -/
def FiniteBranch : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m : EntryMode, m.1 = false → 0 < aim n m →
    ∃ Q : Measure ((S08.Filling × Seeds) × Word × (ℕ → S08.Filling × Seeds)), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = freshDisk (some n) ∧
      Q.map Prod.snd = (rootLaw n m).bind (fun q =>
        (Measure.infinitePi fun i => freshDisk (some (P909.sizeAt q i))).map (Prod.mk q)) ∧
      ∀ᵐ v ∂Q, Splits n m v.1 v.2.1 v.2.2

/-- The words converge to the corner path at the split `u`; the detached disk of rank `i` has a limit size and a
limit mode, which is regular and a function of the path. -/
def RootLimit : Prop :=
  ∀ m e, Reg m e → m.1 = false → ∃ u ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ → S07.CornerPath → EntryMode × EntryExtra,
    (∀ i, AEMeasurable (K i) (S07.cornerLaw (u, 1 - u))) ∧
    (∀ᵐ v ∂S07.cornerLaw (u, 1 - u), ∀ i, 0 < S07.jumpSize v (S48.bySize v i) ∧ Reg (K i v).1 (K i v).2) ∧
    ∀ (n : ℕ → ℕ) (m' : ℕ → EntryMode), Tendsto n atTop atTop → Tendsto m' atTop (𝓝 m) →
      Tendsto (fun j => entryExtra (m' j)) atTop (𝓝 e) →
      (∀ᶠ j in atTop, 0 < aim (n j) (m' j)) ∧
      ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∃ Q : Measure ((ℕ → Word) × S07.CornerPath), IsProbabilityMeasure Q ∧
        (∀ j, Q.map (fun z => z.1 j) = rootLaw (n (ι j)) (m' (ι j))) ∧ Q.map Prod.snd = S07.cornerLaw (u, 1 - u) ∧
        ∀ᵐ z ∂Q, (∀ ε > 0, ∀ᶠ j in atTop, S48.PathNearLate ε (n (ι j)) (z.1 j).1 (z.1 j).2 z.2) ∧
          ∀ i, (∀ᶠ j in atTop, i < (z.1 j).2.length ∧
              survivor (z.1 j) < P909.sizeAt (z.1 j) (P909.pick (z.1 j) i)) ∧
            Tendsto (fun j => (P909.sizeAt (z.1 j) (P909.pick (z.1 j) i) : ℝ) / n (ι j)) atTop
              (𝓝 (S07.jumpSize z.2 (S48.bySize z.2 i))) ∧
            Tendsto (fun j => childMode (n (ι j)) (m' (ι j)) (z.1 j) (P909.pick (z.1 j) i)) atTop (𝓝 (K i z.2).1) ∧
            Tendsto (fun j => entryExtra (childMode (n (ι j)) (m' (ι j)) (z.1 j) (P909.pick (z.1 j) i))) atTop
              (𝓝 (K i z.2).2)

/-- Limit law of the area of a disk of length 1, in the unit of `pairAreaUnit` (`S03.E3_7`). -/
def areaLaw : Measure ℝ≥0∞ := S03.exponentialLaw.map fun u => ENNReal.ofReal (1 / u)

/-- At EVERY split the areas of the pieces add up to the area of the disk, in law. -/
def SplitArea : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1,
    let μ := (S07.cornerLaw (u, 1 - u)).prod (Measure.infinitePi fun _ : ℕ => areaLaw)
    let F := fun q : S07.CornerPath × (ℕ → ℝ≥0∞) =>
      ∑' i, ENNReal.ofReal (S07.jumpSize q.1 (S48.bySize q.1 i) ^ 2) * q.2 i
    AEMeasurable F μ ∧ μ.map F = areaLaw

end CriticalFK.P1193
