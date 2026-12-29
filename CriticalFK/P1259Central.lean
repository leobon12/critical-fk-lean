import CriticalFK.P508Plan
import CriticalFK.P1253

/-! P1259: the balanced recursion of the original sphere started from a CENTRAL loop, as in
Lemma 10.7 and Corollary 5.19: a uniform link of the loops in the first nonempty window. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1259
open I01

/-- Both perimeters of the loop of `t` lie between `B/(m+1)` and `(m+1) B`; `t` has bit false. -/
def CentralFlag {n : ℕ} (c : ST1.F (ST4.size n)) (m : ℕ) (t : ST1.Flag (ST4.size n)) : Prop :=
  let M := ST1.representative c
  let L := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t
  t.2 = false ∧
    S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) (n+1) (S03.bluePerimeter M L) ∧
    S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) (n+1) (S03.redPerimeter M L)

def centralFlags {n : ℕ} (c : ST1.F (ST4.size n)) (m : ℕ) : List (ST1.Flag (ST4.size n)) :=
  (Finset.univ.filter (CentralFlag c m)).toList

/-- A uniform start in the first nonempty window; the root link if there is none.
The key `(3,[],1)` is read nowhere else. -/
def centralStart {n : ℕ} (x : FiniteSample n) : ST1.Flag (ST4.size n) :=
  if h : ∃ m, centralFlags x.1.1 m ≠ [] then
    let l := centralFlags x.1.1 (Nat.find h)
    l.getD ⌊x.2 (3,[],1) * l.length⌋₊ (ST1.root _,false)
  else (ST1.root _,false)

/-- Repaired `I01.rootBalancedCodes`: only the start of the marked loop is changed. -/
def rootBalancedCodes {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  let m := markedLoop ⟨n, x, centralStart x⟩
  match embeddedCut m with
  | none => []
  | some q => [
      (diskCode q.1.filling.2 (fun i => decide (augmentationSeed x.2 [0,0] i < 1/2)),q.1),
      (diskCode q.2.filling.2 (fun i => decide (augmentationSeed x.2 [0,1] i < 1/2)),q.2)]

def sphereBalancedCodes {n : ℕ} (x : FiniteSample n) :
    List (EmbeddedCode (ST1.representative x.1.1)) :=
  (rootBalancedCodes x).flatMap fun z =>
    (balancedNodes (z.1.nodes+1) z).filter (fun q => 0 < q.1.perimeter)

def sphereTrunks {n : ℕ} (x : FiniteSample n) : List S19.Trunk :=
  (sphereBalancedCodes x).map (originalTrunk x.1)

def coarseCount (n K M : ℕ) : Set (FiniteSample n) :=
  {x | ((sphereTrunks x).filter (fun t => t.band ≤ K)).length ≤ M}

/-- The text of `P508.Gap7` after the repair of the definition. -/
def Gap7 : Prop := I01.D10_2 → S19.P10_6 → S19.L10_7 →
  ∀ K : ℕ, ∀ η > 0, ∃ M : ℕ, ∀ᶠ n in atTop,
    finiteLaw n (coarseCount n K M)ᶜ ≤ ENNReal.ofReal η

/-- A central loop exists in a fixed window, with probability near one. -/
def CentralExists : Prop := ∀ η > 0, ∃ m : ℕ, ∀ᶠ n in atTop,
  ST1.sampleMeasure (ST4.size n) {y | centralFlags y.1 m = []} ≤ ENNReal.ofReal η

theorem centralStart_false {n : ℕ} (x : FiniteSample n) : (centralStart x).2 = false := by
  unfold centralStart
  split_ifs with h
  · dsimp only
    rw [List.getD_eq_getElem?_getD]
    cases he : (centralFlags x.1.1 (Nat.find h))[⌊x.2 (3,[],1) *
        (centralFlags x.1.1 (Nat.find h)).length⌋₊]? with
    | none => rfl
    | some t =>
      have ht := List.mem_of_getElem? he
      exact ((Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2).1
  · rfl

end CriticalFK.P1259
