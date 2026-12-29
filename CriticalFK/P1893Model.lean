import CriticalFK.P1893Surgery
import CriticalFK.P1923Defs
import CriticalFK.P1645Defs
import CriticalFK.P1647Defs
import CriticalFK.P1921Back

/-! P1893. The words of the plan for the surgery: typical scales (`Generic`), the finite data of a chart (`SameKind`), the marked readings of a
sequence of charts (`Seen`), regular sequences (`Firm`, `LooseSharp`). A "caller" is a disk of the exploration; it is a "reader" if a
request works on it (`P1302.readsTarget`), and "loose" if it is kept whole and inherits the target list of an earlier one. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1893
open I01 P1402
open P1302 (callers childStep readsTarget)
open P1751 (requests npart npMass)
open P1752 (spots)
open P965 (IsCut Fixed Sharp sourceAt targetAt BornAt jumpAt innerBefore low)

/-- Marks at the scale P with ranks up to the bound, on a chart without a statement on its code. -/
abbrev keyOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : RawChartKey c := rawChartKey c x P m
def codeAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : FiniteChartCode := finiteChartCode x P c.key.requests m c.groups
abbrev stp (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (t : MosaicTime) : ℕ :=
  requestStep x P (requests c) m a t

/-! ## Typical scales -/

/-- Least value of the side a of the path of sweep i up to its duration. -/
def runMin (s : ChartScales) (i : ℕ) (a : Fin 2) : ℝ := sInf ((fun t : ℝ≥0 => s.2.2 i t a) '' {t | (t : ℝ) ≤ s.2.1 i})

/-- The cutoffs of the jump requests, in units of P. -/
def jumpCutoffs (c : FiniteChartCode) : Set ℚ :=
  {ε | ∃ r ∈ requests c, (∃ a, r = .bridge a ε ∨ r = .face a ε) ∨ ∃ a t u, r = .chunk a ε t u}

/-- Scales without accidental relations. -/
structure Generic (c : FiniteChartCode) (s : ChartScales) : Prop where
  /-- first coordinates and side minima of the sweeps have no relation with integer coefficients and a rational constant -/
  sizes : ∀ (w : Fin c.firsts → ℤ) (e : Fin c.key.schema.sweeps → Fin 2 → ℤ), (w ≠ 0 ∨ e ≠ 0) → ∀ q : ℚ,
    ∑ i, (w i : ℝ) * s.1 i + ∑ i, ∑ a, (e i a : ℝ) * runMin s i a ≠ q
  times : ∀ e : Fin c.key.schema.sweeps → ℤ, e ≠ 0 → ∀ q : ℚ, ∑ i, (e i : ℝ) * s.2.1 i ≠ q
  long : ∀ i < c.key.schema.sweeps, 0 < s.2.1 i
  /-- no jump at the end of a sweep, none exactly at a cutoff (cutoffs of the requests: unit P; cutoffs in the names of the callers: unit
  length of the central ring) -/
  leaps : ∀ i < c.key.schema.sweeps, ∀ (a : Fin 2) (t : ℝ≥0), ((t : ℝ) = s.2.1 i → P1923.leap (s.2.2 i) a t = 0) ∧
    ((t : ℝ) ≤ s.2.1 i → (∀ ε ∈ jumpCutoffs c, 0 < ε → |P1923.leap (s.2.2 i) a t| ≠ ε) ∧
      ∀ κ ∈ P1923.cutoffs c, |P1923.leap (s.2.2 i) a t| ≠ κ * P1923.lin c (P1923.centralForm c) s)

/-! ## Finite data -/

/-- Two charts have the same ranks, the same sides of the designated jumps, the same births, the same order of all cuts of a clock, and each
child leaves its parent at the jump of the same request. -/
structure SameKind (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (m' : MosaicMarks) (y : PalmSample) : Prop where
  rank : m'.2 = m.2
  side : (H22.layout c P' m' y).map Prod.fst = (H22.layout c P m x).map Prod.fst
  birth : ∀ a ∈ callers c, poolBirth y a = poolBirth x a
  order : ∀ a ∈ callers c, ∀ t u, IsCut c.key.requests a t → IsCut c.key.requests a u →
    (stp c P' m' y a t < stp c P' m' y a u ↔ stp c P m x a t < stp c P m x a u)
  child : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∀ i < (requests c).length,
    (childStep y b = designatedStep y P' (requests c) m' b.dropLast i ↔ childStep x b = designatedStep x P (requests c) m b.dropLast i)

variable {c : FiniteChartCode} {P P' P'' : ℝ} {m m' m'' : MosaicMarks} {x y z : PalmSample}

theorem SameKind.refl (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : SameKind c P m x P m x :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => .rfl, fun _ _ _ _ _ _ => .rfl⟩
theorem SameKind.symm (h : SameKind c P m x P' m' y) : SameKind c P' m' y P m x :=
  ⟨h.rank.symm, h.side.symm, fun a ha => (h.birth a ha).symm, fun a ha t u ht hu => (h.order a ha t u ht hu).symm,
    fun b hb h1 h2 i hi => (h.child b hb h1 h2 i hi).symm⟩
theorem SameKind.trans (h : SameKind c P m x P' m' y) (h' : SameKind c P' m' y P'' m'' z) : SameKind c P m x P'' m'' z :=
  ⟨h'.rank.trans h.rank, h'.side.trans h.side, fun a ha => (h'.birth a ha).trans (h.birth a ha),
    fun a ha t u ht hu => (h'.order a ha t u ht hu).trans (h.order a ha t u ht hu),
    fun b hb h1 h2 i hi => (h'.child b hb h1 h2 i hi).trans (h.child b hb h1 h2 i hi)⟩

/-! ## Sequences of charts -/

/-- The marked readings of a sequence of charts at the caller n, as integers; the text of `P1645.Seen` for marks which change with j. Side
minima and source are read at readers only: the source and the target of a disk which is kept whole are not controlled. -/
inductive Seen (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) : S12.Address → (ℕ → ℤ) → Prop
  | const (n) (k : ℤ) : Seen c Q M X n fun _ => k
  | rim (n) : Seen c Q M X n fun j => P965.rimLen (X j) n
  | low {n t u} (s : F14.Side) : readsTarget c n → IsCut c.key.requests n t → IsCut c.key.requests n u →
      Seen c Q M X n fun j => (low (X j) n (stp c (Q j) (M j) (X j) n t) (stp c (Q j) (M j) (X j) n u) s : ℤ)
  | source {n} : readsTarget c n → Seen c Q M X n fun j => sourceAt (X j) n
  | sub {n y y'} : Seen c Q M X n y → Seen c Q M X n y' → Seen c Q M X n fun j => y j - y' j
  | congr {n y y'} : Seen c Q M X n y → y =ᶠ[atTop] y' → Seen c Q M X n y'
  | up {n n' i y} : Seen c Q M X n y →
      (∀ᶠ j in atTop, ∃ z e s k, BornAt (X j) (Q j) c.key.requests (M j) n n' i z e ∧ e.step = .bridge s k) → Seen c Q M X n' y
  | slice {n i ε a b t} {N : ℕ → ℕ} : (requests c)[i]? = some (.chunk n ε a b) → (t = a ∨ t = b) →
      (∀ᶠ j in atTop, ∃ z e s runs, jumpAt (X j) (Q j) c.key.requests (M j) n i z e ∧ e.step = .face s runs ∧ N j = runs.length) →
      Seen c Q M X n fun j => ⌊(N j : ℝ) * mosaicTime (M j) t⌋₊
  | blue {a b t} : .central a b ∈ requests c → (t = a ∨ t = b) → Seen c Q M X [] fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) t⌋₊
  | red {a b t} : .central a b ∈ requests c → (t = a ∨ t = b) →
      Seen c Q M X [0] fun j => innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) t⌋₊
  | inner {n n' i ε a b t} {y : ℕ → ℤ} : (requests c)[i]? = some (.chunk n ε a b) → (t = a ∨ t = b) →
      (∀ᶠ j in atTop, ∃ z e s runs, BornAt (X j) (Q j) c.key.requests (M j) n n' i z e ∧ e.step = .face s runs ∧
        y j = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime (M j) t⌋₊) → Seen c Q M X n' y

/-- All that the ports and transports use of a sequence of charts, but for the targets of the loose callers. -/
structure Firm (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) : Prop where
  scale : Tendsto Q atTop atTop
  draft : ∀ j, 1 < Q j ∧ Draft c (Q j) (M j) (X j)
  alike : ∀ i j, SameKind c (Q i) (M i) (X i) (Q j) (M j) (X j)
  /-- each reading is constant from some index on or of the order of the scale -/
  tame : ∀ n ∈ callers c, ∀ y, Seen c Q M X n y → P1645.Tame Q y
  large : ∀ n, readsTarget c n → ∀ t u, IsCut c.key.requests n t → IsCut c.key.requests n u →
    (∀ j, stp c (Q j) (M j) (X j) n t ≤ stp c (Q j) (M j) (X j) n u) → ∀ s,
    Tendsto (fun j => (low (X j) n (stp c (Q j) (M j) (X j) n t) (stp c (Q j) (M j) (X j) n u) s : ℤ)) atTop atTop
  source : ∀ n, readsTarget c n → poolBirth (X 0) n = n →
    Tendsto (fun j => sourceAt (X j) n) atTop atTop ∧ Tendsto (fun j => P965.rimLen (X j) n - sourceAt (X j) n) atTop atTop
  /-- whether the active slot at one cut was there at another cut -/
  tops : ∀ n, readsTarget c n → ∀ t u s, IsCut c.key.requests n t → IsCut c.key.requests n u →
    Fixed fun j => P1647.OldTop (X j) (Q j) c.key.requests (M j) n t u s

/-- The target of a loose caller keeps its distance from each marked reading, or goes away from it. -/
def LooseSharp (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) : Prop :=
  ∀ n, Loose c (X 0) n → ∀ y, Seen c Q M X n y → Sharp fun j => targetAt (X j) n - y j

/-- Charts with good keys whose scales tend to s. -/
structure Approach (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (s : ChartScales)
    (J : ℕ → ℕ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) : Prop where
  late : Tendsto J atTop atTop
  good : ∀ i, boundedChartMarks c bound (M i) ∧ Draft c (P (J i)) (M i) (X i) ∧ KeyFine c (P (J i)) (keyOf c (P (J i)) (M i) (X i)) ∧
    ok (J i) (keyOf c (P (J i)) (M i) (X i))
  near : Tendsto (fun i => keyScales c (P (J i)) (keyOf c (P (J i)) (M i) (X i))) atTop (𝓝 s)

/-- Two sequences in turn. -/
def inter {α : Type*} (f g : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then f (n / 2) else g (n / 2)

/-- A statement on all usual keys near each typical scale. -/
def Near (c : FiniteChartCode) (P : ℕ → ℝ) (S : ℕ → RawChartKey c → Prop) : Prop :=
  ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s → ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ k,
    KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V → S j k

end CriticalFK.P1893
