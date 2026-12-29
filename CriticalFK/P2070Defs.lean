import CriticalFK.P1995Plan
import CriticalFK.P1885Defs
import CriticalFK.P1884Base

/-! P2070: `P1995.Gap5` with the clause `cut` as a hypothesis (`TwinTypes`) and the notions for a PAIR of codes c, c' of the same form.
* `Mate`: addresses with the same place in the two lists of requests. `Kin`: what is known of the two codes; it is symmetric (`P2070Kin`).
* `SameExpr`: two row expressions which read corresponding coordinates; `TwinOn c c' f f'`: one symbolic expression gives f on all realizations of c and f' on all realizations of c'.
* `Near2`, `Twin2`, `SameAt2`, `Rims2`, …: the notions of P1801 for a realization of c and a realization of c'. For c' = c they are the old ones, by definition. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1801 (prts Work IsEnd OnceAll Comm Ports endAt adr)
open P1649 (On IsA)
open P965 (endOf)
open P1800 (labels)

/-! ### The repaired statement -/

/-- One cutoff in the names of all children of one caller: `P1629.NormalQ.cut`, for a list of requests. -/
def CutOnce (q : MosaicRequests) : Prop :=
  ∃ κ : S12.Address → ℚ, (∀ n, 0 < κ n) ∧ ∀ n s, P865.Occurs q (P873.child n s) → ∃ f ρ, s = P865.kid f (κ n) ρ

/-- **`P1995.Gap5`** in the form in which it is proved: the only clause of `Exact` which is needed is `cut`. -/
def TwinTypes : Prop := P1995.OnLinks fun x y z a _ _ e G m Γ => P1629.Normal e.1 → ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
  P1995.AtExact x y z a e G m Γ fun p ω' h' l' w₀ => CutOnce (mosaicRequests h') → ∀ w, P1995.mixed e ω' l' w₀ w ∉ N →
    ∀ c', P1995.Settled x y e.1 h' c' p (P1995.mixed e ω' l' w₀ w) → P1629.Normal c' ∧ c'.Separable ∧ ∀ b' : Fin c'.blocks, b'.val = e.2.val → P1856.SameLocal e ⟨c',b'⟩

/-- The installed text. -/
theorem gap5_of_types (h : TwinTypes) : CriticalFK.P1995.Gap5 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl hn
  obtain ⟨N5, m5, n5, o5⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl hn
  refine ⟨N5, m5, n5, ?_⟩
  filter_upwards [o5] with r h1
  filter_upwards [h1] with u h2 h3 h4 h' l' w₀ h5
  exact h2 h3 h4 h' l' w₀ h5 h5.cut

/-! ### Two codes of the same form -/

/-- The addresses a, a' stand at the same place in the requests of c and c'. -/
def Mate (c c' : FiniteChartCode) (a a' : S12.Address) : Prop :=
  ∃ (j : ℕ) (s s' : MosaicRequest) (n : ℕ), (reqs c)[j]? = some s ∧ (reqs c')[j]? = some s' ∧ n ≤ s.address.length ∧ a = s.address.take n ∧ a' = s'.address.take n

/-- **What is known of the two codes**, on all realizations. -/
structure Kin (c c' : FiniteChartCode) : Prop where
  normal : P1629.Normal c
  normal' : P1629.Normal c'
  form : P1995.SameForm (reqs c) (reqs c')
  groups : c'.groups = c.groups
  ports : c'.ports = c.ports
  rows : c'.rows = c.rows
  branches : c'.transports.map List.length = c.transports.map List.length
  steady : Steady c
  steady' : Steady c'
  once : ∀ x P m, c.Realized x P m → OnceAll c x P m
  once' : ∀ x P m, c'.Realized x P m → OnceAll c' x P m
  real : ∃ x P m, c.Realized x P m
  real' : ∃ x P m, c'.Realized x P m
  walk : ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → P1995.TwinWalk c x P m c' x' P' m'

/-! ### One expression for both codes -/

/-- Corresponding coordinates: the same key; for the source of a fresh caller the mate. Targets have no partner: no row reads them. -/
def MateKey (c c' : FiniteChartCode) : S12.CoordinateKey → S12.CoordinateKey → Prop
  | .freshMark b n, .freshMark b' n' => n = 0 ∧ n' = 0 ∧ ∃ a a', Mate c c' a a' ∧ b = Encodable.encode a ∧ b' = Encodable.encode a'
  | .freshMark _ _, _ => False
  | _, .freshMark _ _ => False
  | k, k' => k = k'

/-- Corresponding columns. -/
def Col (c c' : FiniteChartCode) (i : Fin c.key.schema.first.length) (i' : Fin c'.key.schema.first.length) : Prop :=
  MateKey c c' c.key.schema.first[i] c'.key.schema.first[i']

/-- The same expression in corresponding coordinates. -/
inductive SameExpr {d d' r r' : ℕ} (K : Fin d → Fin d' → Prop) : S12.SlotExpression d r → S12.SlotExpression d' r' → Prop
  | first {i i'} : K i i' → SameExpr K (.first i) (.first i')
  | discrepancy {i : Fin r} {i' : Fin r'} : i.val = i'.val → SameExpr K (.discrepancy i) (.discrepancy i')
  | unit (z : ℤ) : SameExpr K (.unit z) (.unit z)
  | add {a b a' b'} : SameExpr K a a' → SameExpr K b b' → SameExpr K (.add a b) (.add a' b')
  | neg {a a'} : SameExpr K a a' → SameExpr K (.neg a) (.neg a')

/-- **One symbolic expression gives f on every realization of c and f' on every realization of c'.** -/
def TwinOn (c c' : FiniteChartCode) (f f' : Obs) : Prop :=
  ∃ e e', SameExpr (Col c c') e e' ∧ (∀ x P m, c.Realized x P m → f x P m = e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) ∧
    ∀ x P m, c'.Realized x P m → f' x P m = e'.eval (chartCoordinates c'.key x P m).Y (chartCoordinates c'.key x P m).e

/-! ### Slots of two realizations -/
section two
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c' : FiniteChartCode) (x' : PalmSample) (P' : ℝ) (m' : MosaicMarks)

/-- `P1801.Near`: the same place among the ends of all interfaces. -/
def Near2 (s : BoundaryPort) (a a' : ℕ) : Prop := ∀ r last, (endAt c s x P m r last).map (compare · a) = (endAt c' s x' P' m' r last).map (compare · a')

/-- `P1801.Twin`. -/
def Twin2 (v v' : ℕ) : Prop := ∃ s ∈ prts c, s.2.1 = true ∧ ∃ a a', (v, a) ∈ chartInterface x P c.key.requests m s ∧ (v', a') ∈ chartInterface x' P' c'.key.requests m' s ∧
  Near2 c x P m c' x' P' m' s a a'

/-- `P1801.SameAt`: the caller n of c at the step T, the caller n' of c' at the step T'. -/
structure SameAt2 (n n' : S12.Address) (T T' : ℕ) : Prop where
  act : ∃ e e', IsEnd c x P m e ∧ Twin2 c x P m c' x' P' m' e e' ∧ IsA x n T e ∧ IsA x' n' T' e'
  side : ∀ v v', Twin2 c x P m c' x' P' m' v v' → ∀ σ g, On x n T σ g v → ∃ g', On x' n' T' σ g' v'
  order : ∀ e e' v v', IsEnd c x P m e → Twin2 c x P m c' x' P' m' e e' → Twin2 c x P m c' x' P' m' v v' → ∀ σ h h' g g', On x n T σ h e → On x' n' T' σ h' e' →
    On x n T σ g v → On x' n' T' σ g' v' → h < g → h' < g'

/-- `P1884.RimS`: twins on the rims of a and a'. -/
def Rims2 (a a' : S12.Address) : Prop := ∀ v v', Twin2 c x P m c' x' P' m' v v' → v ∈ rim x a →
  v' ∈ rim x' a' ∧ ∀ e e', IsEnd c x P m e → Twin2 c x P m c' x' P' m' e e' → e ∈ rim x a → rimPos x a v < rimPos x a e → rimPos x' a' v' < rimPos x' a' e'

/-- All operations of the caller n of c and of its mate n'. -/
def Ops2 (n n' : S12.Address) : Prop := ∀ i r, Work c x i r n →
  SameAt2 c x P m c' x' P' m' n n' (P865.firstAt x P m (P865.reqs c) i) (P865.firstAt x' P' m' (P865.reqs c') i)

/-- `P1801.SameType`: the type of a slot which goes to the port t. -/
def SameType2 (t : BoundaryPort) (v v' : ℕ) : Prop :=
  ∀ a a', Mate c c' a a' → a <+: adr c t → (v ∈ rim x a ↔ v' ∈ rim x' a') ∧
    (v ∈ rim x a → ¬ (AtBirth c t.1 a ∧ freshAt x a = some true) →
      (rimPos x a v < sourceAt x a ↔ rimPos x' a' v' < sourceAt x' a') ∧ (v ∈ rightAt x a ↔ v' ∈ rightAt x' a'))

/-- `P866.SameLift` for the slots of one row in the two codes. -/
structure SameLift2 (q : Row) : Prop where
  type : SameType2 c x c' x' q.consumer (slot c q x P m) (slot c' q x' P' m')
  first : (wit c q x P m).1.2 = 0 ↔ (wit c' q x' P' m').1.2 = 0
  head : ((chartInterface x P c.key.requests m q.consumer).head?.map Prod.fst = some (slot c q x P m)) ↔
    ((chartInterface x' P' c'.key.requests m' q.consumer).head?.map Prod.fst = some (slot c' q x' P' m'))

/-- `P1801.Filled`: every class of the realization of c' is there in the one of c. -/
def Filled2 : Prop := ∀ s ∈ prts c, s.2.1 = true → ∀ u' ∈ chartInterface x' P' c'.key.requests m' s, ∃ u ∈ chartInterface x P c.key.requests m s, Near2 c x P m c' x' P' m' s u.2 u'.2

/-- Second clause of `P1801.Honest`: equal values at the sample of c are equal at the one of c'. -/
def Honest2 : Prop := ∀ s t rev, Ports s t → (rev = P1684.nat s.2.2 t.2.2 ∨ ∀ y ∈ Comm c s t x P m, y.2.2 = 0) →
  ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, pairValue rev y = pairValue rev w → ∀ y' ∈ Comm c' s t x' P' m', ∀ w' ∈ Comm c' s t x' P' m',
    Near2 c x P m c' x' P' m' s y.1.2 y'.1.2 → Near2 c x P m c' x' P' m' s w.1.2 w'.1.2 → pairValue rev y' = pairValue rev w'

end two

/-- `P1801.Zero`. -/
def Zero2 (c c' : FiniteChartCode) : Prop :=
  ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ s ∈ prts c, s.2.1 = true → ∀ v v' a', (v, 0) ∈ chartInterface x P c.key.requests m s →
    (v', a') ∈ chartInterface x' P' c'.key.requests m' s → Near2 c x P m c' x' P' m' s 0 a' → a' = 0

/-- `P1801.Shadow`: the class fixes the type. -/
def Shadow2 (c c' : FiniteChartCode) : Prop :=
  ∀ s t, Ports s t → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ y ∈ Comm c s t x P m, ∀ y' ∈ Comm c' s t x' P' m',
    Near2 c x P m c' x' P' m' s y.1.2 y'.1.2 → (y.1.2 = 0 ↔ y'.1.2 = 0) ∧ (y.2.2 = 0 ↔ y'.2.2 = 0) ∧ SameType2 c x c' x' t y.1.1 y'.1.1

/-- All rows have the same lifts at all realizations of the two codes. -/
def Lifts2 (c c' : FiniteChartCode) : Prop :=
  ∀ q : Row, q.In c → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → SameLift2 c x P m c' x' P' m' q

/-- `P866.Ledger`, one expression for both codes; and the rows for terminal sizes. -/
structure Ledger2 (c c' : FiniteChartCode) : Prop where
  perimeter : ∀ a a', Mate c c' a a' → TwinOn c c' (fun x _ _ => (rim x a).length) fun x _ _ => (rim x a').length
  source : ∀ a a', Mate c c' a a' → ((∃ r ∈ reqs c, r.address = a ∧ explores r = true) ∨ ∀ x P m, c.Realized x P m → freshAt x a = some false) →
    TwinOn c c' (fun x _ _ => sourceAt x a) fun x _ _ => sourceAt x a'
  before : ∀ i r r' s, (reqs c)[i]? = some r → (reqs c')[i]? = some r' → moves r = true → TwinOn c c'
    (fun x P m => sideLen ((piece c x P m i).bind (·.before)) s - sideLen (mosaicState x r.address 0) s)
    fun x P m => sideLen ((piece c' x P m i).bind (·.before)) s - sideLen (mosaicState x r'.address 0) s
  after : ∀ i r r' s, (reqs c)[i]? = some r → (reqs c')[i]? = some r' → moves r = true → TwinOn c c'
    (fun x P m => sideLen ((piece c x P m i).bind (·.after)) s - sideLen (mosaicState x r.address 0) s)
    fun x P m => sideLen ((piece c' x P m i).bind (·.after)) s - sideLen (mosaicState x r'.address 0) s
  terminal : ∀ (b : Fin c.blocks) (i : ℕ), .terminal i ∈ c.rows[b] → ∃ e e', SameExpr (Col c c') e e' ∧ RowCompiles c (.terminal i) e ∧ RowCompiles c' (.terminal i) e'

end CriticalFK.P2070
