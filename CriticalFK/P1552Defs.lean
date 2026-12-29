import CriticalFK.H24Split

/-! P1552, plan for `K13.Gap7` (passages): the words of the plan. Routes of two explorations are compared by the ORDER in which they visit the points of a
window O (`Before`, `Mates`), so no parametrization and no clock occurs in the comparison; time is a later reading. Every time of a branch belongs to one
address of the tour (`Covers`). A gap about one exploration is `Typical P`, a gap about copies is `Settled R` (finitely many classes).
Three windows: pieces are seen in W (any window inside U), arcs run in P ⊆ W, and the order is compared in a CONNECTED window O around P. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open K13 (Data Visit IsExploration)

/-- Input with added field, and its exploration. -/
abbrev Full := FieldInput × Data
abbrev Visits := S12.Address → Visit

/-! ### One exploration -/

/-- V are the visits of the addresses, and the tree of the input shows them: the clause `tour` of `K13.Realizes`. -/
def Tour (w : Full) (V : Visits) : Prop :=
  K13.IsTour w.2 V ∧ ∀ a, (∃ p, K13.nodeAt w.1.1 a = some p ∧ (V a).Shows w.2.1 a p) ∧
    K13.core w.1.1 a = closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) ∧
    K13.frame w.1.1.2.1.1.1 '' K13.placed w.1.1 a = closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part)

/-- Lifetime, trunk on the sphere, side lengths and jumps of the branch of the caller n to its target number j. -/
def life (D : Data) (n j : ℕ) : ℝ≥0∞ := (K13.branchOf D.1 n j).exploration.lifetime
def track (D : Data) (n j : ℕ) (u : ℝ≥0) : Sph := (K13.quantum D.1 n).embed ((K13.branchOf D.1 n j).exploration.geometry.trunk u)
def side (D : Data) (n j : ℕ) (k : S07.Side) (u : ℝ≥0) : ℝ := S07.sidePath (S07.branchPath (K13.branchOf D.1 n j)) k u
def jump (D : Data) (n j : ℕ) (k : S07.Side) (u : ℝ≥0) : ℝ := S07.sideJump (S07.branchPath (K13.branchOf D.1 n j)) k u
/-- The region which is cut off at a jump; empty if there is none. -/
def piece (D : Data) (n j : ℕ) (k : S07.Side) (u : ℝ≥0) : Set Sph :=
  match S07.jumpComponent (K13.branchOf D.1 n j) u k with
  | none => ∅
  | some c => (K13.quantum D.1 n).embed '' (c.chart '' Metric.ball 0 1)

/-- The side number k of the tree: 0 is left. -/
def sideIx (k : Fin 2) : S07.Side := if k = 0 then .left else .right

/-- n is the caller of some address of the tour. (`K13.Met` is weaker: a cell with even address whose mean is not the one of its base wall is
the inside of a loop once more, and no tree visits it under this number.) -/
def Visited (V : Visits) (n : ℕ) : Prop := ∃ a, (V a).caller = n

/-- The branch visits x not later than y, both before its end. -/
def Before (D : Data) (n j : ℕ) (x y : Sph) : Prop :=
  ∃ u u' : ℝ≥0, u ≤ u' ∧ (u' : ℝ≥0∞) < life D n j ∧ track D n j u = x ∧ track D n j u' = y

/-- The same for the level line of S11. A representative of a `Curve` may rest at its end, so the end is excluded as a point, not as a time. -/
def FanBefore (D : Data) (n j : ℕ) (x y : Sph) : Prop :=
  let p := S11.fanPortion K13.depth (K13.alone D.1) 0 n (S11.targetPoint (K13.alone D.1) 0 n j)
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ p.run s = x ∧ p.run t = y ∧ y ≠ p.finish

/-- Up to the time r the targets i and j of the caller n are not separated: same trunk, same jumps with the same pieces, and side lengths which differ
by constants (the lengths are counted from the target). -/
def Agree (D : Data) (n i j : ℕ) (r : ℝ≥0) : Prop :=
  ∀ q ≤ r, track D n i q = track D n j q ∧ ∀ σ, side D n i σ q - side D n i σ 0 = side D n j σ q - side D n j σ 0 ∧
    (0 < q → jump D n i σ q = jump D n j σ q ∧ piece D n i σ q = piece D n j σ q)

/-- The address b is the one which follows the branch of n to j at the time u (after the jump at u, if there is one): it began not later, and its
own branch agrees with this one until some time after u. -/
def Covers (D : Data) (V : Visits) (n j : ℕ) (u : ℝ≥0) (b : S12.Address) : Prop :=
  (V b).caller = n ∧ (V b).start ≤ u ∧ ∃ r : ℝ≥0, u < r ∧ (r : ℝ≥0∞) < life D n (V b).goal ∧ (r : ℝ≥0∞) < life D n j ∧
    Agree D n (V b).goal j r

/-- **Births** (statement of Gap 1): the readings of `P598Tree` for the address a in words of its branch. -/
structure Births (w : Full) (V : Visits) : Prop where
  source : ∀ a p, P598.nodeAt w.1.1 a = some p → (P598.sourceOf p = 0 ↔ (V a).start ≠ 0)
  born : ∀ a i k (τ : ℝ≥0), P598.BornAt w.1.1 a i k τ ↔ (V a).Cut w.2.1 i ((V a).start + τ,sideIx k)
  all : ∀ a u σ, (V a).Later w.2.1 (u,σ) → ∃ i, (V a).Cut w.2.1 i (u,σ)
  core : ∀ a i u σ, (V a).Cut w.2.1 i (u,σ) →
    P598.core .marks w.1.1 (P598.kid a i) = closure (piece w.2 (V a).caller (V a).goal σ u)
  sign : ∀ a i u σ, (V a).Cut w.2.1 i (u,σ) → (P598.nodeAt w.1.1 (P598.kid a i)).map P598.signOf =
    some (if 0 < jump w.2 (V a).caller (V a).goal σ u then (true,S07.toBool σ) else (false,false))
  trunk : ∀ a (s t : ℝ≥0), s < t → (((V a).start + t : ℝ≥0) : ℝ≥0∞) < life w.2 (V a).caller (V a).goal →
    P598.trunk .marks w.1.1 a s t = track w.2 (V a).caller (V a).goal '' Icc ((V a).start + s) ((V a).start + t)

/-- **Every time of a branch belongs to exactly one address** (statement of Gap 2). -/
structure Coverings (w : Full) (V : Visits) : Prop where
  covered : ∀ n, Visited V n → ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → ∃ b, Covers w.2 V n j u b
  unique : ∀ n j u b b', Covers w.2 V n j u b → Covers w.2 V n j u b' → b = b'

/-- **The trunk is a simple curve, the level line of S11** (statement of Gap 3). -/
structure Level (w : Full) (V : Visits) : Prop where
  cont : ∀ n, Visited V n → ∀ j, ContinuousOn (track w.2 n j) {u | (u : ℝ≥0∞) < life w.2 n j}
  inj : ∀ n, Visited V n → ∀ j, InjOn (track w.2 n j) {u | (u : ℝ≥0∞) < life w.2 n j}
  line : ∀ n, Visited V n → ∀ j x y, Before w.2 n j x y ↔ FanBefore w.2 n j x y

/-! ### Two explorations -/

/-- Two callers look the same in O; if one of them lies inside O they are the same caller (`P1759.Partner`). -/
def Look (O : Window) (D : Data) (n : ℕ) (E : Data) (m : ℕ) : Prop :=
  S11.restrictCaller (K13.caller D.1 n) O [] = S11.restrictCaller (K13.caller E.1 m) O [] ∧
  (S11.InternalCaller (K13.caller D.1 n) (points O) ∨ S11.InternalCaller (K13.caller E.1 m) (points O) →
    S11.SameCaller (K13.caller D.1 n) (K13.caller E.1 m))

/-- Two routes with orders P, Q have the same past in O up to z: the same points of O before z, in the same order. -/
def SamePast (O : Window) (z : Sph) (P Q : Sph → Sph → Prop) : Prop :=
  ∀ x ∈ onSphere O, ∀ y ∈ onSphere O, (P x y ∧ P y z) ↔ (Q x y ∧ Q y z)

/-- The branch (n,j) of D up to the time r and the branch (m,k) of E up to the time ρ end at one point of O and have the same past in O. -/
structure Mates (O : Window) (D : Data) (V : Visits) (n j : ℕ) (r : ℝ≥0) (E : Data) (V' : Visits) (m k : ℕ) (ρ : ℝ≥0) : Prop where
  left : Visited V n
  right : Visited V' m
  look : Look O D n E m
  alive : (r : ℝ≥0∞) < life D n j
  alive' : (ρ : ℝ≥0∞) < life E m k
  point : track D n j r = track E m k ρ
  inside : track D n j r ∈ onSphere O
  past : SamePast O (track D n j r) (Before D n j) (Before E m k)

/-- The times u and γ, strictly before the ends of two mates, show one point of P. -/
structure Meet (P O : Window) (D : Data) (V : Visits) (n j : ℕ) (u r : ℝ≥0) (E : Data) (V' : Visits) (m k : ℕ) (γ ρ : ℝ≥0) : Prop where
  mates : Mates O D V n j r E V' m k ρ
  lt : u < r
  lt' : γ < ρ
  point : track D n j u = track E m k γ
  inside : track D n j u ∈ onSphere P

/-- **Curves** (statement of Gap 4): every route of D which reaches a point z of P has a partner in E with the same past in O. -/
def Curves (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n, Visited V n → ∀ j, ∀ z ∈ onSphere P, FanBefore w.2 n j z z → ∃ m k, Visited V' m ∧ Look O w.2 n w'.2 m ∧ FanBefore w'.2 m k z z ∧
    SamePast O z (FanBefore w.2 n j) (FanBefore w'.2 m k)

/-- **Jumps** (statement of Gap 5): where two mates meet they jump alike: same side, same sign, same trace of the piece in W. -/
def Jumps (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n j u r m k γ ρ, Meet P O w.2 V n j u r w'.2 V' m k γ ρ → 0 < u → 0 < γ → ∀ σ,
    (0 < jump w.2 n j σ u ↔ 0 < jump w'.2 m k σ γ) ∧ (jump w.2 n j σ u < 0 ↔ jump w'.2 m k σ γ < 0) ∧
    (closure (piece w.2 n j σ u) ⊆ onSphere W ↔ closure (piece w'.2 m k σ γ) ⊆ onSphere W) ∧
    closure (piece w.2 n j σ u) ∩ onSphere W = closure (piece w'.2 m k σ γ) ∩ onSphere W

/-- **Breaks** (statement of Gap 6): where two mates meet, an address of D begins exactly if one of E begins, and the addresses there have the same signs. -/
def Breaks (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n j u r m k γ ρ, Meet P O w.2 V n j u r w'.2 V' m k γ ρ → ∀ b b', Covers w.2 V n j u b → Covers w'.2 V' m k γ b' →
    ((V b).start = u ↔ (V' b').start = γ) ∧ (V b).positive = (V' b').positive ∧ (V b).up = (V' b').up

/-- **Readouts** (statement of Gap 7): an arc inside P takes the same time in both, and a side on which no piece leaves W changes by the same length. -/
def Readouts (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n j r m k ρ, Mates O w.2 V n j r w'.2 V' m k ρ → ∀ u h γ h' : ℝ≥0, u + h < r → γ + h' < ρ →
    track w.2 n j u = track w'.2 m k γ → track w.2 n j (u + h) = track w'.2 m k (γ + h') →
    (∀ x ∈ Icc u (u + h), track w.2 n j x ∈ onSphere P) → h = h' ∧
    ∀ σ, (∀ x ∈ Ioc u (u + h), jump w.2 n j σ x ≠ 0 → closure (piece w.2 n j σ x) ⊆ onSphere W) →
      side w.2 n j σ (u + h) - side w.2 n j σ u = side w'.2 m k σ (γ + h') - side w'.2 m k σ γ

/-- **Children** (statement of Gap 8): a child which two mates lose where they meet, and which stays in W, is the same child in both. -/
def Children (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n j u r m k γ ρ, Meet P O w.2 V n j u r w'.2 V' m k γ ρ → ∀ b b', Covers w.2 V n j u b → Covers w'.2 V' m k γ b' →
    ∀ σ i i', (V b).Cut w.2.1 i (u,σ) → (V' b').Cut w'.2.1 i' (γ,σ) → closure (piece w.2 n j σ u) ⊆ onSphere W →
      P598.SameChild .marks w.1.1 (P598.kid b i) w'.1.1 (P598.kid b' i')

/-! ### The two forms of a gap -/

/-- P holds for almost every input with its exploration, for every surface of random size. -/
def Typical (P : Full → Visits → Prop) : Prop :=
  P598.ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (inputLaw x) → ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → P w V

/-- Finitely many classes of copies; two copies of one class have the relation R. -/
def Classes {A : Type} (R : A → A → Prop) (ω : ℕ → A) : Prop := ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → R (ω s) (ω t)

/-- Given both fields on U and a pool κ, almost surely the copies have the property R (as in `K13.Knows`). -/
def OnCopies {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (q : Kernel K13.Input Data) (U : Window) (κ : Kernel Full Seeds)
    (R : (ℕ → Full) → Prop) : Prop :=
  ∀ [IsFiniteMeasure (K13.jointInput x q ⊗ₘ κ)],
  let a : Full × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(K13.jointInput x q ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (K13.jointInput x q ⊗ₘ κ) a l), R ω

/-- For every pool which knows U, all windows W inside U, and all P inside W and inside a CONNECTED window O inside U: the copies fall into finitely
many classes with the relation R W P O. -/
def Settled (R : Window → Window → Window → Full → Visits → Full → Visits → Prop) : Prop :=
  P598.ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (inputLaw x) → ∀ U : Window, LeavesRoom U →
    ∀ κ, K13.IsJointPools x q seedsLaw κ → K13.Knows x q U κ →
      ∀ W P O : Window, P598.Inside W U → points P ⊆ points W → P598.Inside P O → P598.Inside O U → IsPreconnected (O : Set ℂ) →
        OnCopies x q U κ (Classes fun w w' => ∀ V V', Tour w V → Tour w' V' → R W P O w V w' V')

end CriticalFK.P1552
