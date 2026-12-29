import CriticalFK.P1552Glue

/-! P1553, plan for `K13.Gap8` (ends): the words of the plan, on top of those of P1552. An end is the arc of one branch from a time u to the END of the branch,
when all pieces which are cut off after u stay in P. New against passages: one mate serves for all times up to the target (`Arrivals`), the targets which are
left on the rim (`Rims`), the sources of the two roots (`Roots`), and what a branch does at its end (`Finish`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open K13 (Data Visit)
open P1552

/-- Closed union of the pieces which the branch (n,j) cuts off after the time u: what is left of the cell of n around the target j. -/
def remnant (D : Data) (n j : ℕ) (u : ℝ≥0) : Set Sph :=
  closure (⋃ i ∈ {i : ℝ≥0 × S07.Side | u < i.1 ∧ (i.1 : ℝ≥0∞) < life D n j ∧ jump D n j i.2 i.1 ≠ 0}, piece D n j i.2 i.1)

/-- The target number j of the caller n, as a point of the sphere. -/
def aim (D : Data) (n j : ℕ) : Sph := S11.targetPoint (K13.alone D.1) 0 n j

/-- Length of the rim of n between the target i and the target j (`Visit.height`, for the goal j). -/
def height (D : Data) (n j : ℕ) (σ : S07.Side) (i : ℕ) : ℝ := (⟨n,j,0,∅,false,false,false,0⟩ : Visit).height D.1 σ i

/-- The target i is still on the rim at the time u of the branch (n,j): its signed distance from the target j along the rim. -/
def rimSpot (D : Data) (n j : ℕ) (u : ℝ≥0) (i : ℕ) : Option ℝ :=
  if height D n j .right i < sInf (side D n j .right '' Iic u) then some (height D n j .right i)
  else if height D n j .left i < sInf (side D n j .left '' Iic u) then some (-height D n j .left i) else none

/-- Entry number k among those which are there (`P598.kept`). -/
def nth (f : ℕ → Option ℝ) (k : ℕ) : Option ℝ :=
  if h : ∃ j, (f j).isSome = true ∧ ((List.range j).filter fun l => (f l).isSome).length = k then f h.choose else none

/-- **Finish** (statement of Gap 1): the end of a branch, and the pieces after a time. -/
structure Finish (w : Full) (V : Visits) : Prop where
  whole : ∀ a, P598.core .marks w.1.1 a ⊆ remnant w.2 (V a).caller (V a).goal (V a).start
  starts : ∀ a, ((V a).start : ℝ≥0∞) < life w.2 (V a).caller (V a).goal
  finite : ∀ n, Visited V n → ∀ j, life w.2 n j < ⊤
  arrives : ∀ n, Visited V n → ∀ j, Tendsto (track w.2 n j) (𝓝[<] (life w.2 n j).toNNReal) (𝓝 (aim w.2 n j))
  avoids : ∀ n, Visited V n → ∀ j i (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → track w.2 n j u ≠ aim w.2 n i
  positive : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → 0 < side w.2 n j σ u
  zero : ∀ n, Visited V n → ∀ j σ, Tendsto (side w.2 n j σ) (𝓝[<] (life w.2 n j).toNNReal) (𝓝 0)
  pinch : ∀ n, Visited V n → ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life w.2 n j → jump w.2 n j σ u ≠ 0 →
    track w.2 n j u ∈ closure (piece w.2 n j σ u)
  joined : ∀ n, Visited V n → ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → IsPreconnected (remnant w.2 n j u)
  around : ∀ n, Visited V n → ∀ j (u x : ℝ≥0), u ≤ x → (x : ℝ≥0∞) < life w.2 n j → track w.2 n j x ∈ remnant w.2 n j u
  below : ∀ n, Visited V n → ∀ j σ i (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → (∀ x ≤ u, height w.2 n j σ i < side w.2 n j σ x) →
    height w.2 n j σ i < sInf (side w.2 n j σ '' Iic u)
  apart : ∀ n, Visited V n → ∀ j i, height w.2 n j .right i < side w.2 n j .right 0 → height w.2 n j .left i < side w.2 n j .left 0 →
    height w.2 n j .right i = 0 ∧ height w.2 n j .left i = 0

/-- **Arrivals** (statement of Gap 2): a route of D which after the time u only cuts off pieces in P has ONE mate for all later times. Both run to the same
point, and the two callers have the same ordered list of targets in P. -/
def Arrivals (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n, Visited V n → ∀ j (u : ℝ≥0), (u : ℝ≥0∞) < life w.2 n j → remnant w.2 n j u ⊆ onSphere P →
    ∃ m k, aim w.2 n j = aim w'.2 m k ∧ (∀ i, P598.localTarget w.2.1 n P i = P598.localTarget w'.2.1 m P i) ∧
      ∀ r : ℝ≥0, u ≤ r → (r : ℝ≥0∞) < life w.2 n j → ∃ ρ, Mates O w.2 V n j r w'.2 V' m k ρ

/-- From the times u and γ on the two branches are the same, up to one common target, and all that is left lies in P. -/
structure Together (P O : Window) (D : Data) (V : Visits) (n j : ℕ) (u : ℝ≥0) (E : Data) (V' : Visits) (m k : ℕ) (γ : ℝ≥0) : Prop where
  left : Visited V n
  right : Visited V' m
  look : Look O D n E m
  alive : (u : ℝ≥0∞) < life D n j
  alive' : (γ : ℝ≥0∞) < life E m k
  inside : remnant D n j u ⊆ onSphere P
  same : remnant D n j u = remnant E m k γ
  life : ∀ h : ℝ≥0, ((u + h : ℝ≥0) : ℝ≥0∞) < life D n j ↔ ((γ + h : ℝ≥0) : ℝ≥0∞) < P1552.life E m k
  track : ∀ h : ℝ≥0, ((u + h : ℝ≥0) : ℝ≥0∞) < P1552.life D n j → track D n j (u + h) = P1552.track E m k (γ + h)
  sides : ∀ σ (h : ℝ≥0), ((u + h : ℝ≥0) : ℝ≥0∞) < P1552.life D n j → side D n j σ (u + h) = side E m k σ (γ + h)
  aim : aim D n j = P1553.aim E m k
  targets : ∀ i, P598.localTarget D.1 n P i = P598.localTarget E.1 m P i

/-- **Rims** (statement of Gap 3): two branches which are the same from u, γ on have the same list of targets on the rim, at the same distances from the goal. -/
def Rims (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ n j u m k γ, Together P O w.2 V n j u w'.2 V' m k γ → ∀ i, nth (rimSpot w.2 n j u) i = nth (rimSpot w'.2 m k γ) i

/-- **Roots** (statement of Gap 4): if the cell of a root lies in P and an address b of the other copy begins with the same branch, both have the same source number. -/
def Roots (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ a b, a = [] ∨ a = [0] → (V' b).start = 0 →
    Together P O w.2 V (V a).caller (V a).goal 0 w'.2 V' (V' b).caller (V' b).goal 0 →
      (V a).sourceNumber w.2.1 = (V' b).sourceNumber w'.2.1

/-- `P1552.Given`, with `Finish` for both copies. -/
def Given (H R : Window → Window → Window → Full → Visits → Full → Visits → Prop) (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) :
    Prop := Good w V → Good w' V' → Finish w V → Finish w' V' → H W P O w V w' V' → R W P O w V w' V'

end CriticalFK.P1553
