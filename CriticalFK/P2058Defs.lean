import CriticalFK.P1993Defs
import CriticalFK.P1991Defs
import CriticalFK.P1553Follow

/-! P2058, the words for `P1993.Gap5` (order of the routes). One exploration: two routes of one caller through one point agree up to it (`Once`); two callers which look the same in O and have routes
with a common arc in O are one caller (`Single`); what the moved exploration w inherits, address by address (`Held`). Two explorations: `Partners`, every address of w near P has a partner in w' with the
same caller, the same goal point and the same route up to a change of time. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2058
open CriticalFK.I01
open K13 (Data)
open P1552 P1553 P1993
open P1991 (HasArc rimSet)

/-- **Once**: if two routes of one caller pass through one point, they are there at the same time, and they agree before it. -/
def Once (w : Full) (A : Visits) : Prop :=
  ∀ n, Visited A n → ∀ j k (s s' : ℝ≥0), (s : ℝ≥0∞) < life w.2 n j → (s' : ℝ≥0∞) < life w.2 n k → track w.2 n j s = track w.2 n k s' →
    s = s' ∧ ∀ q < s, Agree w.2 n j k q

/-- **Single**: two visited callers of one exploration which look the same in O, with an arc of a route of the one in O which runs on a route of the other, are the same caller. -/
def Single (w : Full) (A : Visits) : Prop :=
  ∀ (O : Window) n m, Visited A n → Visited A m → Look O w.2 n w.2 m → ∀ j k (u r : ℝ≥0), u < r → (r : ℝ≥0∞) < life w.2 n j →
    (∀ x ∈ Icc u r, track w.2 n j x ∈ onSphere O ∧ ∃ γ : ℝ≥0, (γ : ℝ≥0∞) < life w.2 m k ∧ track w.2 m k γ = track w.2 n j x) → n = m

/-- **Held**: what is used of the moved exploration w, address by address. The route of an address stays in its cell; the cell lies in the region of its caller; a child which keeps the caller has the
point of the cut on its own route, and its goal is the least target in its cell; a piece which is cut off by a negative jump keeps the caller exactly if it contains an arc of the rim. -/
structure Held (w : Full) (A : Visits) : Prop where
  near : ∀ b (u : ℝ≥0), (A b).start ≤ u → (u : ℝ≥0∞) < life w.2 (A b).caller (A b).goal → track w.2 (A b).caller (A b).goal u ∈ cell w.2 A b
  inside : ∀ b, cell w.2 A b ⊆ region w.2 (A b).caller
  keep : ∀ b i u σ, (A b).Cut w.2.1 i (u,σ) → (A (K13.kid b i)).fresh = false →
    (u : ℝ≥0∞) < life w.2 (A b).caller (A (K13.kid b i)).goal ∧ track w.2 (A b).caller (A (K13.kid b i)).goal u = track w.2 (A b).caller (A b).goal u
  least : ∀ b i u σ, (A b).Cut w.2.1 i (u,σ) → (A (K13.kid b i)).fresh = false →
    aim w.2 (A b).caller (A (K13.kid b i)).goal ∈ cell w.2 A (K13.kid b i) ∧
      ∀ l, aim w.2 (A b).caller l ∈ cell w.2 A (K13.kid b i) → (A (K13.kid b i)).goal ≤ l
  arc : ∀ b i u σ, (A b).Cut w.2.1 i (u,σ) → jump w.2 (A b).caller (A b).goal σ u < 0 →
    ((A (K13.kid b i)).fresh = false ↔ HasArc (rimSet w.2 (A b).caller) (cell w.2 A (K13.kid b i)))

/-- The clause of `P1993.Ways`: the route (n,j) of D is the route (n,k) of E with the change of time θ. -/
def Route (D : Data) (n j : ℕ) (E : Data) (k : ℕ) (θ : ℝ≥0 ≃o ℝ≥0) : Prop := ∀ u : ℝ≥0,
  ((u : ℝ≥0∞) < life D n j ↔ ((θ u : ℝ≥0) : ℝ≥0∞) < life E n k) ∧ ((u : ℝ≥0∞) < life D n j →
    track D n j u = track E n k (θ u) ∧ ∀ σ, (0 < jump D n j σ u ↔ 0 < jump E n k σ (θ u)) ∧
      (jump D n j σ u < 0 ↔ jump E n k σ (θ u) < 0) ∧ piece D n j σ u = piece E n k σ (θ u))

/-- **The address b' of w' is the partner of the address b of w.** -/
structure Corr (w : Full) (A : Visits) (b : S12.Address) (w' : Full) (A' : Visits) (b' : S12.Address) : Prop where
  caller : (A' b').caller = (A b).caller
  aim : aim w'.2 (A b).caller (A' b').goal = P1553.aim w.2 (A b).caller (A b).goal
  positive : (A' b').positive = (A b).positive
  up : (A' b').up = (A b).up
  route : ∃ θ, Route w.2 (A b).caller (A b).goal w'.2 (A' b').goal θ ∧ (A' b').start = θ (A b).start

/-- **Partners**: every address of w whose cell meets P has a partner in w'. -/
def Partners (P : Window) (w : Full) (A : Visits) (w' : Full) (A' : Visits) : Prop :=
  ∀ b, (cell w.2 A b ∩ onSphere P).Nonempty → ∃ b', Corr w A b w' A' b'

end CriticalFK.P2058
