import CriticalFK.H20Defs
import CriticalFK.P569Weyl

/-! P1877: interfaces of the metric effect of the recipes (`H20.Gap8`), pp.163--167. Everything stands in shell coordinates:
`coord s z` is the coordinate of the chart point z in the shell s. The deterministic input is ONE pair of moduli (lo, hi) of the
reference metric near the ring (`Fits`). A recipe is f = g - J χ: the wall function g is large except near the outer circle, near the
gates and on the chamber; χ is positive exactly on two thin tubes; J is chosen last. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- The coordinate of a chart point in the shell s. -/
def coord (s : S15.Shell) (z : Chart) : ℂ := (z.1 - s.center) / (s.radius : ℂ)

/-- The scales at which the moduli are given; all at most 1/8. -/
def rad (n : ℕ) : ℝ := 1 / ((n:ℝ) + 8)

/-- The closed ring where the moduli hold; the balls of radius 1/8 around it stay between the radii 7/8 and 25/8. -/
def zone : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3}

/-- Moduli of the metric m in the shell s, in the unit w: points at distance `rad n` are `lo n * w` apart, points at distance `hi n`
are joined at cost `rad n * w` inside the ball of radius `rad n`. -/
def Fits (lo hi : ℕ → ℝ) (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) : Prop :=
  ∀ (n : ℕ) (y : Chart), coord s y ∈ zone → ∀ z : Chart,
    (rad n ≤ dist (coord s y) (coord s z) → ENNReal.ofReal (lo n * w) ≤ m (y, z)) ∧
    (dist (coord s y) (coord s z) ≤ hi n →
      P02.internalDistance m (coord s ⁻¹' Metric.ball (coord s y) (rad n)) y z ≤ ENNReal.ofReal (rad n * w))

/-- Both moduli are positive. -/
def Moduli (lo hi : ℕ → ℝ) : Prop := ∀ n, 0 < lo n ∧ 0 < hi n

/-- One event of the fields in the ring, of probability at least 1 - η, on which the metric has given moduli in every safe shell. -/
def Cutoffs {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (lo hi : ℕ → ℝ) (Reg : Set (S15.LocalPair shellWindow)), Moduli lo hi ∧ MeasurableSet Reg ∧
    fieldLaw x {F | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} ≤ ENNReal.ofReal η ∧
    ∀ c, Safe c → ∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg →
      Fits lo hi (actualShell c) (S18.weight ξ.val (actualShell c).label) (P569.fieldMetric ξ D F.1)

/-- The pairings with finitely many recipes are bounded on one event of the fields in the ring. -/
def Pairings {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Prop :=
  ∀ (n : ℕ) (r : Fin n → S18.Recipe), (∀ α, RecipeOK (r α)) → ∀ η : ℝ, 0 < η →
    ∃ (Reg : Set (S15.LocalPair shellWindow)) (M₀ : ℝ), MeasurableSet Reg ∧
      fieldLaw x {F | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} ≤ ENNReal.ofReal η ∧
      ∀ c, Safe c → ∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg → ∀ α, pairing ((r α).placed (actualShell c)) F.1 ≤ M₀

/-! ### Geometry of one recipe -/

/-- The chamber of a recipe: the region V where f = b, one tip ball of radius R for each end, the larger ball of radius Q in which the
end is joined to its tip ball, the open band Bd in which the costs of the shortcut are measured. -/
structure Room where
  V : Set ℂ
  tip : Fin 2 → ℂ
  R : ℝ
  Q : ℝ
  Bd : Set ℂ

structure Room.Good (r : Room) : Prop where
  pos : 0 < r.R
  wide : r.R ≤ r.Q
  open_V : IsOpen r.V
  convex : Convex ℝ r.V
  compact : IsCompact (closure r.V)
  sub : closure r.V ⊆ r.Bd
  open_Bd : IsOpen r.Bd
  tips : ∀ j, Metric.closedBall (r.tip j) r.Q ⊆ r.Bd
  meets : ∀ j, (Metric.ball (r.tip j) r.R ∩ r.V).Nonempty
  sticks : ∀ j, (Metric.ball (r.tip j) r.R \ closure r.V).Nonempty
  apart : Disjoint (Metric.closedBall (r.tip 0) r.Q) (Metric.closedBall (r.tip 1) r.Q)
  inside : ∃ (z : ℂ) (ρ : ℝ), 0 < ρ ∧ r.Bd ⊆ Metric.ball z ρ ∧ Metric.closedBall z ρ ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4}

/-- Two disjoint ways from the points x 0, x 1 of the circle of radius 2 to the two tip balls; each one avoids the hole, the
region V and the tip ball of the other. -/
structure Ways (r : Room) (x : Fin 2 → ℂ) (P : Fin 2 → C(unitInterval, ℂ)) : Prop where
  start : ∀ j, P j 0 = x j
  stop : ∀ j, P j 1 ∈ Metric.ball (r.tip j) r.R
  inner : ∀ j t, 0 < t → ‖P j t‖ < 2
  hole : ∀ j t, 1 < ‖P j t‖
  avoid : ∀ j t, P j t ∉ closure r.V
  other : ∀ i j, i ≠ j → ∀ t, P j t ∉ Metric.closedBall (r.tip i) r.Q
  disjoint : Disjoint (range (P 0)) (range (P 1))

/-- Planar topology: the two ways exist. -/
def Access : Prop := ∀ (r : Room) (x : Fin 2 → ℂ), r.Good → (∀ j, ‖x j‖ = 2) → x 0 ≠ x 1 →
  ∃ P : Fin 2 → C(unitInterval, ℂ), Ways r x P

/-- The functions and regions of one recipe: wall function g, lowering χ, tubes U 0 and U 1 = {χ > 0}, outer region O, chamber
region S, closed neighbourhoods M j of the tubes. -/
structure Scene where
  g : ℂ → ℝ
  χ : ℂ → ℝ
  U : Fin 2 → Set ℂ
  O : Set ℂ
  S : Set ℂ
  M : Fin 2 → Set ℂ

/-- Closed tube. -/
abbrev Scene.N (a : Scene) (j : Fin 2) : Set ℂ := closure (a.U j)

/-- Candidates for the gates between tubes and chamber: centres, sides, radius ρ, reach h; and the thickness δ of the walls. They do
not depend on the set I of open gates, on b and on the height of the walls. -/
structure Gates where
  n : ℕ
  at' : Fin n → ℂ
  side : Fin n → Fin 2
  ρ : ℝ
  h : ℝ
  δ : ℝ

/-- What the metric argument uses of a recipe with height b in the room r, with the ends x j of the tubes at the circle (tolerance d),
with inner ends t j (depth δ₀), collar ε at the circle, open gates I and walls of height T. -/
structure Scene.Good (a : Scene) (r : Room) (x t : Fin 2 → ℂ) (d δ₀ ε : ℝ) (q : Gates) (I : Finset (Fin q.n)) (b T : ℝ) : Prop where
  smooth_g : ContDiff ℝ (⊤ : ℕ∞) a.g
  smooth_χ : ContDiff ℝ (⊤ : ℕ∞) a.χ
  compact_g : HasCompactSupport a.g
  compact_χ : HasCompactSupport a.χ
  supp_g : tsupport a.g ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2}
  supp_χ : tsupport a.χ ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2}
  plateau : ∃ W : Set ℂ, IsOpen W ∧ closure r.V ⊆ W ∧ ∀ w ∈ W, a.g w = b ∧ a.χ w = 0
  nonneg : ∀ w, 0 ≤ a.χ w
  positive : ∀ w, 0 < a.χ w ↔ ∃ j, w ∈ a.U j
  tube : ∀ j, IsOpen (a.U j) ∧ IsConnected (a.U j)
  far : ∀ v ∈ a.N 0, ∀ w ∈ a.N 1, 2 * q.δ < dist v w
  open_O : IsOpen a.O
  open_S : IsOpen a.S
  disjoint : Disjoint a.O a.S
  outside : ∀ w, 2 ≤ ‖w‖ → w ∈ a.O
  inside : ∀ w, ‖w‖ ≤ 1 → w ∈ a.O
  band : closure a.S ⊆ r.Bd
  g_O : ∀ w ∈ a.O, 0 ≤ a.g w
  g_S : ∀ w ∈ a.S, b ≤ a.g w
  wall : ∀ w, (∀ j, w ∉ a.N j) → w ∉ a.O → w ∉ a.S → ∀ v ∈ Metric.closedBall w q.δ, T ≤ a.g v
  /-- the outer region touches a tube only near its end -/
  cap_out : ∀ j, a.N j ∩ closure a.O ⊆ Metric.closedBall (x j) (3 * d)
  /-- just inside the circle g vanishes up to a radius where the tube is as wide as the cap -/
  cap_in : ∃ ϱ, 2 - ε ≤ ϱ ∧ ϱ < 2 ∧ (∀ w, ϱ ≤ ‖w‖ → a.g w = 0) ∧ ∀ j w, dist w (x j) < 2 * d → ‖w‖ = ϱ → w ∈ a.N j
  /-- the chamber touches a tube only at open gates of the same side -/
  gate_out : ∀ j, ∀ w ∈ a.N j ∩ closure a.S, ∃ i ∈ I, q.side i = j ∧ dist w (q.at' i) ≤ q.ρ
  gate_tube : ∀ i, q.at' i ∈ a.N (q.side i)
  gate_free : ∀ i ∈ I, ∀ w ∈ Metric.ball (q.at' i) (q.ρ / 2), a.g w ≤ b
  closed_M : ∀ j, IsClosed (a.M j)
  room_M : ∀ j, Disjoint (a.M j) (closure r.V)
  free : ∀ j, ∀ w ∈ Metric.ball (r.tip j) r.Q, w ∉ a.M j → a.g w ≤ b
  deep : ∀ j, Metric.ball (t j) δ₀ ⊆ a.M j
  /-- the rim of M j in the tip ball is within reach of a candidate -/
  rim : ∀ j, ∀ w ∈ a.M j ∩ closure (a.M j)ᶜ ∩ Metric.ball (r.tip j) r.Q, ∃ i, q.side i = j ∧ dist w (q.at' i) ≤ q.h

/-- Candidates as they are used: scales and places; the room μ around them does not depend on the scales. -/
def Gates.Fine (q : Gates) (r : Room) (μ h₀ : ℝ) : Prop :=
  0 < q.h ∧ q.h ≤ h₀ ∧ 0 < q.δ ∧ ∀ i, Metric.closedBall (q.at' i) q.ρ ⊆ r.Bd ∧ Metric.ball (q.at' i) μ ⊆ r.Bd

/-- Order of the choices: ways; inner ends, their depth δ₀ and the room μ; the scale ε of caps and gates; the radius ρ ≤ ε of the
gates; their reach h ≤ h₀(ρ); then for all sets I of open gates, all b and all wall heights T a scene. -/
def Scenes : Prop := ∀ (r : Room) (x : Fin 2 → ℂ) (P : Fin 2 → C(unitInterval, ℂ)) (d : ℝ), r.Good → (∀ j, ‖x j‖ = 2) → Ways r x P →
  0 < d → d ≤ 1/40 → 8 * d ≤ dist (x 0) (x 1) →
  ∃ (t : Fin 2 → ℂ) (δ₀ μ : ℝ), 0 < δ₀ ∧ 0 < μ ∧ (∀ j, t j ∈ Metric.ball (r.tip j) r.R) ∧
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧ ∀ h₀ : ℝ, 0 < h₀ → ∃ q : Gates, q.ρ = ρ ∧ q.Fine r μ h₀ ∧
      ∀ (I : Finset (Fin q.n)) (b T : ℝ), ∃ a : Scene, a.Good r x t d δ₀ ε q I b T

end CriticalFK.P1877
