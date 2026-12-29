import CriticalFK.P1877Tools

/-! P1877: the two deterministic claims about one recipe. In both, m is the old metric with moduli (lo, hi) in the shell s, in the unit
w, and m' = e^(ξ f) m with f = g - J χ. The inner unit is λ w; e λ w is one join. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- The recipe of a scene with lowering J. -/
def Scene.recipe (a : Scene) (J : ℝ) : S18.Recipe := ⟨a.g, a.χ, J⟩

/-- Cost of the first arrival at the circle of radius 2 (infimum over the circle). -/
def entry (s : S15.Shell) (m : P02.Distance Chart) (V : Set Chart) (p : Chart) : ℝ≥0∞ :=
  ⨅ z ∈ {z : Chart | ‖coord s z‖ = 2}, P02.internalDistance m V p z

/-- A path from p which arrives at the circle within d of the point x, stays outside before, and is optimal up to τ. -/
def Hit (s : S15.Shell) (m : P02.Distance Chart) (V : Set Chart) (p : Chart) (x : ℂ) (d τ : ℝ) : Prop :=
  ∃ η : C(unitInterval, Chart), η 0 = p ∧ ‖coord s (η 1)‖ = 2 ∧ dist (coord s (η 1)) x ≤ d ∧ (∀ t, η t ∈ V) ∧
    (∀ t < 1, 2 < ‖coord s (η t)‖) ∧ P02.curveLength m η ≤ entry s m V p + ENNReal.ofReal τ

/-- The ends p j of a shortcut in the old metric: in V, in the tip balls, and joined to all points of the tip ball at cost `c * w`. -/
def Tips (r : Room) (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (c : ℝ) (p : Fin 2 → Chart) : Prop :=
  ∀ j, coord s (p j) ∈ Metric.ball (r.tip j) r.R ∧ coord s (p j) ∈ r.V ∧
    ∀ z, coord s z ∈ Metric.ball (r.tip j) r.R →
      P02.internalDistance m (coord s ⁻¹' Metric.ball (r.tip j) r.Q) z (p j) ≤ ENNReal.ofReal (c * w)

/-- Joins. With β = λ e^(-ξb): the ends are within e β w of their tip balls in the old metric. All candidates of gates which are close
to p j are open. Then for large J: a tube is joined to its end at cost 7/4 e λ w, and points of the circle near x j are joined to the
tube at cost e λ w. J₀ does not depend on the shell and on the metric. -/
def Cheap : Prop :=
  ∀ (ξ : ℝ) (lo hi : ℕ → ℝ) (r : Room) (x t : Fin 2 → ℂ) (d δ₀ ε e lam b T : ℝ) (q : Gates) (I : Finset (Fin q.n)) (a : Scene)
    (n₀ : ℕ), 0 < ξ → Moduli lo hi → r.Good → (∀ j, ‖x j‖ = 2) → 0 < d → (∀ j, t j ∈ Metric.ball (r.tip j) r.R) → 0 < e → 0 < lam →
    rad n₀ ≤ δ₀ → 0 < q.ρ → 0 < q.h → 0 < q.δ → (∀ i, Metric.closedBall (q.at' i) q.ρ ⊆ r.Bd) →
    a.Good r x t d δ₀ ε q I b T →
    (∃ n, rad n ≤ e * lam / 2 ∧ rad n ≤ d / 2 ∧ ε ≤ hi n) →
    (∃ n, rad n ≤ q.ρ / 8 ∧ rad n ≤ lo n₀ / 8 ∧ rad n ≤ e * (lam * Real.exp (-(ξ * b))) / 8 ∧ q.h ≤ q.ρ / 8 ∧ q.h ≤ hi n) →
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ (s : S15.Shell) (w : ℝ) (m m' : P02.Distance Chart), Full s → 0 < w →
      P02.IsLocalLengthMetric m → Fits lo hi s w m → P569.Weighted ξ ((a.recipe J).placed s) m m' →
      ∀ p : Fin 2 → Chart, Tips r s w m (e * (lam * Real.exp (-(ξ * b)))) p →
      (∀ (i : Fin q.n) (y : Chart), coord s y = q.at' i →
        P02.internalDistance m (coord s ⁻¹' r.Bd) y (p (q.side i)) + ENNReal.ofReal (lo n₀ / 2 * w) ≤
          ENNReal.ofReal (e * (lam * Real.exp (-(ξ * b))) * w) → i ∈ I) →
      (∀ j z, coord s z ∈ a.N j →
        P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) z (p j) ≤ ENNReal.ofReal (7/4 * (e * lam) * w)) ∧
      ∀ j y, ‖coord s y‖ = 2 → dist (coord s y) (x j) ≤ d → ∃ z, coord s z ∈ a.N j ∧
        P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) y z ≤ ENNReal.ofReal (e * lam * w)

/-- Passage. p j are far points with near-optimal hits near x j, the old distance pays `2 lo 0 w` for the visit of the hole, the new
distance is at most the two entries plus the budget Λ w. Then every new shortest path has a piece of length at most Λ w, inside the
closed chamber region, from one tube to the other one, without a point of the tubes between. -/
def Passage : Prop :=
  ∀ (ξ : ℝ) (lo hi : ℕ → ℝ) (r : Room) (x t : Fin 2 → ℂ) (d δ₀ ε b T Lam τ : ℝ) (q : Gates) (I : Finset (Fin q.n)) (a : Scene),
    0 < ξ → Moduli lo hi → r.Good → (∀ j, ‖x j‖ = 2) → 0 < d → 0 < q.δ → a.Good r x t d δ₀ ε q I b T → 0 < T →
    0 < Lam → 0 < τ → Lam + 2 * τ ≤ lo 0 / 2 → (∃ n, rad n ≤ lo 0 / 8 ∧ 10 * d ≤ hi n) →
    (∃ n, rad n ≤ q.δ ∧ Lam < Real.exp (ξ * T) * lo n) →
    ∀ J : ℝ, 0 ≤ J → ∀ (s : S15.Shell) (w : ℝ) (m m' : P02.Distance Chart), Full s → 0 < w →
      P02.IsLocalLengthMetric m → Fits lo hi s w m → P569.Weighted ξ ((a.recipe J).placed s) m m' →
      ∀ (V : Set Chart) (p : Fin 2 → Chart), IsOpen V → coord s ⁻¹' Metric.ball 0 4 ⊆ V → (∀ j, 4 ≤ ‖coord s (p j)‖) →
      (∀ j, Hit s m V (p j) (x j) d (τ * w)) → P02.internalDistance m V (p 0) (p 1) ≠ ∞ →
      entry s m V (p 0) + entry s m V (p 1) + ENNReal.ofReal (2 * lo 0 * w) ≤ P02.internalDistance m V (p 0) (p 1) →
      P02.internalDistance m' V (p 0) (p 1) ≤ entry s m V (p 0) + entry s m V (p 1) + ENNReal.ofReal (Lam * w) →
      ∀ (L : ℝ) (γ : C(ℝ, Chart)), S18.ArcGeodesic m' V (p 0) (p 1) L γ →
        ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ L ∧ v - u ≤ Lam * w ∧
          (∃ i j : Fin 2, i ≠ j ∧ coord s (γ u) ∈ a.N i ∧ coord s (γ v) ∈ a.N j) ∧
          (∀ y ∈ Icc u v, coord s (γ y) ∈ closure a.S) ∧ ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j

end CriticalFK.P1877
