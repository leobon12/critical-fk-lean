import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite spatial chains in a connected compact metric space. -/

noncomputable section
open Set
namespace CriticalFK.P387

variable {X : Type*} [MetricSpace X]

/-- A chain with `n + 1` steps, each strictly shorter than `r`. -/
def SpatialChain (r : ℝ) : ℕ → X → X → Prop
  | 0, a, b => dist a b < r
  | n + 1, a, b => ∃ c, SpatialChain r n a c ∧ dist c b < r

lemma spatialChain_open (r : ℝ) (n : ℕ) :
    IsOpen {p : X × X | SpatialChain r n p.1 p.2} := by
  induction n with
  | zero => exact isOpen_lt continuous_dist continuous_const
  | succ n ih =>
    have heq : {p : X × X | SpatialChain r (n + 1) p.1 p.2} =
        ⋃ c : X, {p | SpatialChain r n p.1 c} ∩ {p | dist c p.2 < r} := by
      ext p
      simp [SpatialChain]
    rw [heq]
    exact isOpen_iUnion fun c =>
      (ih.preimage (continuous_fst.prodMk continuous_const)).inter
        (isOpen_lt (continuous_const.dist continuous_snd) continuous_const)

/-- Connectedness supplies chains without assuming path connectedness. -/
lemma spatialChain_exists [ConnectedSpace X] {r : ℝ} (hr : 0 < r) (a b : X) :
    ∃ n, SpatialChain r n a b := by
  let S : Set X := {b | ∃ n, SpatialChain r n a b}
  have hSo : IsOpen S := by
    have heq : S = ⋃ n : ℕ, {b | SpatialChain r n a b} := by ext b; simp [S]
    rw [heq]
    exact isOpen_iUnion fun n =>
      (spatialChain_open r n).preimage (continuous_const.prodMk continuous_id)
  have hSc : IsOpen Sᶜ := by
    rw [Metric.isOpen_iff]
    intro b hb
    refine ⟨r, hr, ?_⟩
    intro c hc hcs
    obtain ⟨n, hn⟩ := hcs
    exact hb ⟨n + 1, c, hn, hc⟩
  have hS : S = univ :=
    (show IsClopen S from ⟨isOpen_compl_iff.mp hSc, hSo⟩).eq_univ
      ⟨a, 0, by simpa [SpatialChain] using hr⟩
  change b ∈ S
  rw [hS]
  trivial

/-- Compactness makes the number of spatial steps uniform over both endpoints. -/
lemma spatialChain_uniform [CompactSpace X] [ConnectedSpace X]
    {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ a b : X, ∃ n ≤ N, SpatialChain r n a b := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => {p : X × X | SpatialChain r n p.1 p.2})
    (spatialChain_open r) (by
      intro p _
      obtain ⟨n, hn⟩ := spatialChain_exists hr p.1 p.2
      exact mem_iUnion.mpr ⟨n, hn⟩)
  refine ⟨s.sup id, fun a b => ?_⟩
  obtain ⟨n, hn, hchain⟩ := mem_iUnion₂.mp (hs (mem_univ (a, b)))
  exact ⟨n, Finset.le_sup (f := id) hn, hchain⟩

/-- Replace intermediate spatial points by nearby vertices and add the costs.
No symmetry, nonnegativity, or zero diagonal of `d` is needed. -/
lemma spatialChain_cost {V : Type*} (x : V → X) (d : V → V → ℝ)
    {r : ℝ} (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (hdense : ∀ z : X, ∃ v, dist z (x v) < r)
    (hlocal : ∀ u v, dist (x u) (x v) ≤ 3 * r → d u v ≤ 1)
    {n : ℕ} {a b : X} (hc : SpatialChain r n a b) :
    ∀ u v, dist a (x u) < r → dist b (x v) < r → d u v ≤ (n : ℝ) + 1 := by
  induction n generalizing a b with
  | zero =>
    intro u v hu hv
    simp only [Nat.cast_zero, zero_add]
    apply hlocal
    have hab : dist a b < r := hc
    have hdist := dist_triangle4 (x u) a b (x v)
    rw [dist_comm (x u) a] at hdist
    linarith
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := hc
    obtain ⟨w, hw⟩ := hdense c
    intro u v hu hv
    have hfirst := ih hc u w hu hw
    have hlast : d w v ≤ 1 := by
      apply hlocal
      have hdist := dist_triangle4 (x w) c b (x v)
      rw [dist_comm (x w) c] at hdist
      linarith
    have ht := htri u w v
    push_cast
    linarith

/-- A fixed spatial modulus and sufficiently dense vertices bound all distances. -/
theorem deterministic_diameter [CompactSpace X] [ConnectedSpace X]
    {r : ℝ} (hr : 0 < r) :
    ∃ M > 0, ∀ {V : Type} (x : V → X) (d : V → V → ℝ),
      (∀ u v w, d u w ≤ d u v + d v w) →
      (∀ z : X, ∃ v, dist z (x v) < r / 3) →
      (∀ u v, dist (x u) (x v) ≤ r → d u v ≤ 1) →
      ∀ u v, d u v ≤ M := by
  have hthird : 0 < r / 3 := by linarith
  obtain ⟨N, hN⟩ := spatialChain_uniform (X := X) hthird
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  intro V x d htri hdense hlocal u v
  obtain ⟨n, hn, hc⟩ := hN (x u) (x v)
  have hcost := spatialChain_cost x d htri hdense
    (fun u v h => hlocal u v (by linarith)) hc u v
    (by simpa using hthird) (by simpa using hthird)
  exact hcost.trans (by exact_mod_cast Nat.add_le_add_right hn 1)

end CriticalFK.P387
