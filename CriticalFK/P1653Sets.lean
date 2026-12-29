import CriticalFK.ST1Geometry
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! P1653: a sequence of subsets of the sphere is Cauchy (in both directions, with the convention for the empty set)
exactly when the truncated distances to a dense sequence and the test "not empty" converge. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1653

variable {X : Type} [PseudoMetricSpace X]

/-- The convergence which is asked for in `PrimaryObservationCauchy`. -/
def SetCauchy (A : ℕ → Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
    (∀ z ∈ A j, ∃ w ∈ A k, dist z w < ε) ∧ (∀ w ∈ A k, ∃ z ∈ A j, dist z w < ε)

/-- Truncated distance, zero for the empty set. -/
def cut (d : X) (A : Set X) : ℝ := min 1 (Metric.infDist d A)

theorem cut_nonneg (d : X) (A : Set X) : 0 ≤ cut d A := le_min zero_le_one Metric.infDist_nonneg

theorem infDist_near {A B : Set X} {ε : ℝ} (hA : A.Nonempty) (h : ∀ z ∈ A, ∃ w ∈ B, dist z w < ε) (d : X) :
    Metric.infDist d B ≤ Metric.infDist d A + ε := by
  rw [← sub_le_iff_le_add, Metric.le_infDist hA]
  intro z hz
  obtain ⟨w, hw, h1⟩ := h z hz
  linarith [Metric.infDist_le_dist_of_mem (x := d) hw, dist_triangle d z w]

theorem flag_settles {A : ℕ → Set X} (h : SetCauchy A) :
    (∀ᶠ j in atTop, (A j).Nonempty) ∨ ∀ᶠ j in atTop, A j = ∅ := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  by_cases h0 : (A N).Nonempty
  · obtain ⟨z, hz⟩ := h0
    exact .inl (eventually_atTop.2 ⟨N, fun k hk =>
      let ⟨w, hw, _⟩ := (hN N le_rfl k hk).1 z hz; ⟨w, hw⟩⟩)
  · refine .inr (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    by_contra h1
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 h1
    obtain ⟨z, hz, _⟩ := (hN N le_rfl k hk).2 w hw
    exact h0 ⟨z, hz⟩

theorem cut_converges {A : ℕ → Set X} (h : SetCauchy A) (d : X) :
    ∃ l, Tendsto (fun j => cut d (A j)) atTop (𝓝 l) := by
  rcases flag_settles h with h0 | h0
  swap
  · exact ⟨cut d ∅, tendsto_const_nhds.congr' (h0.mono fun j hj => congrArg (cut d) hj.symm)⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h0
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := h (ε/2) (half_pos hε)
  refine ⟨max N N0, fun j hj k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN j (le_of_max_le_left hj) k (le_of_max_le_left hk)
  have h3 := infDist_near (hN0 j (le_of_max_le_right hj)) h1 d
  have h4 := infDist_near (hN0 k (le_of_max_le_right hk))
    (fun w hw => let ⟨z, hz, h⟩ := h2 w hw; ⟨z, hz, by rwa [dist_comm]⟩) d
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_min_sub_min_le_max _ _ _ _) ?_
  rw [sub_self, abs_zero]
  exact max_lt hε (abs_lt.2 ⟨by linarith, by linarith⟩)

theorem setCauchy_of_cuts [CompactSpace X] {d : ℕ → X} (hd : DenseRange d) {A : ℕ → Set X}
    (h0 : (∀ᶠ j in atTop, (A j).Nonempty) ∨ ∀ᶠ j in atTop, A j = ∅)
    (h : ∀ n, ∃ l, Tendsto (fun j => cut (d n) (A j)) atTop (𝓝 l)) : SetCauchy A := by
  intro ε hε
  rcases h0 with h0 | h0
  swap
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h0
    exact ⟨N, fun j hj k hk => by simp [hN j hj, hN k hk]⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h0
  let δ := min ε 1 / 8
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have hδ : 0 < δ := by positivity
  have hδε : 4 * δ < ε := by have := min_le_left ε 1; simp only [δ]; linarith
  have hδ1 : 4 * δ < 1 := by have := min_le_right ε 1; simp only [δ]; linarith
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun n => Metric.ball (d n) δ)
    (fun n => Metric.isOpen_ball) fun z _ => by
      obtain ⟨n, hn⟩ := hd.exists_dist_lt z hδ
      exact mem_iUnion.2 ⟨n, hn⟩
  have h1 : ∀ n, ∃ N, ∀ j ≥ N, ∀ k ≥ N, dist (cut (d n) (A j)) (cut (d n) (A k)) < δ := fun n =>
    Metric.cauchySeq_iff.1 (h n).choose_spec.cauchySeq δ hδ
  choose N hN using h1
  have key : ∀ j ≥ max N0 (T.sup N), ∀ k ≥ max N0 (T.sup N), ∀ z ∈ A j, ∃ w ∈ A k, dist z w < ε := by
    intro j hj k hk z hz
    obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (hT (mem_univ z))
    have hs : N n ≤ T.sup N := Finset.le_sup hn
    have h2 := hN n j (hs.trans (le_of_max_le_right hj)) k (hs.trans (le_of_max_le_right hk))
    rw [Metric.mem_ball, dist_comm] at hzn
    have h3 : cut (d n) (A j) < δ :=
      lt_of_le_of_lt (min_le_right _ _) ((Metric.infDist_le_dist_of_mem hz).trans_lt hzn)
    have h4 : cut (d n) (A k) < 2 * δ := by
      have := (abs_lt.1 (Real.dist_eq _ _ ▸ h2)).1
      linarith
    have h5 : Metric.infDist (d n) (A k) < 2 * δ :=
      (min_lt_iff.1 h4).resolve_left (by linarith)
    obtain ⟨w, hw, h6⟩ := (Metric.infDist_lt_iff (hN0 k (le_of_max_le_left hk))).1 h5
    exact ⟨w, hw, by linarith [dist_triangle_left z w (d n)]⟩
  exact ⟨_, fun j hj k hk => ⟨key j hj k hk, fun w hw =>
    let ⟨z, hz, h⟩ := key k hk j hj w hw; ⟨z, hz, by rwa [dist_comm]⟩⟩⟩

end CriticalFK.P1653
