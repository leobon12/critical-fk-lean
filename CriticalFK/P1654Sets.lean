import CriticalFK.P538SetLimits

/-! P1654: convergence of closed sets of the sphere, read by the distances from countably many points. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1654
open I01

/-- Truncated distance from q to A, with values in [0,1/2]; the empty set has the value 1. -/
def setDist (q : ST1.Sphere) (A : Set ST1.Sphere) : ℝ :=
  if A.Nonempty then min (Metric.infDist q A) 1 / 2 else 1

theorem setDist_abs (q : ST1.Sphere) (A : Set ST1.Sphere) : |setDist q A| ≤ 1 := by
  unfold setDist
  split_ifs
  · have h1 : 0 ≤ min (Metric.infDist q A) 1 := le_min Metric.infDist_nonneg zero_le_one
    have h2 := min_le_right (Metric.infDist q A) 1
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp

/-- Two sets are within ε of each other. -/
def Close (ε : ℝ) (A B : Set ST1.Sphere) : Prop :=
  (∀ x ∈ A, ∃ y ∈ B, dist x y < ε) ∧ ∀ y ∈ B, ∃ x ∈ A, dist x y < ε

theorem Close.symm {ε : ℝ} {A B : Set ST1.Sphere} (h : Close ε A B) : Close ε B A :=
  ⟨fun y hy => by simpa only [dist_comm] using h.2 y hy, fun x hx => by simpa only [dist_comm] using h.1 x hx⟩

theorem Close.trans {a b : ℝ} {A B C : Set ST1.Sphere} (h : Close a A B) (h' : Close b B C) :
    Close (a + b) A C := by
  constructor
  · intro x hx
    obtain ⟨y, hy, h1⟩ := h.1 x hx
    obtain ⟨z, hz, h2⟩ := h'.1 y hy
    exact ⟨z, hz, (dist_triangle x y z).trans_lt (add_lt_add h1 h2)⟩
  · intro z hz
    obtain ⟨y, hy, h2⟩ := h'.2 z hz
    obtain ⟨x, hx, h1⟩ := h.2 y hy
    exact ⟨x, hx, (dist_triangle x y z).trans_lt (add_lt_add h1 h2)⟩

theorem infDist_le_of_close {ε : ℝ} {A B : Set ST1.Sphere} (h : Close ε A B) (hB : B.Nonempty) (q : ST1.Sphere) :
    Metric.infDist q A ≤ Metric.infDist q B + ε := by
  refine sub_le_iff_le_add.1 ((Metric.le_infDist hB).2 fun {y} hy => ?_)
  obtain ⟨x, hx, hd⟩ := h.2 y hy
  have h1 := Metric.infDist_le_dist_of_mem (x := q) hx
  have h2 := dist_triangle q y x
  rw [dist_comm y x] at h2
  linarith

theorem setDist_tendsto {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (h : SpatialSetLimit A K) (q : ST1.Sphere) :
    Tendsto (fun j => setDist q (A j)) atTop (𝓝 (setDist q K)) := by
  by_cases hK : K.Nonempty
  · have hne : ∀ᶠ j in atTop, (A j).Nonempty := (h 1 one_pos).mono fun j hj => by
      obtain ⟨y, hy⟩ := hK
      obtain ⟨x, hx, -⟩ := hj.2 y hy
      exact ⟨x, hx⟩
    have h1 : Tendsto (fun j => Metric.infDist q (A j)) atTop (𝓝 (Metric.infDist q K)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [h (ε/2) (half_pos hε), hne] with j hj hj'
      have h2 := infDist_le_of_close (ε := ε/2) hj hK q
      have h3 := infDist_le_of_close (ε := ε/2) (Close.symm hj) hj' q
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    refine Tendsto.congr' (f₁ := fun j => min (Metric.infDist q (A j)) 1 / 2) ?_ ?_
    · filter_upwards [hne] with j hj
      exact (ite_eq_left hj).symm
    · rw [show setDist q K = min (Metric.infDist q K) 1 / 2 from ite_eq_left hK]
      exact (h1.min tendsto_const_nhds).div_const 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h 1 one_pos] with j hj
    have : ¬ (A j).Nonempty := fun ⟨x, hx⟩ => by
      obtain ⟨y, hy, -⟩ := hj.1 x hx
      exact hK ⟨y, hy⟩
    rw [setDist, setDist, ite_eq_right hK, ite_eq_right this]

/-- The countable set of test points. -/
def pt : ℕ → ST1.Sphere := TopologicalSpace.denseSeq ST1.Sphere

theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ z : ST1.Sphere, ∃ n < N, dist z (pt n) < δ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n => Metric.ball (pt n) δ)
    (fun n => Metric.isOpen_ball) fun z _ => by
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ST1.Sphere).exists_dist_lt z hδ
      exact mem_iUnion.2 ⟨n, hn⟩
  refine ⟨t.sup id + 1, fun z => ?_⟩
  obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 (ht (mem_univ z))
  exact ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn), hz⟩

theorem half_close {δ : ℝ} (hδ : 0 < δ) (h8 : δ ≤ 1/8) {N : ℕ}
    (hN : ∀ z : ST1.Sphere, ∃ n < N, dist z (pt n) < δ) {A B : Set ST1.Sphere}
    (h : ∀ n < N, |setDist (pt n) A - setDist (pt n) B| < δ/2) : ∀ x ∈ A, ∃ y ∈ B, dist x y < 3*δ := by
  intro x hx
  obtain ⟨n, hn, hd⟩ := hN x
  have h1 := (abs_lt.1 (h n hn)).1
  have h2 : setDist (pt n) A < δ/2 := by
    rw [show setDist (pt n) A = _ from ite_eq_left ⟨x, hx⟩]
    have h3 := Metric.infDist_le_dist_of_mem (x := pt n) hx
    have h4 := min_le_left (Metric.infDist (pt n) A) 1
    rw [dist_comm] at h3
    linarith
  have hB : B.Nonempty := by
    by_contra hB
    rw [show setDist (pt n) B = _ from ite_eq_right hB] at h1
    linarith
  rw [show setDist (pt n) B = _ from ite_eq_left hB] at h1
  have h5 : Metric.infDist (pt n) B < 2*δ := by
    rcases min_choice (Metric.infDist (pt n) B) 1 with e | e <;> rw [e] at h1 <;> linarith
  obtain ⟨y, hy, h6⟩ := (Metric.infDist_lt_iff hB).1 h5
  exact ⟨y, hy, by linarith [dist_triangle x (pt n) y]⟩

/-- Finitely many of the distances decide whether two sets are close. -/
theorem exists_tests {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ A B : Set ST1.Sphere,
    (∀ n < N, |setDist (pt n) A - setDist (pt n) B| < η) → Close ε A B := by
  have h0 : 0 < min (ε/3) (1/8) := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := exists_net h0
  have h3 : 3 * min (ε/3) (1/8) ≤ ε := by linarith [min_le_left (ε/3) (1/8)]
  refine ⟨N, min (ε/3) (1/8) / 2, half_pos h0, fun A B h => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨y, hy, hd⟩ := half_close h0 (min_le_right _ _) hN h x hx
    exact ⟨y, hy, hd.trans_le h3⟩
  · obtain ⟨x, hx, hd⟩ := half_close h0 (min_le_right _ _) hN
      (fun n hn => by rw [abs_sub_comm]; exact h n hn) y hy
    exact ⟨x, hx, by rw [dist_comm]; exact hd.trans_le h3⟩

/-- If all distances converge, the sets converge to their upper limit. -/
theorem limit_of_tests {A : ℕ → Set ST1.Sphere} {l : ℕ → ℝ}
    (h : ∀ n, Tendsto (fun j => setDist (pt n) (A j)) atTop (𝓝 (l n))) :
    SpatialSetLimit A (spatialUpperLimit A) := by
  refine P538.spatialSetLimit_of_cauchy fun ε hε => ?_
  obtain ⟨N, η, hη, ht⟩ := exists_tests hε
  have h1 : ∀ᶠ j in atTop, ∀ n < N, |setDist (pt n) (A j) - l n| < η/2 :=
    (eventually_all_finite (finite_lt_nat N)).2 fun n _ => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (h n) (η/2) (half_pos hη)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h1
  refine ⟨J, fun j hj k hk => ht _ _ fun n hn => ?_⟩
  have h2 := abs_lt.1 (hJ j hj n hn)
  have h3 := abs_lt.1 (hJ k hk n hn)
  rw [abs_lt]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Two sequences with the same limits of all distances have the same limit set. -/
theorem same_limit {A B : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} {l : ℕ → ℝ} (hA : SpatialSetLimit A K)
    (h : ∀ n, Tendsto (fun j => setDist (pt n) (A j)) atTop (𝓝 (l n)))
    (h' : ∀ n, Tendsto (fun j => setDist (pt n) (B j)) atTop (𝓝 (l n))) : SpatialSetLimit B K := by
  intro ε hε
  obtain ⟨N, η, hη, ht⟩ := exists_tests (half_pos hε)
  have h1 : ∀ᶠ j in atTop, ∀ n < N, |setDist (pt n) (B j) - setDist (pt n) (A j)| < η :=
    (eventually_all_finite (finite_lt_nat N)).2 fun n _ => by
      have h2 := (h' n).sub (h n)
      rw [sub_self] at h2
      simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.1 h2 η hη
  filter_upwards [h1, hA (ε/2) (half_pos hε)] with j h2 h3
  have h4 := (ht _ _ h2).trans h3
  rwa [add_halves] at h4

end CriticalFK.P1654
