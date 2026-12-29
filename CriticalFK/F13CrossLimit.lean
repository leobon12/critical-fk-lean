import CriticalFK.F13Cross

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal BoundedContinuousFunction

namespace CriticalFK.F13

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]

private theorem exists_zero_of_min {F : Y → ℝ} (hF : Continuous F)
    (hn : ∀ y, 0 ≤ F y) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, ∃ y, F y ≤ r n) : ∃ y, F y = 0 := by
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Y).Nonempty)
    hF.continuousOn
  refine ⟨y, le_antisymm ?_ (hn y)⟩
  apply ge_of_tendsto hr
  exact Eventually.of_forall fun n => by
    obtain ⟨z, hz⟩ := ha n
    exact (hy (mem_univ z)).trans hz

/-- The zero set of a uniform limit of ambient cross distances, when the
Hausdorff errors vanish, is exactly the graph of an onto isometry. -/
theorem isometry_of_cross_limit (a : ℕ → Ambient X Y) (μ : Measure X) (ν : Measure Y)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, (a n).cost μ ν < ENNReal.ofReal (r n))
    (F : (X × Y) →ᵇ ℝ) (hF : Tendsto (fun n => (a n).crossBCF) atTop (𝓝 F)) :
    ∃ f : X ≃ᵢ Y, ∀ x, F (x, f x) = 0 := by
  have heval (p : X × Y) : Tendsto (fun n => (a n).cross p) atTop (𝓝 (F p)) :=
    (BoundedContinuousFunction.lipschitz_eval_const p).continuous.continuousAt.tendsto.comp hF
  have hnonneg (p : X × Y) : 0 ≤ F p :=
    ge_of_tendsto (heval p) (Eventually.of_forall fun n => (a n).cross_nonneg p)
  have hdis (p q : X × Y) : |dist p.1 q.1 - dist p.2 q.2| ≤ F p + F q :=
    ge_of_tendsto ((heval p).add (heval q))
      (Eventually.of_forall fun n => (a n).cross_distortion p q)
  have herr : Tendsto (fun n => dist (a n).crossBCF F + r n) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hF).add hr
  have hup (n : ℕ) (p : X × Y) : F p ≤ (a n).cross p + dist (a n).crossBCF F := by
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := (a n).crossBCF) (g := F) p
    rw [Real.dist_eq] at h
    have hh := (abs_le.mp h).1
    change -(dist (a n).crossBCF F) ≤ (a n).cross p - F p at hh
    linarith
  have hl (x : X) : ∃ y, F (x, y) = 0 := by
    apply exists_zero_of_min (F.continuous.comp (continuous_const.prodMk continuous_id))
      (fun y => hnonneg (x, y)) herr
    intro n
    obtain ⟨y, hy⟩ := (a n).cross_cover_left μ ν (ha n) x
    exact ⟨y, by dsimp only [Function.comp_apply, id_eq]; have hh := hup n (x, y); linarith⟩
  have hr' (y : Y) : ∃ x, F (x, y) = 0 := by
    apply exists_zero_of_min (F.continuous.comp (continuous_id.prodMk continuous_const))
      (fun x => hnonneg (x, y)) herr
    intro n
    obtain ⟨x, hx⟩ := (a n).cross_cover_right μ ν (ha n) y
    exact ⟨x, by dsimp only [Function.comp_apply, id_eq]; have hh := hup n (x, y); linarith⟩
  choose f hf using hl
  have hiso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x x'
    have hh := hdis (x, f x) (x', f x')
    simp only [hf, add_zero, Prod.fst, Prod.snd, abs_nonpos_iff, sub_eq_zero] at hh
    exact hh.symm
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hr' y
    refine ⟨x, ?_⟩
    have hh := hdis (x, f x) (x, y)
    simp only [hf, hx, add_zero, Prod.fst, Prod.snd, dist_self, zero_sub, abs_neg,
      abs_of_nonneg dist_nonneg] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  exact ⟨⟨Equiv.ofBijective f ⟨hiso.injective, hsur⟩, hiso⟩, hf⟩

end CriticalFK.F13
