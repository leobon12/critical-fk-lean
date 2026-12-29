import CriticalFK.P221NeighborhoodHistories
import Mathlib.Topology.MetricSpace.ProperSpace

/-! A single finite atlas for all copies. Each chart has three nested
buffers inside its open finite-history neighborhood. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem finite_histories_restrict {X T L : Type*} (F : T → L → Set X)
    {O V : Set X} (hVO : V ⊆ O)
    (hf : (range (fun t l => F t l ∩ O)).Finite) :
    (range (fun t l => F t l ∩ V)).Finite := by
  apply (hf.image (fun f : L → Set X => fun l => f l ∩ V)).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨_, mem_range_self t, funext fun l => ?_⟩
  ext x
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hVO h.2⟩, h.2⟩⟩

structure HistoryAtlas (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (K : Set ℂ) (U : Window) where
  charts : Finset K
  radius : K → ℝ
  origin : K → ℕ → ℤ
  positive : ∀ z, 0 < radius z
  contained : ∀ z, closedBall z.val (4 * radius z) ⊆ points U
  cover : K ⊆ ⋃ z ∈ charts, ball z.val (radius z)
  even : ∀ z s, Even (origin z s)
  history : ∀ z, (range (fun s n =>
    (pt ⁻¹' wallSublevel d (J s) (roots s) (origin z s) n) ∩
      ball z.val (4 * radius z))).Finite

theorem historyAtlas_exists (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (K : Set ℂ) (U : Window) (hK : IsCompact K)
    (h : ∀ z ∈ K, FiniteHistoryAt d J roots U z) :
    Nonempty (HistoryAtlas d J roots K U) := by
  have he (z : K) : ∃ O : Window, z.val ∈ points O ∧ O ≤ U ∧
      ∃ origins : ℕ → ℤ, (∀ s, Even (origins s)) ∧
        (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
          (origins s) n) ∩ points O)).Finite := h z.val z.property
  choose O hzO hOU origins heven hf using he
  have hr (z : K) : ∃ r > 0, closedBall z.val (4 * r) ⊆ points (O z) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (O z).isOpen z.val (hzO z)
    refine ⟨ε / 8, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hball
  choose r hr hsub using hr
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun z : K => ball z.val (r z))
    (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  refine ⟨⟨T, r, origins, hr, fun z => (hsub z).trans (hOU z), hT, heven, ?_⟩⟩
  intro z
  exact finite_histories_restrict _ (ball_subset_closedBall.trans (hsub z)) (hf z)

end CriticalFK.P221
