import CriticalFK.P29UniformScales

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- A finite-scale two-radius condition, with an arbitrary fixed radius ratio. -/
def RadialControl (f : ℂ → ℂ) (U : Set ℂ) (A H : ℝ) : Prop :=
  ∀ x ∈ U, ∃ δ > (0 : ℝ), ∀ u v : ℂ,
    0 < ‖v‖ → ‖v‖ ≤ δ → ‖u‖ ≤ ‖v‖ / A →
      dist (f (x + u)) (f x) ≤ H * dist (f (x + v)) (f x)

def radialScaleSet (f : ℂ → ℂ) (Q : Set ℂ) (A H δ : ℝ) : Set ℂ :=
  {x ∈ Q | ∀ u v : ℂ, 0 < ‖v‖ → ‖v‖ ≤ δ → ‖u‖ ≤ ‖v‖ / A →
    dist (f (x + u)) (f x) ≤ H * dist (f (x + v)) (f x)}

theorem radialScaleSet_antitone (f : ℂ → ℂ) (Q : Set ℂ) (A H : ℝ) :
    Antitone (radialScaleSet f Q A H) := by
  intro a b hab x hx
  exact ⟨hx.1, fun u v hv hvb hu => hx.2 u v hv (hvb.trans hab) hu⟩

theorem isClosed_radialScaleSet (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hQ : IsClosed Q) {δ A H : ℝ} (hδ : 0 ≤ δ) (hA : 1 ≤ A)
    (hsource : ∀ x ∈ Q, closedBall x δ ⊆ f.source) :
    IsClosed (radialScaleSet f Q A H δ) := by
  have hf : ContinuousOn f Q := f.continuousOn.mono
    (fun x hx => hsource x hx (mem_closedBall_self hδ))
  have hshift : ∀ w : ℂ, ‖w‖ ≤ δ → ContinuousOn (fun x => f (x + w)) Q := by
    intro w hw
    exact f.continuousOn.comp (continuousOn_id.add continuousOn_const)
      (fun x hx => hsource x hx (by simpa [mem_closedBall, dist_eq_norm] using hw))
  apply isClosed_of_closure_subset
  intro x hx
  have hsub : radialScaleSet f Q A H δ ⊆ Q := fun _ hz => hz.1
  refine ⟨closure_minimal hsub hQ hx, fun u v hv hvδ huv => ?_⟩
  have huδ : ‖u‖ ≤ δ := huv.trans ((div_le_self (norm_nonneg v) hA).trans hvδ)
  have hc : IsClosed {z ∈ Q | dist (f (z + u)) (f z) ≤
      H * dist (f (z + v)) (f z)} :=
    hQ.isClosed_le
      (continuous_dist.comp_continuousOn ((hshift u huδ).prodMk hf))
      (continuousOn_const.mul
        (continuous_dist.comp_continuousOn ((hshift v hvδ).prodMk hf)))
  exact (closure_minimal
    (fun z hz => ⟨hz.1, hz.2 u v hv hvδ huv⟩ :
      radialScaleSet f Q A H δ ⊆ {z ∈ Q | dist (f (z + u)) (f z) ≤
        H * dist (f (z + v)) (f z)}) hc hx).2

theorem radialControl_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) :
    RadialControl f f.source 4 ((K : ℝ) + 1) := by
  intro x hx
  obtain ⟨b, hb, hbs⟩ := Metric.isOpen_iff.mp f.open_source x hx
  obtain ⟨n, hn⟩ := exists_uniform_scale f (Q := f.source) hx (half_pos hb)
    ((closedBall_subset_ball (half_lt_self hb)).trans hbs) (h x hx)
    (show K < K + 1 by simp)
  exact ⟨min (b / 2) ((n + 1 : ℝ)⁻¹), lt_min (half_pos hb) (by positivity), hn.2⟩

theorem exists_radial_scale (f : ℂ → ℂ) {U Q : Set ℂ} {A H : ℝ}
    (h : RadialControl f U A H) (hQ : Q ⊆ U) {x : ℂ} (hx : x ∈ Q)
    {b : ℝ} (hb : 0 < b) :
    ∃ n : ℕ, x ∈ radialScaleSet f Q A H (min b ((n + 1 : ℝ)⁻¹)) := by
  obtain ⟨δ, hδ, hbound⟩ := h x (hQ hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (δ⁻¹)
  have hnδ : (n + 1 : ℝ)⁻¹ ≤ δ := by
    apply le_of_lt
    apply (inv_lt_comm₀ (by positivity) hδ).mpr
    exact hn.trans (by linarith)
  exact ⟨n, hx, fun u v hv hvδ huv => hbound u v hv
    (hvδ.trans ((min_le_right _ _).trans hnδ)) huv⟩

end CriticalFK.P29
