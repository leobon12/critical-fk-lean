import CriticalFK.P170Loops
import CriticalFK.S08DefsChain
import CriticalFK.P65Affine

/-! P170: a loop around the origin lies between two circles whose logarithmic radii
differ from the logarithmic conformal radius by at most the span; and the action of
affine maps on the two sides of a loop. No Riemann map is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3

abbrev Sph := ST3.Sphere

theorem pt_eq (z : ℂ) : IGBlueprint.pt z = (OnePoint.some z : Sph) := rfl

/-- The open disk about the origin with logarithmic radius `u`, on the sphere. -/
def disc (u : ℝ) : Set Sph := OnePoint.some '' Metric.ball (0 : ℂ) (Real.exp u)

theorem isOpen_disc (u : ℝ) : IsOpen (disc u) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem disc_mono : Monotone disc := fun _ _ h =>
  image_mono (Metric.ball_subset_ball (Real.exp_le_exp.2 h))

theorem mem_disc {u : ℝ} {z : ℂ} : (OnePoint.some z : Sph) ∈ disc u ↔ ‖z‖ < Real.exp u := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [OnePoint.some_eq_iff] at e
    rwa [← e, ← mem_ball_zero_iff]
  · intro h
    exact ⟨z, mem_ball_zero_iff.2 h, rfl⟩

theorem disjoint_inner_outer (η : Loop) : Disjoint (loopInterior η) (outer η) :=
  disjoint_left.2 fun _ h h' => h (Or.inr h')

theorem outer_subset (η : Loop) : outer η ⊆ η.traceᶜ := connectedComponentIn_subset _ _

theorem infty_mem_of_outer {η : Loop} {y : Sph} (h : y ∈ outer η) :
    (OnePoint.infty : Sph) ∈ outer η ∧ (OnePoint.infty : Sph) ∉ η.trace := by
  have h1 : (OnePoint.infty : Sph) ∈ η.traceᶜ := by
    by_contra hn
    rw [outer, connectedComponentIn_eq_empty hn] at h
    exact h
  exact ⟨mem_connectedComponentIn h1, h1⟩

/-- The span bounds the logarithmic size of every point of the trace. -/
theorem span_bound {η : Loop} (h0 : surroundsZero η) (hi : (OnePoint.infty : Sph) ∉ η.trace)
    {z : ℂ} (hz : (OnePoint.some z : Sph) ∈ η.trace) :
    z ≠ 0 ∧ |Real.log ‖z‖ - logRadius η| ≤ loopSpan η := by
  have hc : IsCompact {z : ℂ | (OnePoint.some z : Sph) ∈ η.trace} := by
    have h1 : η.trace ⊆ range (OnePoint.some : ℂ → Sph) := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact absurd hx hi
      | coe z => exact ⟨z, rfl⟩
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2 (trace_isCompact η)
  have hne : ∀ z ∈ {z : ℂ | (OnePoint.some z : Sph) ∈ η.trace}, z ≠ 0 := by
    rintro z hz rfl
    exact h0 (Or.inl hz)
  refine ⟨hne z hz, ?_⟩
  have hcont : ContinuousOn (fun z : ℂ => |Real.log ‖z‖ - logRadius η|)
      {z | (OnePoint.some z : Sph) ∈ η.trace} :=
    ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hne z hz)).sub
      continuousOn_const).abs
  exact le_csSup (hc.image_of_continuousOn hcont).bddAbove ⟨z, hz, rfl⟩

theorem disc_subset_inner {η : Loop} (h0 : surroundsZero η) (hi : (OnePoint.infty : Sph) ∉ η.trace) :
    disc (logRadius η - loopSpan η) ⊆ loopInterior η := by
  have hm : disc (logRadius η - loopSpan η) ⊆ η.traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ht
    obtain ⟨h1, h2⟩ := span_bound h0 hi ht
    rw [mem_ball_zero_iff, ← Real.log_lt_iff_lt_exp (norm_pos_iff.2 h1)] at hz
    linarith [(abs_le.1 h2).1]
  have hconn : IsPreconnected (disc (logRadius η - loopSpan η)) :=
    (convex_ball (0 : ℂ) _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hz0 : (OnePoint.some (0 : ℂ) : Sph) ∈ disc (logRadius η - loopSpan η) :=
    mem_disc.2 (by rw [norm_zero]; exact Real.exp_pos _)
  intro x hx hn
  rcases hn with hn | hn
  · exact hm hx hn
  · refine h0 (Or.inr ?_)
    have e : outer η = connectedComponentIn η.traceᶜ x := connectedComponentIn_eq hn
    change _ ∈ outer η
    rw [e]
    exact hconn.subset_connectedComponentIn hx hm hz0

theorem compl_outer_subset {η : Loop} (h0 : surroundsZero η) (hi : (OnePoint.infty : Sph) ∉ η.trace)
    {z : ℂ} (hz : Real.exp (logRadius η + loopSpan η) < ‖z‖) :
    (OnePoint.some z : Sph) ∈ outer η := by
  set R := Real.exp (logRadius η + loopSpan η) with hR
  let K : Set Sph := OnePoint.some '' {z : ℂ | R < ‖z‖} ∪ {OnePoint.infty}
  have hpos : 0 < R := Real.exp_pos _
  have hm : K ⊆ η.traceᶜ := by
    rintro x (⟨z, hz, rfl⟩ | hx) ht
    · obtain ⟨h1, h2⟩ := span_bound h0 hi ht
      have h3 : logRadius η + loopSpan η < Real.log ‖z‖ :=
        (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h1)).2 hz
      linarith [(abs_le.1 h2).2]
    · rw [mem_singleton_iff] at hx
      exact hi (hx ▸ ht)
  have hconn : IsPreconnected K := by
    have h1 : IsPreconnected {z : ℂ | R < ‖z‖} := by
      have h2 := (convex_halfSpace_re_gt (Real.log R)).isPreconnected.image Complex.exp
        Complex.continuous_exp.continuousOn
      convert h2 using 1
      ext z
      constructor
      · intro hz
        have hz : R < ‖z‖ := hz
        have h0 : z ≠ 0 := norm_pos_iff.1 (hpos.trans hz)
        exact ⟨Complex.log z, by
          change Real.log R < (Complex.log z).re
          rw [Complex.log_re]; exact Real.log_lt_log hpos hz, Complex.exp_log h0⟩
      · rintro ⟨w, hw, rfl⟩
        change R < ‖Complex.exp w‖
        rw [Complex.norm_exp]
        exact (Real.log_lt_iff_lt_exp hpos).1 hw
    refine (h1.image _ OnePoint.continuous_coe.continuousOn).subset_closure subset_union_left ?_
    refine union_subset subset_closure (singleton_subset_iff.2 ?_)
    have ht : Tendsto (OnePoint.some : ℂ → Sph) (cocompact ℂ) (𝓝 OnePoint.infty) := by
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap
    exact mem_closure_of_tendsto ht ((tendsto_norm_cocompact_atTop.eventually_gt_atTop R).mono
      fun z hz => ⟨z, hz, rfl⟩)
  exact hconn.subset_connectedComponentIn (Or.inr rfl) hm (Or.inl ⟨z, hz, rfl⟩)

theorem inner_subset_disc {η : Loop} (h0 : surroundsZero η) (hi : (OnePoint.infty : Sph) ∉ η.trace)
    {v : ℝ} (hv : logRadius η + loopSpan η < v) : loopInterior η ⊆ disc v := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact absurd (Or.inr (mem_connectedComponentIn hi)) hx
  | coe z =>
    rw [mem_disc]
    by_contra hn
    refine hx (Or.inr (compl_outer_subset h0 hi (lt_of_lt_of_le (Real.exp_lt_exp.2 hv) (not_lt.1 hn))))

/-! ### Images of loops -/

theorem trace_map (f : Sph ≃ₜ Sph) (η : Loop) : (η.map f).trace = f '' η.trace := by
  rw [Loop.map, trace_loopOf]
  exact range_comp f _

theorem outer_map {f : Sph ≃ₜ Sph} (hf : f OnePoint.infty = OnePoint.infty) (η : Loop) :
    outer (η.map f) = f '' outer η := by
  have hc : (η.map f).traceᶜ = f '' η.traceᶜ := by
    rw [trace_map, image_compl_eq f.bijective]
  by_cases hi : (OnePoint.infty : Sph) ∈ η.traceᶜ
  · rw [outer, outer, hc, f.image_connectedComponentIn hi, hf]
  · have hi' : (OnePoint.infty : Sph) ∉ (η.map f).traceᶜ := by
      rw [hc]
      rintro ⟨x, hx, e⟩
      rw [← hf] at e
      exact hi (f.injective e ▸ hx)
    rw [outer, outer, connectedComponentIn_eq_empty hi, connectedComponentIn_eq_empty hi', image_empty]

theorem inner_map {f : Sph ≃ₜ Sph} (hf : f OnePoint.infty = OnePoint.infty) (η : Loop) :
    loopInterior (η.map f) = f '' loopInterior η := by
  change ((η.map f).trace ∪ outer (η.map f))ᶜ = f '' (η.trace ∪ outer η)ᶜ
  rw [trace_map, outer_map hf, ← image_union, image_compl_eq f.bijective]

end CriticalFK.P170
