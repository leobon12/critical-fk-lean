import CriticalFK.P180SmallBalls
import CriticalFK.P180Topology
import CriticalFK.P170Loops
import CriticalFK.F06ChartControl
import CriticalFK.F06ConvexFaces
import CriticalFK.S09StatementsCounting

/-! Small loops have a small side, uniformly over a weakly convergent family
of measures with diffuse limit. No regularity of the approximating measures is used. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace CriticalFK.P192
open ST3 S09

theorem small_neighborhood (z : ST3.Sphere) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set ST3.Sphere, IsOpen U ∧ z ∈ U ∧
      U ⊆ ball z r ∧ IsConnected Uᶜ := by
  obtain ⟨q, hq⟩ := exists_ne z
  obtain ⟨ψ, hψ, hψr⟩ := F06.sphere_chart P180.TargetSphereTopology_of q
  have hz : z ∈ range ψ := by simpa [hψr] using hq.symm
  obtain ⟨w, rfl⟩ := hz
  have hn : ψ ⁻¹' ball (ψ w) r ∈ 𝓝 w :=
    hψ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨ψ '' ball w s, hψ.isOpenMap _ isOpen_ball,
    mem_image_of_mem _ (mem_ball_self hs), image_subset_iff.2 hsub, ?_⟩
  exact F06.isConnected_compl_face
    (F06.sphereLike_of_isTopSphere P180.TargetSphereTopology_of)
    (F06.isFace_embedded_convex hψ isOpen_ball (convex_ball w s)
      isBounded_ball ⟨w, mem_ball_self hs⟩)

/-- A connected exterior lies in one complementary component. Thus at least
one of the two designated sides is contained in the neighborhood of the trace. -/
theorem side_subset_of_trace_subset {η : Loop} {U : Set ST3.Sphere}
    (hU : IsPreconnected Uᶜ) (ht : η.trace ⊆ U) :
    ∃ side : Bool, S08.sideDomain η side ⊆ U := by
  by_cases ho : ∃ z, z ∈ Uᶜ ∧
      z ∈ connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere)
  · obtain ⟨z, hz, hzo⟩ := ho
    have hc : Uᶜ ⊆ connectedComponentIn η.traceᶜ (OnePoint.infty : ST3.Sphere) := by
      rw [connectedComponentIn_eq hzo]
      exact hU.subset_connectedComponentIn hz (compl_subset_compl.2 ht)
    refine ⟨false, fun x hx => ?_⟩
    by_contra hxu
    exact hx (Or.inr (hc hxu))
  · refine ⟨true, fun x hx => ?_⟩
    by_contra hxu
    exact ho ⟨x, hxu, hx⟩

theorem small_loop_side {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ η : Loop, η.diameter ≤ ε →
      ∃ side : Bool, ∃ z : ST3.Sphere, S08.sideDomain η side ⊆ closedBall z r := by
  choose U hUo hzU hUr hUc using fun z => small_neighborhood z hr
  have hcov : ⋃ z, U z = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨z, hzU z⟩
  obtain ⟨ε, hε, he⟩ := CompactSpace.lebesgue_number_lemma U hUo hcov
  refine ⟨ε, hε, fun η hη => ?_⟩
  obtain ⟨z, hz⟩ := he η.trace (P170.trace_nonempty η) hη
  obtain ⟨side, hs⟩ := side_subset_of_trace_subset (hUc z).isPreconnected hz
  exact ⟨side, z, hs.trans ((hUr z).trans ball_subset_closedBall)⟩

theorem qualifying_large (μ : ℕ → Measure ST3.Sphere) (ν : Measure ST3.Sphere)
    (hw : FiniteWeakly μ ν) (ha : ∀ z, ν {z} = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0,
      (∀ η : Loop, ENNReal.ofReal δ < ν (S08.sideDomain η false) →
        ENNReal.ofReal δ < ν (S08.sideDomain η true) → ε < η.diameter) ∧
      ∀ᶠ n in atTop, ∀ η : Loop,
        ENNReal.ofReal δ < μ n (S08.sideDomain η false) →
        ENNReal.ofReal δ < μ n (S08.sideDomain η true) → ε < η.diameter := by
  obtain ⟨r, hr, hν, hμ⟩ := P180.UniformSmallBalls_of ST3.Sphere μ ν hw ha δ hδ
  obtain ⟨ε, hε, he⟩ := small_loop_side hr
  have hlarge (ρ : Measure ST3.Sphere)
      (hρ : ∀ z, ρ (closedBall z r) < ENNReal.ofReal δ) (η : Loop)
      (h0 : ENNReal.ofReal δ < ρ (S08.sideDomain η false))
      (h1 : ENNReal.ofReal δ < ρ (S08.sideDomain η true)) : ε < η.diameter := by
    by_contra hn
    obtain ⟨side, z, hz⟩ := he η (le_of_not_gt hn)
    have hu := (measure_mono hz).trans_lt (hρ z)
    cases side
    · exact (lt_asymm h0 hu)
    · exact (lt_asymm h1 hu)
  exact ⟨ε, hε, hlarge ν hν, hμ.mono fun n hn => hlarge (μ n) hn⟩

theorem qualifying_finite (μ : ℕ → Measure ST3.Sphere) (ν : Measure ST3.Sphere)
    (hw : FiniteWeakly μ ν) (ha : ∀ z, ν {z} = 0)
    (Γ : ℕ → LoopCollection) (Δ : LoopCollection)
    (l : ℕ → Loop → ℝ) (k : Loop → ℝ) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (qualifyingLoops ν Δ k a b δ).Finite ∧
      ∀ᶠ n in atTop, (qualifyingLoops (μ n) (Γ n) (l n) a b δ).Finite := by
  obtain ⟨ε, hε, hν, hμ⟩ := qualifying_large μ ν hw ha hδ
  constructor
  · exact (finite_large_occurrences Δ ε hε).subset fun i hi =>
      hν (occurrenceLoop i) hi.2.2.1 hi.2.2.2
  · filter_upwards [hμ] with n hn
    exact (finite_large_occurrences (Γ n) ε hε).subset fun i hi =>
      hn (occurrenceLoop i) hi.2.2.1 hi.2.2.2

end CriticalFK.P192
