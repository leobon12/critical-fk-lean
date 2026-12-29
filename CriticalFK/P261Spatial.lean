import CriticalFK.P261Approximation
import CriticalFK.S09StatementsSpatial
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # U5.16b and E5.3 for the comparison presentation (pp. 80 and 81), without hypotheses -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P261
open S09

/-- The target of the comparison is a topological sphere. -/
def sphereHomeo : ST3.Sphere ≃ₜ F06.Sphere :=
  onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])

theorem locallyPathConnected_sphere : LocallyPathConnectedSpace ST3.Sphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace F06.Sphere :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact sphereHomeo.symm.locallyPathConnectedSpace

variable {x : ℕ → FiniteSample} (p : ComparisonPresentation x)

/-- Any two lifts to one flag have close limiting images, uniformly over all flags. -/
theorem lifted_mesh (h : PresentationInput p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u v, LiftedFlagPairs p n u v → dist (p.quotient u) (p.quotient v) < ε := by
  have hloc := h.2.2.2.2.2.2.2.2.1
  have hfin := h.2.2.2.2.2.2.2.2.2.1 ε hε
  have haddr := h.2.2.2.2.2.2.2.2.2.2.1
  have hF : ∀ᶠ n in atTop, ∀ a ∈ {a | ε ≤ Metric.diam (p.data.limitCell a)},
      ∀ zw ∈ p.localPairs n a, dist zw.1 zw.2 < ε :=
    (eventually_all_finite hfin).2 fun a _ => hloc a ε hε
  refine hF.mono fun n hn u v huv => ?_
  obtain ⟨a, ha, hu, hv⟩ := haddr n u v huv
  rcases le_or_gt ε (Metric.diam (p.data.limitCell a)) with hd | hd
  · exact hn a hd (p.quotient u, p.quotient v) ha
  · have hb : Bornology.IsBounded (p.data.limitCell a) := Metric.isBounded_of_compactSpace
    exact (Metric.dist_le_diam_of_mem hb hu hv).trans_lt hd

/-- The guarded choice in `comparisonMaps` succeeds. -/
theorem maps_exist (h : PresentationInput p) :
    ∃ G : ∀ n, Source (x n) → ST3.Sphere, (∀ n, Continuous (G n)) ∧
      F06.UniformlyNear (fun n u => G n (p.source n u)) (fun _ u => p.quotient u) := by
  have hmesh := fun ε (hε : 0 < ε) => lifted_mesh p h hε
  obtain ⟨-, -, -, hs, hdeg, -, hflag, -⟩ := h
  obtain ⟨G, hG, hnear⟩ := diagonal_choice (X := fun n => Source (x n)) (S := ST3.Sphere)
    (fun n ε G => Continuous G ∧ ∀ u, dist (G (p.source n u)) (p.quotient u) < ε)
    (fun n a b G hab hG => ⟨hG.1, fun u => (hG.2 u).trans_le hab⟩)
    (by
      intro ε hε
      obtain ⟨η, hη, H⟩ := approx_factor sphereHomeo hε
      filter_upwards [hmesh η hη] with n hn
      obtain ⟨e, -⟩ := hdeg n
      have : CompactSpace (Source (x n)) := e.symm.compactSpace
      have : T2Space (Source (x n)) := e.symm.t2Space
      refine H ST3.Sphere (Source (x n)) (p.source n) p.quotient (hs n) fun u v huv => ?_
      obtain ⟨f, hf⟩ := hflag n (p.source n u)
      exact hn u v ⟨f, hf, huv ▸ hf⟩)
    (fun _ G => Continuous G) (fun _ _ _ hG => hG.1) (fun _ _ => continuous_const)
  refine ⟨G, hG, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnear ε hε)
  exact ⟨N, fun n hn u => (hN n hn).2 u⟩

theorem maps_spec (h : PresentationInput p) :
    (∀ n, Continuous (comparisonMaps p n)) ∧
      F06.UniformlyNear (fun n u => comparisonMaps p n (p.source n u))
        (fun _ u => p.quotient u) := by
  have hex := maps_exist p h
  rw [comparisonMaps, dite_eq_left hex]
  exact hex.choose_spec

/-- **U5.16b**, p. 80, without hypotheses. -/
theorem U5_16b_of : CriticalFK.S09.U5_16b := by
  intro x p h
  obtain ⟨hc, hn⟩ := maps_spec p h
  have hmesh := fun ε (hε : 0 < ε) => lifted_mesh p h hε
  have hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u,
      dist (comparisonMaps p n (p.source n u)) (p.quotient u) < ε :=
    fun ε hε => eventually_atTop.2 (hn ε hε)
  obtain ⟨hq, -, -, hs, -, hassign, -, -, -, -, -, hcell, hobs⟩ := h
  refine ⟨hc, hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hn ε hε
    refine ⟨N, fun n hnN z => ?_⟩
    obtain ⟨u, rfl⟩ := hq z
    exact ⟨p.source n u, hN n hnN u⟩
  · intro ε hε
    filter_upwards [hnear ε hε] with n hn' a z hz
    rw [hassign n a] at hz
    obtain ⟨u, rfl, rfl⟩ := hz
    exact hn' u
  · intro ε hε
    filter_upwards [hnear (ε / 3) (by positivity), hmesh (ε / 3) (by positivity)]
      with n hn' hm f a b ha hb
    obtain ⟨u, rfl⟩ := hs n a
    obtain ⟨v, rfl⟩ := hs n b
    have h1 := hn' u
    have h2 := hn' v
    have h3 := hm u v ⟨f, ha, hb⟩
    have h4 := dist_triangle4_right (comparisonMaps p n (p.source n u))
      (comparisonMaps p n (p.source n v)) (p.quotient u) (p.quotient v)
    linarith
  · intro a ε hε
    filter_upwards [hnear (ε / 2) (by positivity), hcell a (ε / 2) (by positivity)]
      with n hn' hc' y hy
    obtain ⟨u, rfl⟩ := hs n y
    obtain ⟨z, hz, hd⟩ := hc' u hy
    refine ⟨z, hz, ?_⟩
    have := dist_triangle (comparisonMaps p n (p.source n u)) (p.quotient u) z
    linarith [hn' u]
  · intro j ε hε
    filter_upwards [hnear (ε / 2) (by positivity), hobs j (ε / 2) (by positivity)]
      with n hn' ho t
    obtain ⟨u, hu⟩ := hs n (p.data.observation n j t)
    rw [← hu]
    have := dist_triangle (comparisonMaps p n (p.source n u)) (p.quotient u)
      (p.data.limitObservation j t)
    linarith [hn' u, ho t u hu]

/-- **E5.3**, pp. 80–81, without hypotheses. The fibre of the monotone quotient over the common
limit is connected, so lifts to the common sphere join near it; the path is pushed forward. -/
theorem E5_3_of : CriticalFK.S09.E5_3 := by
  intro x p h r hr a b z ha hb ε hε
  have := locallyPathConnected_sphere
  obtain ⟨-, hn⟩ := maps_spec p h
  obtain ⟨-, hfib, -, hs, -⟩ := h
  obtain ⟨δ, hδ, hjoin⟩ := fibre_joining p.quotient z (hfib z) (half_pos hε)
  have hnear : ∀ η > 0, ∀ᶠ j in atTop, ∀ u,
      dist (comparisonMaps p (r j) (p.source (r j) u)) (p.quotient u) < η :=
    fun η hη => hr.eventually (eventually_atTop.2 (hn η hη))
  apply eventually_atTop.1
  filter_upwards [hnear (δ / 2) (by positivity), hnear (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 ha (δ / 2) (by positivity),
    Metric.tendsto_nhds.1 hb (δ / 2) (by positivity)] with j h1 h2 h3 h4
  obtain ⟨u, hu⟩ := hs (r j) (a j)
  obtain ⟨v, hv⟩ := hs (r j) (b j)
  have hu' : dist (p.quotient u) z < δ := by
    have := dist_triangle_left (p.quotient u) z (comparisonMaps p (r j) (p.source (r j) u))
    have h5 := h1 u
    rw [hu] at this h5
    linarith
  have hv' : dist (p.quotient v) z < δ := by
    have := dist_triangle_left (p.quotient v) z (comparisonMaps p (r j) (p.source (r j) v))
    have h5 := h1 v
    rw [hv] at this h5
    linarith
  obtain ⟨γ, hγ⟩ := hjoin u v hu' hv'
  refine ⟨(γ.map (p.source (r j)).continuous).cast hu.symm hv.symm, fun t => ?_⟩
  have h6 := dist_triangle (comparisonMaps p (r j) (p.source (r j) (γ t))) (p.quotient (γ t)) z
  change dist (comparisonMaps p (r j) (p.source (r j) (γ t))) z < ε
  linarith [h2 (γ t), hγ t]

end CriticalFK.P261
