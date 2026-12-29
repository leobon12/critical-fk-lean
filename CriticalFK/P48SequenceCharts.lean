import CriticalFK.P48SequenceTopology
import CriticalFK.P48ChartJacobian

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical OnePoint
namespace CriticalFK.P48
open ST2 S01 P10

def sequenceMap (f : ℕ → Sphere → Sphere) (g : Sphere → Sphere)
    (a : OnePoint ℕ) : Sphere → Sphere := a.elim g f

theorem chart_compact_neighborhood {g : Sphere → Sphere} (hg : Continuous g)
    (i j : Bool) {z : ℂ} (hz : z ∈ chartDomain g i j) :
    ∃ K : Set ℂ, IsCompact K ∧ K ∈ 𝓝 z ∧ K ⊆ chartDomain g i j := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp ((chartDomain_isOpen hg i j).mem_nhds hz)
  exact ⟨Metric.closedBall z (ε / 2), isCompact_closedBall _ _,
    Metric.closedBall_mem_nhds _ (half_pos hε),
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hs⟩

theorem sequenceMap_chart_derivative {f : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    (hf : ∀ n, SmoothSphereMap (f n)) (hg : SmoothSphereMap g)
    (hfg : SmoothMapConvergence f g) (i j : Bool) (m : ℕ)
    (a : OnePoint ℕ) (z : ℂ) (hz : z ∈ chartDomain (sequenceMap f g a) i j) :
    ContinuousAt (fun p : OnePoint ℕ × ℂ =>
      iteratedFDeriv ℝ m (chartRead (sequenceMap f g p.1) i j) p.2) (a, z) := by
  have he : (fun p : OnePoint ℕ × ℂ =>
      iteratedFDeriv ℝ m (chartRead (sequenceMap f g p.1) i j) p.2) =
      fun p => p.1.elim (iteratedFDeriv ℝ m (chartRead g i j))
        (fun n => iteratedFDeriv ℝ m (chartRead (f n) i j)) p.2 := by
    funext p
    induction p.1 using OnePoint.rec <;> rfl
  rw [he]
  induction a using OnePoint.rec with
  | infty =>
    obtain ⟨K, hK, hKz, hKD⟩ := chart_compact_neighborhood hg.1 i j hz
    exact seqExtension_continuousAt_infty hKz
      ((smoothMap_chartAt hg i j hz).continuousAt_iteratedFDeriv (by simp))
      ((hfg i j K hK hKD).2 m)
  | coe n =>
    exact seqExtension_continuousAt_coe
      ((smoothMap_chartAt (hf n) i j hz).continuousAt_iteratedFDeriv (by simp))

theorem sequenceMap_chart_domain {f : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    (hf : ∀ n, SmoothSphereMap (f n)) (hg : SmoothSphereMap g)
    (hfg : SmoothMapConvergence f g) (i j : Bool)
    (a : OnePoint ℕ) (z : ℂ) (hz : z ∈ chartDomain (sequenceMap f g a) i j) :
    ∀ᶠ p : OnePoint ℕ × ℂ in 𝓝 (a, z), p.2 ∈ chartDomain (sequenceMap f g p.1) i j := by
  induction a using OnePoint.rec with
  | infty =>
    obtain ⟨K, hK, hKz, hKD⟩ := chart_compact_neighborhood hg.1 i j hz
    have ha : ∀ᶠ a : OnePoint ℕ in 𝓝 ∞, K ⊆ chartDomain (sequenceMap f g a) i j :=
      eventually_onePoint_nat hKD ((hfg i j K hK hKD).1)
    filter_upwards [continuousAt_fst.tendsto ha, continuousAt_snd.tendsto hKz] with p hp hpz
    exact hp hpz
  | coe n =>
    have hn : {(n : OnePoint ℕ)} ∈ 𝓝 (n : OnePoint ℕ) := by
      rw [OnePoint.nhds_coe_eq]; simp
    have hzn := (chartDomain_isOpen (hf n).1 i j).mem_nhds hz
    filter_upwards [continuousAt_fst.tendsto hn, continuousAt_snd.tendsto hzn] with p hp hpz
    have hp' : p.1 = (n : OnePoint ℕ) := hp
    change p.2 ∈ chartDomain (f n) i j at hpz
    simpa only [hp', sequenceMap, OnePoint.elim_some] using hpz

theorem sequenceMap_continuous {f : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    (hf : ∀ n, SmoothSphereMap (f n)) (hg : SmoothSphereMap g)
    (hfg : SmoothMapConvergence f g) :
    Continuous (fun p : OnePoint ℕ × Sphere => sequenceMap f g p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, x⟩
  let i := chartIndex x
  let j := chartIndex (sequenceMap f g a x)
  let z := chartCoordinate i x
  have hx : x ≠ chartPole i := ne_chartPole_chartIndex x
  have hz : z ∈ chartDomain (sequenceMap f g a) i j := by
    change sequenceMap f g a (chartPoint i (chartCoordinate i x)) ≠ chartPole j
    rw [chartPoint_coordinate i hx]
    exact ne_chartPole_chartIndex _
  have hjet := sequenceMap_chart_derivative hf hg hfg i j 0 a z hz
  have hread : ContinuousAt (fun p : OnePoint ℕ × ℂ =>
      chartRead (sequenceMap f g p.1) i j p.2) (a, z) := by
    have h := (continuousMultilinearCurryFin0 ℝ ℂ ℂ).continuous.continuousAt.comp hjet
    exact h
  have hcr : ContinuousAt (fun p : OnePoint ℕ × Sphere => chartCoordinate i p.2) (a, x) := by
    exact (chartCoordinate_continuousAt i (x := x) hx).comp
      (continuousAt_snd : ContinuousAt (Prod.snd : OnePoint ℕ × Sphere → Sphere) (a, x))
  have hcoord : ContinuousAt (fun p : OnePoint ℕ × Sphere => (p.1, chartCoordinate i p.2)) (a, x) :=
    continuousAt_fst.prodMk hcr
  have hvalue : ContinuousAt (fun p : OnePoint ℕ × Sphere =>
      chartPoint j (chartRead (sequenceMap f g p.1) i j (chartCoordinate i p.2))) (a, x) :=
    (chartPoint_continuous j).continuousAt.comp
      (hread.comp_of_eq hcoord rfl)
  have hEq : (fun p : OnePoint ℕ × Sphere => sequenceMap f g p.1 p.2) =ᶠ[𝓝 (a, x)]
      fun p => chartPoint j (chartRead (sequenceMap f g p.1) i j (chartCoordinate i p.2)) := by
    have hD := hcoord.tendsto (sequenceMap_chart_domain hf hg hfg i j a z hz)
    have hX : ∀ᶠ p : OnePoint ℕ × Sphere in 𝓝 (a, x), p.2 ≠ chartPole i :=
      (continuousAt_snd : ContinuousAt (Prod.snd : OnePoint ℕ × Sphere → Sphere) (a, x)).tendsto
        (isOpen_compl_singleton.mem_nhds hx)
    filter_upwards [hD, hX] with p hp hpX
    rw [chartRead, chartPoint_coordinate j hp, chartPoint_coordinate i hpX]
  exact hvalue.congr_of_eventuallyEq hEq

theorem smoothMapConvergence_pointwise {f : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    (hf : ∀ n, SmoothSphereMap (f n)) (hg : SmoothSphereMap g)
    (hfg : SmoothMapConvergence f g) (x : Sphere) :
    Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  have h := (sequenceMap_continuous hf hg hfg).comp (continuous_id.prodMk (continuous_const (y := x)))
  exact (OnePoint.continuous_iff_from_nat _).mp h

end CriticalFK.P48
