import CriticalFK.P03LocalLoops
import CriticalFK.P02InternalLocal
import CriticalFK.P02ConformalFields
import CriticalFK.P03WholePlane
import SLUMetricAPI2

/-! The separating-loop property for continuous local distance codes. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

def CodeShortLoops {U : Window} (d : P02.Distance U) : Prop :=
  ∀ hd : P02.IsLocalLengthMetric d, ∀ x : U,
    @HasShortSeparatingLoops U (P02.metricSpace d hd).toPseudoEMetricSpace x

def includeWindow {V U : Window} (hVU : V ≤ U) : V → U :=
  fun x => ⟨x.1, hVU x.2⟩

theorem includeWindow_openEmbedding {V U : Window} (hVU : V ≤ U) :
    IsOpenEmbedding (includeWindow hVU) :=
  U.isOpen.isOpenEmbedding_subtypeVal.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal

theorem internal_code_loops_iff {U V : Window} (hVU : V ≤ U)
    (d : P02.Distance U) (hd : P02.IsLocalLengthMetric d)
    (e : P02.Distance V) (he : P02.IsLocalLengthMetric e)
    (hint : ∀ x y : V,
      P02.internalDistance d {z | z.1 ∈ (V : Set ℂ)}
        (includeWindow hVU x) (includeWindow hVU y) = e (x, y)) (p : V) :
    @HasShortSeparatingLoops U (P02.metricSpace d hd).toPseudoEMetricSpace
      (includeWindow hVU p) ↔
    @HasShortSeparatingLoops V (P02.metricSpace e he).toPseudoEMetricSpace p := by
  apply @shortLoops_openEmbedding_iff V U (P02.metricSpace e he).toPseudoEMetricSpace
    (P02.metricSpace d hd).toPseudoEMetricSpace (includeWindow hVU)
    (includeWindow_openEmbedding hVU) p
  have hVo : IsOpen {z : U | z.1 ∈ (V : Set ℂ)} :=
    V.isOpen.preimage continuous_subtype_val
  obtain ⟨N, hN, _, hdist⟩ := P02.internalDistance_locally_eq d hd _ hVo
    (includeWindow hVU p) p.2
  refine ⟨includeWindow hVU ⁻¹' N,
    (includeWindow_openEmbedding hVU).continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
  intro x hx y hy
  change e (x, y) = d (includeWindow hVU x, includeWindow hVU y)
  rw [← hint, hdist _ hx _ hy]

theorem code_loops_restrict {U V : Window} (hVU : V ≤ U)
    (d : P02.Distance U) (hd : P02.IsLocalLengthMetric d)
    (e : P02.Distance V)
    (hint : ∀ x y : V,
      P02.internalDistance d {z | z.1 ∈ (V : Set ℂ)}
        (includeWindow hVU x) (includeWindow hVU y) = e (x, y))
    (hloops : CodeShortLoops d) : CodeShortLoops e := by
  intro he p
  exact (internal_code_loops_iff hVU d hd e he hint p).mp (hloops hd _)

theorem code_loops_whole_plane
    (ξ : Ioi (0 : ℝ)) (D : P02.DGMetric) (hD : P02.IsCriticalDG ξ D)
    (M : P02.MetricRule) (hM : P02.LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsWholePlaneGFF g P) :
    ∀ᵐ ω ∂P, CodeShortLoops (M ⊤ (LQGMetric.restrictTo ⊤ (g ω))) := by
  have hpc := LQGMetric.GM.isGFFPlusCont_of_isWholePlaneGFF hg
  filter_upwards [whole_plane_surrounding_loops hD.1 hD.2 P g hg,
    P01.critical_topology hD.1 hD.2 P g hpc, hD.2.2.1 P g hpc,
    hM.reference P g hpc ⊤] with ω hloops htop hlength href
  intro hd p
  let j : (⊤ : Window) → (D (g ω)).Space := fun x => (D (g ω)).pt x.1
  have hj : IsOpenEmbedding j :=
    htop.2.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  apply @shortLoops_of_openEmbedding (⊤ : Window) (D (g ω)).Space
    (P02.metricSpace _ hd).toPseudoEMetricSpace _ j hj p
  · refine ⟨univ, univ_mem, fun x _ y _ => ?_⟩
    change M ⊤ (LQGMetric.restrictTo ⊤ (g ω)) (x, y) = D (g ω) (x.1, y.1)
    rw [href]
    exact ((D (g ω)).isLengthSpace_iff_internal_univ.mp hlength x.1 y.1).symm
  · exact hloops p.1

theorem code_loops_reference
    (ξ : Ioi (0 : ℝ)) (D : P02.DGMetric) (hD : P02.IsCriticalDG ξ D)
    (M : P02.MetricRule) (hM : P02.LocalMetricSystem ξ D M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsWholePlaneGFF g P) (U : Window) :
    ∀ᵐ ω ∂P, CodeShortLoops (M U (LQGMetric.restrictTo U (g ω))) := by
  have hac := P02.locallyAC_wholePlane P g hg ⊤
  have he (h : LQGMetric.DistC) :
      restrictField U (LQGMetric.restrictTo ⊤ h) = LQGMetric.restrictTo U h := by
    rw [← P02.restrictField_eq_restrictTo,
      ← P02.restrictField_eq_restrictTo,
      P02.restrictField_restrict le_top le_top, P02.restrictField_eq_restrictTo]
  filter_upwards [code_loops_whole_plane ξ D hD M hM P g hg,
    hM.local_length P ⊤ _ hac, hM.restriction P ⊤ U le_top _ hac] with ω hlo hd hr
  apply code_loops_restrict le_top _ hd _ _ hlo
  intro x y
  simpa only [he, includeWindow] using hr x y

end CriticalFK.P03
