import CriticalFK.P03Removal
import LQGMetric.Metric.InternalLimit
import Mathlib.Topology.Homeomorph.Lemmas

/-! Local agreement on the overlap determines the distances in two charts
after finitely many regular points have been removed. -/
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

def commonChartHomeomorph {Y Z S : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace S]
    {j : Y → S} {k : Z → S} (hj : IsEmbedding j) (hk : IsEmbedding k)
    {A : Set S} (hAj : A ⊆ range j) (hAk : A ⊆ range k) :
    (j ⁻¹' A) ≃ₜ (k ⁻¹' A) :=
  (hj.homeomorphOfSubsetRange hAj).trans (hk.homeomorphOfSubsetRange hAk).symm

theorem commonChartHomeomorph_agrees {Y Z S : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace S]
    {j : Y → S} {k : Z → S} (hj : IsEmbedding j) (hk : IsEmbedding k)
    {A : Set S} (hAj : A ⊆ range j) (hAk : A ⊆ range k) (x : j ⁻¹' A) :
    k (commonChartHomeomorph hj hk hAj hAk x) = j x := by
  exact congrArg Subtype.val ((hk.homeomorphOfSubsetRange hAk).apply_symm_apply
    ((hj.homeomorphOfSubsetRange hAj) x))

theorem distances_eq_of_common_local_geometry {Y Z S : Type*}
    [MetricSpace Y] [MetricSpace Z] [TopologicalSpace S]
    (hY : IsLengthSpace Y) (hZ : IsLengthSpace Z)
    {j : Y → S} {k : Z → S} (hj : IsEmbedding j) (hk : IsEmbedding k)
    {A : Set S} (hAj : A ⊆ range j) (hAk : A ⊆ range k)
    (hFj : (j ⁻¹' A)ᶜ.Finite) (hFk : (k ⁻¹' A)ᶜ.Finite)
    (hloopj : ∀ p ∉ j ⁻¹' A, HasShortSeparatingLoops p)
    (hloopk : ∀ p ∉ k ⁻¹' A, HasShortSeparatingLoops p)
    (hloc : ∀ p ∈ A, ∃ N ∈ 𝓝 p,
      ∀ (x y : Y) (u v : Z), j x ∈ N → j y ∈ N →
        j x = k u → j y = k v → edist x y = edist u v)
    (x y : Y) (u v : Z) (hx : j x ∈ A) (hy : j y ∈ A)
    (hxu : j x = k u) (hyv : j y = k v) : edist x y = edist u v := by
  let e := commonChartHomeomorph hj hk hAj hAk
  have he : IsLocalIsometryOn e := by
    intro z
    obtain ⟨N, hN, hn⟩ := hloc (j z) z.2
    refine ⟨(fun w : j ⁻¹' A => j w) ⁻¹' N,
      (hj.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hN, ?_⟩
    intro a ha b hb
    exact (hn a b (e a) (e b) ha hb
      (commonChartHomeomorph_agrees hj hk hAj hAk a).symm
      (commonChartHomeomorph_agrees hj hk hAj hAk b).symm).symm
  have hx' : (e ⟨x, hx⟩).1 = u := hk.injective
    ((commonChartHomeomorph_agrees hj hk hAj hAk ⟨x, hx⟩).trans hxu)
  have hy' : (e ⟨y, hy⟩).1 = v := hk.injective
    ((commonChartHomeomorph_agrees hj hk hAj hAk ⟨y, hy⟩).trans hyv)
  have hjdist := finite_removal hY (j ⁻¹' A)ᶜ hFj hloopj
    (show x ∉ (j ⁻¹' A)ᶜ from not_not.mpr hx)
    (show y ∉ (j ⁻¹' A)ᶜ from not_not.mpr hy)
  have hkdist := finite_removal hZ (k ⁻¹' A)ᶜ hFk hloopk
    (show u ∉ (k ⁻¹' A)ᶜ from not_not.mpr (by change k u ∈ A; rwa [← hxu]))
    (show v ∉ (k ⁻¹' A)ᶜ from not_not.mpr (by change k v ∈ A; rwa [← hyv]))
  simp only [compl_compl] at hjdist hkdist
  simpa only [hx', hy', hjdist, hkdist] using
    (internalEDist_eq_of_isLocalIsometryOn he ⟨x, hx⟩ ⟨y, hy⟩).symm

end CriticalFK.P03
