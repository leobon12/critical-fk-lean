import CriticalFK.P58BoundaryComparisonBound

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

lemma critical_scaled_pair_limit (hF : S32.C1_FarLimits)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n : ℝ} (hb : 0 < b) (hn : a ≤ n) {x y : ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hfar : Real.exp (1 - n) ≤ ‖x - y‖)
    {ι : Type*} {l : Filter ι} {p p' : ι → ℝ × ℝ}
    (hp : Tendsto p l criticalFilter) (hp' : Tendsto p' l criticalFilter)
    (c d : ℝ) (f : C(ℝ, ℝ)) :
    Tendsto (fun t => ∫ h, scaledDensity c f b n (some (p t).1) (p t).2 h x *
      scaledDensity d f b n (some (p' t).1) (p' t).2 h y ∂S01.diskLaw z r) l
      (𝓝 (((c * f x) * (d * f y)) * pairLimit z r b n x y)) := by
  apply tendsto_scaled_pair
  exact ((hF z r K a ha b hb n hn x hx y hy hfar).1).comp (hp.prodMk hp')

lemma critical_difference_tendsto (hF : S32.C1_FarLimits)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n : ℝ} (hb : 0 < b) (hn : a ≤ n) {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hfar : Real.exp (1 - n) ≤ ‖x - y‖) :
    Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => pairDiff (S01.diskLaw z r)
      (scaledDensity 1 f b n (some p.1.1) p.1.2)
      (scaledDensity 1 f b n (some p.2.1) p.2.2) (x,y))
      (criticalFilter ×ˢ criticalFilter) (𝓝 0) := by
  letI := diskLaw_probability z r
  have hv : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in criticalFilter ×ˢ criticalFilter,
      BoundedKernel (S01.diskLaw z r) (scaledDensity 1 f b n (some p.1.1) p.1.2) ∧
      BoundedKernel (S01.diskLaw z r) (scaledDensity 1 f b n (some p.2.1) p.2.2) := by
    filter_upwards [(critical_eventually n).prod_mk (critical_eventually n)] with p hp
    exact ⟨scaled_version ha hb.le hn hp.1.2 (fun δ hδ => by cases hδ; exact hp.1.1) hf hM hfM 1,
      scaled_version ha hb.le hn hp.2.2 (fun δ hδ => by cases hδ; exact hp.2.1) hf hM hfM 1⟩
  have t1 : Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1)
      (criticalFilter ×ˢ criticalFilter) criticalFilter := tendsto_fst
  have t2 : Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2)
      (criticalFilter ×ˢ criticalFilter) criticalFilter := tendsto_snd
  exact tendsto_pairDiff hv (x,y)
    (critical_scaled_pair_limit hF ha hb hn hx hy hfar t1 t1 1 1 f)
    (critical_scaled_pair_limit hF ha hb hn hx hy hfar t1 t2 1 1 f)
    (critical_scaled_pair_limit hF ha hb hn hx hy hfar t2 t1 1 1 f)
    (critical_scaled_pair_limit hF ha hb hn hx hy hfar t2 t2 1 1 f) (by ring)

end CriticalFK.P58.Boundary
