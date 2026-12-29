import CriticalFK.P58BoundaryCriticalLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

lemma pairLimit_symm (z : ℝ) (r b n : ℝ) (x y : ℝ) :
    pairLimit z r b n y x = pairLimit z r b n x y := by
  unfold pairLimit
  simp only [mul_comm]

def shCoefficient : ℝ := 1 / Real.sqrt (2 * Real.pi)

lemma shCoefficient_mem : shCoefficient ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    nlinarith [Real.pi_gt_three]
  exact ⟨by unfold shCoefficient; positivity,
    (div_le_one (Real.sqrt_pos.mpr hp)).mpr hs⟩

lemma sh_scaled_pair_limit (hF : S32.C1_FarLimits)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n : ℝ} (hb : 0 < b) (hn : a ≤ n) {x y : ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hfar : Real.exp (1 - n) ≤ ‖x - y‖)
    {ι : Type*} {l : Filter ι} {T T' : ι → ℝ}
    (hT : Tendsto T l atTop) (hT' : Tendsto T' l atTop)
    (c d : ℝ) (f : C(ℝ, ℝ)) :
    Tendsto (fun t => ∫ h, scaledDensity c f b n none (T t) h x *
      scaledDensity d f b n none (T' t) h y ∂S01.diskLaw z r) l
      (𝓝 (((c * f x) * (d * f y)) * (pairLimit z r b n x y / (2 * Real.pi)))) := by
  apply tendsto_scaled_pair
  exact ((hF z r K a ha b hb n hn x hx y hy hfar).2.2).comp (hT.prodMk hT')

lemma sh_critical_scaled_pair_limit (hF : S32.C1_FarLimits)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n : ℝ} (hb : 0 < b) (hn : a ≤ n) {x y : ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hfar : Real.exp (1 - n) ≤ ‖x - y‖)
    {ι : Type*} {l : Filter ι} {T : ι → ℝ} {p : ι → ℝ × ℝ}
    (hT : Tendsto T l atTop) (hp : Tendsto p l criticalFilter)
    (c d : ℝ) (f : C(ℝ, ℝ)) :
    Tendsto (fun t => ∫ h, scaledDensity c f b n none (T t) h x *
      scaledDensity d f b n (some (p t).1) (p t).2 h y ∂S01.diskLaw z r) l
      (𝓝 (((c * f x) * (d * f y)) * (pairLimit z r b n x y / Real.sqrt (2 * Real.pi)))) := by
  apply tendsto_scaled_pair
  exact ((hF z r K a ha b hb n hn x hx y hy hfar).2.1).comp (hT.prodMk hp)

lemma critical_sh_scaled_pair_limit (hF : S32.C1_FarLimits)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n : ℝ} (hb : 0 < b) (hn : a ≤ n) {x y : ℝ}
    (hx : x ∈ K) (hy : y ∈ K) (hfar : Real.exp (1 - n) ≤ ‖x - y‖)
    {ι : Type*} {l : Filter ι} {p : ι → ℝ × ℝ} {T : ι → ℝ}
    (hp : Tendsto p l criticalFilter) (hT : Tendsto T l atTop)
    (c d : ℝ) (f : C(ℝ, ℝ)) :
    Tendsto (fun t => ∫ h, scaledDensity c f b n (some (p t).1) (p t).2 h x *
      scaledDensity d f b n none (T t) h y ∂S01.diskLaw z r) l
      (𝓝 (((c * f x) * (d * f y)) * (pairLimit z r b n x y / Real.sqrt (2 * Real.pi)))) := by
  have hh := sh_critical_scaled_pair_limit hF ha hb hn hy hx
    (by simpa only [norm_sub_rev] using hfar) hT hp d c f
  simpa only [pairLimit_symm z r b n x y, mul_comm] using hh

lemma sh_difference_tendsto (hF : S32.C1_FarLimits)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ} (ha : Admissible z r K a)
    {b n : ℝ} (hb : 0 < b) (hn : a ≤ n) {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hfar : Real.exp (1 - n) ≤ ‖x - y‖) :
    Tendsto (fun p : ℝ × ℝ => pairDiff (S01.diskLaw z r)
      (scaledDensity 1 f b n none p.1)
      (scaledDensity shCoefficient f b n (some 0) p.2) (x,y))
      (atTop ×ˢ atTop) (𝓝 0) := by
  letI := diskLaw_probability z r
  have hv : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      BoundedKernel (S01.diskLaw z r) (scaledDensity 1 f b n none p.1) ∧
      BoundedKernel (S01.diskLaw z r) (scaledDensity shCoefficient f b n (some 0) p.2) := by
    filter_upwards [(eventually_ge_atTop n).prod_mk (eventually_ge_atTop n)] with p hp
    exact ⟨scaled_version ha hb.le hn hp.1 (fun δ hδ => by cases hδ) hf hM hfM 1,
      scaled_version ha hb.le hn hp.2 (fun δ hδ => by cases hδ; exact ⟨le_rfl, gapMax_mem.1.le⟩) hf hM hfM shCoefficient⟩
  have t1 : Tendsto (fun p : ℝ × ℝ => p.1) (atTop ×ˢ atTop) atTop := tendsto_fst
  have t2 : Tendsto (fun p : ℝ × ℝ => p.2) (atTop ×ˢ atTop) atTop := tendsto_snd
  have tc : Tendsto (fun p : ℝ × ℝ => ((0 : ℝ),p.2)) (atTop ×ˢ atTop) criticalFilter :=
    critical_zero_tendsto.comp t2
  refine tendsto_pairDiff hv (x,y)
    (sh_scaled_pair_limit hF ha hb hn hx hy hfar t1 t1 1 1 f)
    (sh_critical_scaled_pair_limit hF ha hb hn hx hy hfar t1 tc 1 shCoefficient f)
    (critical_sh_scaled_pair_limit hF ha hb hn hx hy hfar tc t1 shCoefficient 1 f)
    (critical_scaled_pair_limit hF ha hb hn hx hy hfar tc tc shCoefficient shCoefficient f) ?_
  have hs : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp [shCoefficient]
  have he : pairLimit z r b n x y / (2 * Real.pi) =
      pairLimit z r b n x y / Real.sqrt (2 * Real.pi) ^ 2 := by rw [hs]
  rw [he]
  field_simp
  <;> ring

end CriticalFK.P58.Boundary
