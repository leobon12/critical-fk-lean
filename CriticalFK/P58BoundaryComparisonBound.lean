import CriticalFK.P58BoundaryComparison

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

lemma comparison_bound {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (ha : Admissible z r K a) {b n : ℝ} (hb : 0 ≤ b) (hn : a ≤ n)
    {H : ℝ × ℝ → ℝ} (hH : ∀ q, 0 ≤ H q)
    (hP : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ k k' : Option ℝ,
      KindOK k → KindOK k' → ∀ T ≥ 2 * n, ∀ T' ≥ 2 * n,
      (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤ H (x,y))
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    {k k' : Option ℝ} (hk : KindOK k) (hk' : KindOK k') {T T' : ℝ}
    (hT : 2 * n ≤ T) (hT' : 2 * n ≤ T') {c d : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ‖pairDiff (S01.diskLaw z r) (scaledDensity c f b n k T)
      (scaledDensity d f b n k' T') (x,y)‖ ≤ 4 * M ^ 2 * H (x,y) := by
  letI := diskLaw_probability z r
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  have hnT : n ≤ T := by linarith
  have hnT' : n ≤ T' := by linarith
  have hv := scaled_version ha hb hn hnT hk hf hM hfM c
  have hv' := scaled_version ha hb hn hnT' hk' hf hM hfM d
  have hh := pairDiff_norm_bound hv hv' (x,y)
    (scaled_pair_bound ha hb hn hnT hnT hk hk hc hc hf hM hfM (hH _) (hP x hx y hy hxy k k hk hk T hT T hT))
    (scaled_pair_bound ha hb hn hnT hnT' hk hk' hc hd hf hM hfM (hH _) (hP x hx y hy hxy k k' hk hk' T hT T' hT'))
    (scaled_pair_bound ha hb hn hnT' hnT hk' hk hd hc hf hM hfM (hH _) (hP x hx y hy hxy k' k hk' hk T' hT' T hT))
    (scaled_pair_bound ha hb hn hnT' hnT' hk' hk' hd hd hf hM hfM (hH _) (hP x hx y hy hxy k' k' hk' hk' T' hT' T' hT'))
  simpa only [mul_assoc] using hh

lemma comparison_eventual {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (ha : Admissible z r K a) {b n : ℝ} (hb : 0 ≤ b) (hn : a ≤ n)
    {H : ℝ × ℝ → ℝ} (hH : ∀ q, 0 ≤ H q) (iH : Integrable H (pairVolume K)) {ε : ℝ}
    (he : (∫ q in diagonalBand n, H q ∂pairVolume K) ≤ ε)
    (hP : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∀ k k' : Option ℝ,
      KindOK k → KindOK k' → ∀ T ≥ 2 * n, ∀ T' ≥ 2 * n,
      (∫ h, density b n k T h x * density b n k' T' h y ∂S01.diskLaw z r) ≤ H (x,y))
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    {k k' : ι → Option ℝ} {T T' : ι → ℝ} {c d : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (hvalid : ∀ᶠ p in l, KindOK (k p) ∧ KindOK (k' p) ∧ 2 * n ≤ T p ∧ 2 * n ≤ T' p)
    (hlim : ∀ x ∈ K, ∀ y ∈ K, Real.exp (1 - n) ≤ ‖x - y‖ →
      Tendsto (fun p => pairDiff (S01.diskLaw z r) (scaledDensity c f b n (k p) (T p))
        (scaledDensity d f b n (k' p) (T' p)) (x,y)) l (𝓝 0))
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ p in l, (∫ h, (c * S32.mass f (density b n (k p) (T p)) h -
      d * S32.mass f (density b n (k' p) (T' p)) h) ^ 2 ∂S01.diskLaw z r) ≤ 4 * M ^ 2 * ε + ζ := by
  letI := diskLaw_probability z r
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using ha.2.1.measure_lt_top⟩
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  have hv : ∀ᶠ p in l, BoundedKernel (S01.diskLaw z r) (scaledDensity c f b n (k p) (T p)) ∧
      BoundedKernel (S01.diskLaw z r) (scaledDensity d f b n (k' p) (T' p)) := by
    filter_upwards [hvalid] with p hp
    exact ⟨scaled_version ha hb hn (by linarith [hp.2.2.1]) hp.1 hf hM hfM c,
      scaled_version ha hb hn (by linarith [hp.2.2.2]) hp.2.1 hf hM hfM d⟩
  have hbnd : ∀ᶠ p in l, ∀ᵐ q ∂pairVolume K,
      ‖pairDiff (S01.diskLaw z r) (scaledDensity c f b n (k p) (T p))
        (scaledDensity d f b n (k' p) (T' p)) q‖ ≤ (4 * M ^ 2) * H q := by
    filter_upwards [hvalid] with p hp
    filter_upwards [pairVolume_ae ha.2.1.measurableSet] with q hq
    exact comparison_bound ha hb hn hH hP hf hM hfM hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hc hd hq.1 hq.2.1 hq.2.2
  have hl : ∀ᵐ q ∂pairVolume K, q ∉ diagonalBand n →
      Tendsto (fun p => pairDiff (S01.diskLaw z r) (scaledDensity c f b n (k p) (T p))
        (scaledDensity d f b n (k' p) (T' p)) q) l (𝓝 0) := by
    filter_upwards [pairVolume_ae ha.2.1.measurableSet] with q hq
    intro hfar
    exact hlim q.1 hq.1 q.2 hq.2.1 (le_of_not_gt hfar)
  have hh := eventual_square_bound (ν := volume.restrict K) (measurableSet_diagonalBand n)
    (iH.const_mul (4 * M ^ 2)) (E := 4 * M ^ 2 * ε)
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left he (by positivity))
    hv hbnd hl hζ
  simpa only [scaled_mass hf] using hh

end CriticalFK.P58.Boundary
