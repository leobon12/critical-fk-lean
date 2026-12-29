import CriticalFK.S01DefsLocal
import LBMHigherDim.Field.FieldClass

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P42

/-- The uniform error, with value zero when its range is unbounded. -/
def compactError (K : Set ℂ) (f g : ℂ → ℝ) : ℝ :=
  sSup (insert 0 ((fun z => |f z - g z|) '' K))

theorem compactError_nonneg (K : Set ℂ) (f g : ℂ → ℝ) :
    0 ≤ compactError K f g := by
  by_cases hb : BddAbove (insert 0 ((fun z => |f z - g z|) '' K))
  · exact le_csSup hb (mem_insert _ _)
  · simp only [compactError, Real.sSup_of_not_bddAbove hb, le_refl]

theorem compactError_le {K : Set ℂ} {f g : ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ z ∈ K, |f z - g z| ≤ a) : compactError K f g ≤ a := by
  apply csSup_le (insert_nonempty _ _)
  rintro x (rfl | ⟨z, hz, rfl⟩)
  · exact ha
  · exact h z hz

theorem le_compactError {K : Set ℂ} (hK : IsCompact K) {f g : ℂ → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) {z : ℂ} (hz : z ∈ K) :
    |f z - g z| ≤ compactError K f g := by
  have hb : BddAbove ((fun z => |f z - g z|) '' K) :=
    (hK.image_of_continuousOn (hf.sub hg).abs).bddAbove
  exact le_csSup (hb.insert 0) (mem_insert_of_mem _ (mem_image_of_mem _ hz))

theorem compactError_inMeasure {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {K : Set ℂ} {F : ι → Ω → ℂ → ℝ} {G : Ω → ℂ → ℝ}
    (h : ∀ η > 0, Tendsto (fun i => P {ω | ∃ z ∈ K, η < |F i ω z - G ω z|})
      l (𝓝 0)) :
    TendstoInMeasure P (fun i ω => compactError K (F i ω) (G ω)) l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (by positivity))
    (fun _ => bot_le)
  intro i
  apply measure_mono
  intro ω hω
  by_contra hn
  change ¬∃ z ∈ K, ε / 2 < |F i ω z - G ω z| at hn
  push Not at hn
  have hb := compactError_le (by positivity : 0 ≤ ε / 2) hn
  simp only [mem_setOf_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (compactError_nonneg K (F i ω) (G ω))] at hω
  linarith

/-- Multiplying a locally uniform limit by a convergent scalar preserves it. -/
theorem uniform_scalar {ι : Type} {l : Filter ι} {a : ι → ℝ} {b : ℝ}
    {K : Set ℂ} (hK : IsCompact K) {F : ι → ℂ → ℝ} {G : ℂ → ℝ}
    (ha : Tendsto a l (𝓝 b)) (hG : ContinuousOn G K)
    (hF : ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ K, |F i z - G z| < ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ K, |a i * F i z - b * G z| < ε := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG
  intro ε hε
  let C := |b| + 1
  let D := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hbounded : ∀ᶠ i in l, |a i| < C :=
    ha.abs.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  have hdiff : ∀ᶠ i in l, |a i - b| < ε / (2 * D) := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 ha) _ (by positivity : 0 < ε / (2 * D))
  filter_upwards [hbounded, hdiff, hF (ε / (2 * C)) (by positivity)] with i hi hid hif
  intro z hz
  have hgz : |G z| < D := by
    have hh := hB z hz
    simp only [Real.norm_eq_abs] at hh
    dsimp [D]
    linarith [le_abs_self B]
  calc |a i * F i z - b * G z| = |a i * (F i z - G z) + (a i - b) * G z| := by congr 1; ring
    _ ≤ |a i| * |F i z - G z| + |a i - b| * |G z| := by
      simpa only [abs_mul] using abs_add_le (a i * (F i z - G z)) ((a i - b) * G z)
    _ < C * (ε / (2 * C)) + (ε / (2 * D)) * D :=
      add_lt_add
        ((mul_le_mul_of_nonneg_right hi.le (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left (hif z hz) hC))
        ((mul_le_mul_of_nonneg_right hid.le (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hgz (by positivity)))
    _ = ε := by field_simp; ring

end CriticalFK.P42
