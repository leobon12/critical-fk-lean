import CriticalFK.P162Adapters
import GMCTilings.Skorokhod.Topology

/-! Sampling a cadlag path at arbitrary vanishing positive meshes.
The partition/time-change argument is adapted from
`GMCTilings.CadlagPath.tendsto_disc`, whose mesh is fixed to `1/(m+1)`.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08 GMCTilings GMCTilings.CadlagPath

/-- Left grid sampling, with the library's total zero-mesh convention. -/
def gridSample (h : ℝ≥0) (x : VectorPath) : VectorPath :=
  GMCTilings.stepPath h (fun j => x ((j : ℝ≥0) * h))

lemma gridSample_apply {h : ℝ≥0} (hh : 0 < h) (x : VectorPath) (t : ℝ≥0) :
    gridSample h x t = x ((⌊t / h⌋₊ : ℝ≥0) * h) := by
  simp [gridSample, GMCTilings.stepPath, hh, GMCTilings.stepFun]

lemma measurable_gridSample (h : ℝ≥0) : Measurable (gridSample h) := by
  apply (GMCTilings.CadlagPath.measurable_stepPath h).comp
  exact measurable_pi_iff.mpr fun j => GMCTilings.CadlagPath.measurable_eval _

/-- Arbitrary positive meshes tending to zero give convergence in vector J1. -/
theorem tendsto_gridSample {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (hh : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0)) (x : VectorPath) :
    Tendsto (fun n => gridSample (h n) x) atTop (𝓝 x) := by
  rw [tendsto_iff_levelDist]
  intro k
  rw [ENNReal.tendsto_nhds_zero]
  intro ξ₀ hξ₀
  -- reduce to a real target
  obtain ⟨ξ, hξ, hξξ₀⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ENNReal.ofReal (ξ + ξ) ≤ ξ₀ := by
    rcases eq_or_ne ξ₀ ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ξ₀.toReal / 2, half_pos (ENNReal.toReal_pos hξ₀.ne' htop), ?_⟩
      rw [add_halves, ENNReal.ofReal_toReal htop]
  obtain ⟨B, hB0, hB⟩ := exists_bound x ((k : ℝ≥0) + 3)
  -- the parameters
  set ε := min (ξ / 4) 1 with hεdef
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ ξ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 := min_le_right _ _
  obtain ⟨η, hη, hηξ, hη1, hη2, hη3⟩ := exists_eta k (B + 1) ξ hξ
  obtain ⟨F, hF⟩ := exists_partition x ((k : ℝ≥0) + 3) hε
  classical
  obtain ⟨δ, hδ, hmove⟩ := exists_timeChange (F.filter (0 < ·)) (fun f hf => (Finset.mem_filter.1 hf).2) hη
  filter_upwards [hh.eventually (gt_mem_nhds hδ)] with m hm
  have ht₀ := hp m
  set t₀ := h m with ht₀def
  obtain ⟨l, hl, hlF⟩ := hmove (fun f => (⌈f / t₀⌉₊ : ℝ≥0) * t₀) (by
    intro f _
    have h1 : f / t₀ * t₀ = f := div_mul_cancel₀ _ ht₀.ne'
    have h2 : f / t₀ ≤ (⌈f / t₀⌉₊ : ℝ≥0) := Nat.le_ceil _
    have h3 : ((⌈f / t₀⌉₊ : ℝ≥0) : ℝ) < ((f / t₀ : ℝ≥0) : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (zero_le : (0 : ℝ≥0) ≤ f / t₀)
      exact_mod_cast this
    have h1' : ((f / t₀ : ℝ≥0) : ℝ) * t₀ = f := by exact_mod_cast h1
    have h2' : ((f / t₀ : ℝ≥0) : ℝ) ≤ ((⌈f / t₀⌉₊ : ℝ≥0) : ℝ) := by exact_mod_cast h2
    have ht₀' : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
    have h4 : (((⌈f / t₀⌉₊ : ℝ≥0) * t₀ : ℝ≥0) : ℝ) = ((⌈f / t₀⌉₊ : ℝ≥0) : ℝ) * t₀ := by push_cast; ring
    rw [h4, abs_lt]
    constructor <;> nlinarith)
  have hclose : ∀ t : ℝ≥0, (t : ℝ) ≤ (k : ℝ) + 2 → ∃ u : ℝ≥0, ‖x u‖ ≤ B ∧ dist (x t) (x u) ≤ ε ∧
      dist (x u) (gridSample (h m) x (l t)) ≤ ε := by
    intro t ht
    set w : ℝ≥0 := (⌊l t / t₀⌋₊ : ℝ≥0) * t₀ with hw
    have hwl : w ≤ l t := by
      rw [hw, ← le_div_iff₀ ht₀]
      exact Nat.floor_le zero_le
    have hltK : (l t : ℝ) ≤ (k : ℝ) + 3 := by
      have h1 := (apply_bounds hl hη.le t).2
      have h2 : Real.exp η * (t : ℝ) ≤ Real.exp η * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      linarith
    have hwK : w ≤ (k : ℝ≥0) + 3 := by
      have : (w : ℝ) ≤ (k : ℝ) + 3 := le_trans (by exact_mod_cast hwl) hltK
      exact_mod_cast this
    have htK : t ≤ (k : ℝ≥0) + 3 := by
      have : (t : ℝ) ≤ (k : ℝ) + 3 := by linarith
      exact_mod_cast this
    refine ⟨w, hB w hwK, (hF t w htK hwK ?_).le, ?_⟩
    · intro f hf
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · have hfpos : 0 < f := pos_iff_ne_zero.2 hf0
        rw [hw, ← ceil_mul_le_iff ht₀, ← hlF f (Finset.mem_filter.2 ⟨hf, hfpos⟩)]
        exact l.le_iff_le.symm
    · rw [gridSample_apply ht₀, dist_self]
      exact hε.le
  rw [levelDist_comm]
  refine (levelDist_le_of_close hη.le hε.le hl hη1 hclose).trans (le_trans ?_ hξξ₀)
  refine max_le (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ (Real.exp η - 1) * ((k : ℝ) + 2) :=
    mul_nonneg (by linarith [Real.one_le_exp hη.le]) (by positivity)
  have h2 : (Real.exp η - 1) * ((k : ℝ) + 2) * (B + ε) ≤ (Real.exp η - 1) * ((k : ℝ) + 2) * (B + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  linarith


end CriticalFK.P162
