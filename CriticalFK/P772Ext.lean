import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IsLUB

/-! P772: extremes of a continuous function over a small interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P772

/-! ## The extremes over a small interval -/

/-- Least or greatest value on `[T - c, T + c]`. -/
def ext (b : Bool) (f : ℝ → ℝ) (T c : ℝ) : ℝ :=
  if b then sSup (f '' Icc (T - c) (T + c)) else sInf (f '' Icc (T - c) (T + c))

theorem ext_nonneg (b : Bool) {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) (T c : ℝ) : 0 ≤ ext b f T c := by
  unfold ext
  split_ifs
  · exact Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact hf s)
  · exact Real.sInf_nonneg (by rintro _ ⟨s, _, rfl⟩; exact hf s)

theorem ext_mem (b : Bool) {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ext b f T c ∈ f '' Icc (T - c) (T + c) := by
  have hk : IsCompact (f '' Icc (T - c) (T + c)) := isCompact_Icc.image hf
  have hn : (f '' Icc (T - c) (T + c)).Nonempty := (nonempty_Icc.2 (by linarith)).image _
  unfold ext
  split_ifs
  · exact hk.sSup_mem hn
  · exact hk.sInf_mem hn

/-- Both extremes tend to the value at the centre. -/
theorem ext_tendsto (b : Bool) {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun p : ℝ => ext b f T (p ^ 2 * w)) (𝓝[>] 0) (𝓝 (f T)) := by
  choose s hs he using fun p : ℝ => ext_mem b hf T (mul_nonneg (sq_nonneg p) hw)
  have hc : Tendsto (fun p : ℝ => p ^ 2 * w) (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous fun p : ℝ => p ^ 2 * w by fun_prop).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hT : Tendsto s (𝓝[>] 0) (𝓝 T) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hc.const_sub T)
      (by simpa using hc.const_add T) (fun p => (hs p).1) (fun p => (hs p).2)
  exact ((hf.tendsto T).comp hT).congr he

/-- A fixed interval parametrizes all intervals around `T`. -/
theorem image_Icc_eq_range (f : ℝ → ℝ) (T : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    f '' Icc (T - c) (T + c) = range fun r : Icc (-1 : ℝ) 1 => f (T + r * c) := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hc.eq_or_lt with rfl | hc
    · refine ⟨⟨0, by norm_num, by norm_num⟩, ?_⟩
      have : s = T := le_antisymm (by simpa using hs.2) (by simpa using hs.1)
      simp [this]
    · refine ⟨⟨(s - T) / c, ?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hc]; linarith [hs.1]
      · rw [div_le_iff₀ hc]; linarith [hs.2]
      · simp [div_mul_cancel₀ _ hc.ne']
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    exact ⟨T + r * c, ⟨by nlinarith, by nlinarith⟩, rfl⟩

theorem ext_eq (b : Bool) {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {S : Set (Icc (-1 : ℝ) 1)} (hS : Dense S) :
    ext b f T c = if b then ⨆ r : S, f (T + (r : Icc (-1 : ℝ) 1) * c)
      else ⨅ r : S, f (T + (r : Icc (-1 : ℝ) 1) * c) := by
  have hg : Continuous fun r : Icc (-1 : ℝ) 1 => f (T + r * c) := by fun_prop
  unfold ext
  rw [image_Icc_eq_range f T hc, hS.ciSup' hg, hS.ciInf' hg]
  rfl

end CriticalFK.P772
