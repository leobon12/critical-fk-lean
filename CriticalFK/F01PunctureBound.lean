import IGBlueprint.Lib.N79_1RingUnique
import MoT.Anc12Def
import Mathlib.Analysis.Complex.RemovableSingularity

/-! An injective holomorphic punctured-disk map omits a fixed target ball near the puncture. -/

noncomputable section
open Set Metric Complex Filter Topology

namespace CriticalFK.F01

theorem univalent_puncture_omits_ball {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 r \ {0})) (hi : InjOn f (ball 0 r \ {0})) :
    ∃ (a : ℂ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ δ ≤ r ∧
      ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → ε ≤ ‖f z - a‖ := by
  let U : Set ℂ := ball 0 r \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let q : ℂ := (r / 2 : ℝ)
  have hnq : ‖q‖ = r / 2 := by
    change ‖((r / 2 : ℝ) : ℂ)‖ = r / 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
  have hqne : q ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hnq]
    positivity
  have hqU : q ∈ U := ⟨by rw [mem_ball_zero_iff, hnq]; linarith, hqne⟩
  let δ : ℝ := ‖q‖ / 2
  have hδ : 0 < δ := by dsimp [δ]; exact div_pos (norm_pos_iff.mpr hqne) (by norm_num)
  have hδr : δ ≤ r := by dsimp [δ]; rw [hnq]; linarith
  let V : Set ℂ := U \ closedBall 0 δ
  have hV : IsOpen V := hU.sdiff isClosed_closedBall
  have hqV : q ∈ V := by
    refine ⟨hqU, ?_⟩
    rw [mem_closedBall_zero_iff]
    dsimp [δ]
    linarith [norm_pos_iff.mpr hqne]
  have hImage : IsOpen (f '' V) :=
    IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn hU hd hi hV sdiff_subset
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hImage (f q) ⟨q, hqV, rfl⟩
  refine ⟨f q, ε, δ, hε, hδ, hδr, ?_⟩
  intro z hz hzne
  by_contra hn
  obtain ⟨w, hw, hfw⟩ := hb (mem_ball_iff_norm.mpr (not_le.mp hn))
  have hzU : z ∈ U := ⟨ball_subset_ball hδr hz, hzne⟩
  have hwz : w = z := hi hw.1 hzU hfw
  exact hw.2 (hwz.symm ▸ ball_subset_closedBall hz)

/-- A reciprocal target coordinate extends injectively and holomorphically
over the puncture. No boundedness assumption on the original map is required. -/
theorem univalent_puncture_reciprocal_extension {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 r \ {0})) (hi : InjOn f (ball 0 r \ {0})) :
    ∃ (a : ℂ) (δ : ℝ) (H : ℂ → ℂ), 0 < δ ∧ δ ≤ r ∧
      DifferentiableOn ℂ H (ball 0 δ) ∧ InjOn H (ball 0 δ) ∧
      ∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → f z ≠ a ∧ H z = (f z - a)⁻¹ := by
  classical
  obtain ⟨a, ε, δ, hε, hδ, hδr, hbound⟩ := univalent_puncture_omits_ball hr hd hi
  let G : ℂ → ℂ := fun z => (f z - a)⁻¹
  have hsub : ball (0 : ℂ) δ \ {0} ⊆ ball 0 r \ {0} :=
    fun z hz => ⟨ball_subset_ball hδr hz.1, hz.2⟩
  have hGd : DifferentiableOn ℂ G (ball 0 δ \ {0}) := by
    intro z hz
    apply (((hd.mono hsub) z hz).sub_const a).inv
    apply norm_ne_zero_iff.mp
    exact (lt_of_lt_of_le hε (hbound z hz.1 hz.2)).ne'
  have hGb : BddAbove ((norm ∘ G) '' (ball 0 δ \ {0})) := by
    refine ⟨ε⁻¹, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    change ‖(f z - a)⁻¹‖ ≤ ε⁻¹
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hε (hbound z hz.1 hz.2)
  let H : ℂ → ℂ := Function.update G 0 (limUnder (𝓝[≠] (0 : ℂ)) G)
  have hHd : DifferentiableOn ℂ H (ball 0 δ) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hδ) hGd hGb
  have hH : ∀ z : ℂ, z ≠ 0 → H z = G z := fun z hz => Function.update_of_ne hz _ _
  have hHi : InjOn H (ball 0 δ) := by
    apply MoT.Anc.injOn_of_dense isOpen_ball isClosed_singleton (interior_singleton (0 : ℂ)) hHd
    intro z hz w hw he
    rw [hH z hz.2, hH w hw.2] at he
    apply hi (hsub hz) (hsub hw)
    simpa only [G, inv_inj, sub_left_inj] using he
  refine ⟨a, δ, H, hδ, hδr, hHd, hHi, ?_⟩
  intro z hz hzne
  refine ⟨?_, hH z hzne⟩
  intro heq
  have h := hbound z hz hzne
  rw [heq, sub_self, norm_zero] at h
  linarith

end CriticalFK.F01
