import CriticalFK.S45Statements
import CriticalFK.P302WeldPiece

/-!
# P302, welding without H1: the hypotheses

`Count` replaces `S45.H1on`: it is the conclusion of `S45.U1_count`, asked of the curve itself. For SLE_4 it follows from a
derivative moment of the inverse Loewner maps at ONE time (files `P302Var*`), not from an estimate for many crossings.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology CriticalFK.S45
open scoped ENNReal

namespace CriticalFK.P302

/-- Disjoint connected subsets of `c ∩ K` of diameter at least `D`: at most `C D^(-p)` with some `p < 2`. -/
def Count (Ω c : Set ℂ) : Prop := ∀ K ⊆ Ω, IsCompact K →
  ∃ p ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, ∃ D₀ > (0 : ℝ), ∀ D ∈ Ioo 0 D₀, ∀ 𝒜 : Finset (Set ℂ),
    (∀ a ∈ 𝒜, IsConnected a ∧ a ⊆ c ∩ K ∧ D ≤ diam a) → (𝒜 : Set (Set ℂ)).PairwiseDisjoint id →
      (𝒜.card : ℝ) ≤ C * D ^ (-p)

/-- The situation of the welding theorem, with `Count` for both curves. -/
structure Fit (Ω c : Set ℂ) (S : ℂ → ℂ) : Prop where
  isOpen : IsOpen Ω
  cont : ContinuousOn S Ω
  inj : InjOn S Ω
  hol : DifferentiableOn ℂ S (Ω \ c)
  arcs : Arcs Ω c
  area : volume (c ∩ Ω) = 0
  count : Count Ω c
  count' : Count (S '' Ω) (S '' (c ∩ Ω))

theorem tendsto_rpow_zero {s : ℝ} (hs : 0 < s) : Tendsto (fun ε : ℝ => ε ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
  rw [Real.zero_rpow hs.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **One family of disjoint pieces of size `ε`**: the sum of the diameters of the images. -/
theorem family_sum {Ω c : Set ℂ} {S : ℂ → ℂ} (h : Fit Ω c S) {K : Set ℂ} (hK : K ⊆ Ω) (hKc : IsCompact K) :
    ∃ p ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ 𝒜 : Finset (Set ℂ),
      (∀ a ∈ 𝒜, IsConnected a ∧ a ⊆ c ∩ K ∧ ε / 2 ≤ diam a ∧ ∃ x, a ⊆ ball x (5 * ε)) →
      (𝒜 : Set (Set ℂ)).PairwiseDisjoint id → ∑ a ∈ 𝒜, ediam (S '' a) ≤ ENNReal.ofReal (C * ε ^ (1 - p)) := by
  classical
  have hSc := h.cont.mono hK
  have hSK : IsCompact (S '' K) := hKc.image_of_continuousOn hSc
  obtain ⟨p₁, hp₁, C₁, D₁, hD₁, h1⟩ := h.count K hK hKc
  obtain ⟨p₂, hp₂, C₂, D₂, hD₂, h2⟩ := h.count' (S '' K) (image_mono hK) hSK
  set p := max p₁ p₂ with hp
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hSc) (D₂ / 2) (by positivity)
  set θ : ℝ := (1 - (2 : ℝ) ^ (1 - p₂))⁻¹ with hθ
  have hθ0 : 0 ≤ θ := inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hp₂.1])).le)
  refine ⟨p, ⟨lt_max_of_lt_left hp₁.1, max_lt hp₁.2 hp₂.2⟩, |C₁| * 2 ^ p₁ + 2 * |C₂| * θ, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min one_pos hD₁) (show 0 < δ / 10 by positivity))] with ε hε 𝒜 h𝒜 hdis
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεD : ε < D₁ := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : 10 * ε < δ := by linarith [hε.2.trans_le (min_le_right (min 1 D₁) (δ / 10))]
  have haK : ∀ a ∈ 𝒜, a ⊆ K := fun a ha => (h𝒜 a ha).2.1.trans inter_subset_right
  have hbd : ∀ a ∈ 𝒜, Bornology.IsBounded (S '' a) := fun a ha => hSK.isBounded.subset (image_mono (haK a ha))
  have hsmall : ∀ a ∈ 𝒜, diam (S '' a) < D₂ := by
    intro a ha
    obtain ⟨-, -, -, x, hx⟩ := h𝒜 a ha
    refine (diam_le_of_forall_dist_le (by positivity : 0 ≤ D₂ / 2) ?_).trans_lt (half_lt_self hD₂)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    refine (huc u (haK a ha hu) v (haK a ha hv) ?_).le
    linarith [dist_triangle_right u v x, mem_ball.1 (hx hu), mem_ball.1 (hx hv)]
  have hcard : (𝒜.card : ℝ) ≤ |C₁| * (ε / 2) ^ (-p₁) :=
    (h1 (ε / 2) ⟨by positivity, by linarith⟩ 𝒜 (fun a ha => ⟨(h𝒜 a ha).1, (h𝒜 a ha).2.1, (h𝒜 a ha).2.2.1⟩) hdis).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hdj : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → Disjoint (S '' a) (S '' b) := fun a ha b hb hab =>
    Set.disjoint_left.2 (by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain rfl := h.inj (hK (haK b hb hy)) (hK (haK a ha hx)) hxy
      exact Set.disjoint_left.1 (hdis ha hb hab) hx hy)
  have hsum := sum_le 𝒜 (fun a => diam (S '' a)) hε0 hp₂.1 (abs_nonneg C₂) (fun D hD => by
    set F := 𝒜.filter fun a => D ≤ diam (S '' a) with hF
    rcases F.eq_empty_or_nonempty with he | ⟨b, hb⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]
      have := hε0.trans_le hD
      positivity
    have hD0 : 0 < D := hε0.trans_le hD
    have hDD : D < D₂ := (Finset.mem_filter.1 hb).2.trans_lt (hsmall b (Finset.mem_filter.1 hb).1)
    have hinj : InjOn (fun a : Set ℂ => S '' a) (F : Set (Set ℂ)) := by
      intro a ha b hb hab
      by_contra hne
      obtain ⟨ha, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      obtain ⟨hb, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      obtain ⟨x, hx⟩ := (h𝒜 a ha).1.nonempty
      exact Set.disjoint_left.1 (hdj a ha b hb hne) (mem_image_of_mem S hx)
        ((show S '' a = S '' b from hab) ▸ mem_image_of_mem S hx)
    rw [← Finset.card_image_of_injOn hinj]
    refine (h2 D ⟨hD0, hDD⟩ _ ?_ ?_).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    · intro a' ha'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨ha, hDa⟩ := Finset.mem_filter.1 ha
      refine ⟨(h𝒜 a ha).1.image S (hSc.mono (haK a ha)), subset_inter ?_ (image_mono (haK a ha)), hDa⟩
      exact image_mono fun x hx => ⟨((h𝒜 a ha).2.1 hx).1, hK (haK a ha hx)⟩
    · intro a' ha' b' hb' hab
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
      exact hdj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 fun h => hab (by rw [h]))
  have hed : ∀ a ∈ 𝒜, ediam (S '' a) = ENNReal.ofReal (diam (S '' a)) := fun a ha =>
    (ENNReal.ofReal_toReal (hbd a ha).ediam_ne_top).symm
  rw [Finset.sum_congr rfl hed, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => diam_nonneg]
  refine ENNReal.ofReal_le_ofReal (hsum.trans ?_)
  have e1 : (ε / 2) ^ (-p₁) * ε = 2 ^ p₁ * ε ^ (1 - p₁) := by
    rw [Real.div_rpow hε0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
      show (1 : ℝ) - p₁ = -p₁ + 1 by ring, Real.rpow_add hε0, Real.rpow_one]
    ring
  have m1 : ε ^ (1 - p₁) ≤ ε ^ (1 - p) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith [le_max_left p₁ p₂])
  have m2 : ε ^ (1 - p₂) ≤ ε ^ (1 - p) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le (by linarith [le_max_right p₁ p₂])
  calc (𝒜.card : ℝ) * ε + 2 * |C₂| * θ * ε ^ (1 - p₂)
      ≤ |C₁| * (ε / 2) ^ (-p₁) * ε + 2 * |C₂| * θ * ε ^ (1 - p₂) := by gcongr
    _ = |C₁| * 2 ^ p₁ * ε ^ (1 - p₁) + 2 * |C₂| * θ * ε ^ (1 - p₂) := by rw [mul_assoc, e1]; ring
    _ ≤ |C₁| * 2 ^ p₁ * ε ^ (1 - p) + 2 * |C₂| * θ * ε ^ (1 - p) := by gcongr
    _ = _ := by ring

end CriticalFK.P302
