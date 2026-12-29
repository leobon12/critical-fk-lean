import CriticalFK.P213Osc
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! P213: separated nets of the circle at all scales, bounded overlap of the boxes, and the sum of
the areas of their images; the chain between two points of a cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P213
open IGBlueprint

theorem exists_net {t : ℝ} (ht : 0 < t) : ∃ Z : Set ℂ, Z.Finite ∧ (∀ ζ ∈ Z, ‖ζ‖ = 1) ∧
    (∀ p : ℂ, ‖p‖ = 1 → ∃ ζ ∈ Z, dist p ζ ≤ t) ∧ ∀ ζ ∈ Z, ∀ ζ' ∈ Z, ζ ≠ ζ' → t < dist ζ ζ' := by
  set ε : ℝ≥0 := ⟨t, ht.le⟩ with hε
  have hpack : packingNumber ε (sphere (0 : ℂ) 1) ≠ ⊤ := by
    have h2 : (2 : ℝ≥0) * (ε / 2) = ε := by field_simp
    obtain ⟨N, -, hN, hc⟩ := exists_finite_isCover_of_isCompact (ε := ε / 2) (by
      have : 0 < ε := ht
      positivity) (isCompact_sphere (0 : ℂ) 1)
    have h3 := packingNumber_two_mul_le_externalCoveringNumber (ε / 2) (sphere (0 : ℂ) 1)
    rw [h2] at h3
    refine ne_top_of_le_ne_top (Set.encard_ne_top_iff.2 hN) (h3.trans ?_)
    exact iInf₂_le N hc
  refine ⟨maximalSeparatedSet ε (sphere (0 : ℂ) 1), ?_, fun ζ hζ => by simpa using maximalSeparatedSet_subset hζ,
    fun p hp => ?_, fun ζ hζ ζ' hζ' hne => ?_⟩
  · refine Set.encard_ne_top_iff.1 ?_
    rwa [encard_maximalSeparatedSet hpack]
  · obtain ⟨ζ, hζ, hd⟩ := isCover_maximalSeparatedSet hpack (show p ∈ sphere (0 : ℂ) 1 by simpa using hp)
    refine ⟨ζ, hζ, ?_⟩
    have hd' : edist p ζ ≤ ε := hd
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hd'
    exact (ENNReal.ofReal_le_ofReal_iff ht.le).1 hd'
  · have h := isSeparated_maximalSeparatedSet hζ hζ' hne
    have h' : (ε : ℝ≥0∞) < edist ζ ζ' := h
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h'
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 h'

/-- A system of nets at the scales `sc τ k`. -/
structure Nets (τ : ℝ) where
  Z : ℕ → Set ℂ
  fin : ∀ k, (Z k).Finite
  one : ∀ k, ∀ ζ ∈ Z k, ‖ζ‖ = 1
  near : ∀ k, ∀ p : ℂ, ‖p‖ = 1 → ∃ ζ ∈ Z k, dist p ζ ≤ sc τ k
  sep : ∀ k, ∀ ζ ∈ Z k, ∀ ζ' ∈ Z k, ζ ≠ ζ' → sc τ k < dist ζ ζ'

theorem exists_nets {τ : ℝ} (hτ : 0 < τ) : Nonempty (Nets τ) := by
  choose Z h1 h2 h3 h4 using fun k => exists_net (sc_pos hτ k)
  exact ⟨⟨Z, h1, h2, h3, h4⟩⟩

/-- **Bounded overlap.** -/
theorem overlap : ∃ M : ℕ, ∀ {τ : ℝ}, 0 < τ → ∀ (Y : Nets τ) (x : ℂ) (s : Finset (ℕ × ℂ)),
    (∀ p ∈ s, p.2 ∈ Y.Z p.1 ∧ x ∈ box p.2 (sc τ p.1)) → s.card ≤ M := by
  obtain ⟨F, -, hF, hc⟩ := exists_finite_isCover_of_isCompact (ε := (1 / 4 : ℝ≥0)) (by norm_num)
    (isCompact_closedBall (0 : ℂ) 8)
  refine ⟨5 * hF.toFinset.card, fun {τ} hτ Y x s hs => ?_⟩
  have hp : ∀ p ∈ s, ∃ q ∈ F, dist ((p.2 - x) / (sc τ p.1 : ℝ)) q ≤ 1 / 4 := by
    intro p hp
    have ht := sc_pos hτ p.1
    have h1 : (p.2 - x) / (sc τ p.1 : ℝ) ∈ closedBall (0 : ℂ) 8 := by
      have := (hs p hp).2.1
      rw [mem_ball, dist_comm, dist_eq_norm] at this
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
      exact this.le
    obtain ⟨q, hq, hd⟩ := hc h1
    refine ⟨q, hq, ?_⟩
    have hd' : edist ((p.2 - x) / (sc τ p.1 : ℝ)) q ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := hd
    rw [edist_nndist, ENNReal.coe_le_coe] at hd'
    exact_mod_cast hd'
  choose! g hg hgd using hp
  have hcard : s.card ≤ (Finset.range 5 ×ˢ hF.toFinset).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 % 5, g p)) (fun p hp => ?_) (fun p hp p' hp' he => ?_)
    · have := hg p hp
      simp only [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_range, Finite.mem_toFinset]
      exact ⟨Nat.mod_lt _ (by norm_num), this⟩
    · have hp := Finset.mem_coe.1 hp
      have hp' := Finset.mem_coe.1 hp'
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      -- the depth of `x` is comparable to both scales
      have depth : ∀ p ∈ s, sc τ p.1 / 4 < 1 - ‖x‖ ∧ 1 - ‖x‖ < 8 * sc τ p.1 := by
        intro p hp
        obtain ⟨h1, h2, h3⟩ := hs p hp
        have h4 := Y.one _ _ h1
        rw [mem_ball_zero_iff] at h3
        rw [mem_ball, dist_comm, dist_eq_norm] at h2
        have h5 := norm_sub_norm_le p.2 x
        rw [h4] at h5
        exact ⟨by linarith, by linarith⟩
      have main : ∀ p ∈ s, ∀ p' ∈ s, p.1 < p'.1 + 5 := by
        intro p hp p' hp'
        by_contra hge
        push Not at hge
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hge
        have h1 := (depth p hp).2
        have h2 := (depth p' hp').1
        have h3 := sc_add τ p'.1 (5 + n)
        rw [show p'.1 + (5 + n) = p.1 by omega, pow_add] at h3
        have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
        have h5 := sc_pos hτ p.1
        have h6 := mul_le_mul_of_nonneg_right h4 h5.le
        norm_num at h3
        linarith
      have hk : p.1 = p'.1 := by
        have h1 := main p hp p' hp'
        have h2 := main p' hp' p hp
        have h3 : p.1 % 5 = p'.1 % 5 := e1
        omega
      refine Prod.ext hk ?_
      by_contra hne
      have ht := sc_pos hτ p.1
      have h1 := Y.sep p.1 _ (hs p hp).1 _ (by rw [hk]; exact (hs p' hp').1) hne
      have h2 := hgd p hp
      have h3 := hgd p' hp'
      rw [← hk, ← show g p = g p' from e2] at h3
      have h4 := (dist_triangle_right _ _ (g p)).trans (add_le_add h2 h3)
      rw [dist_eq_norm, ← sub_div, show p.2 - x - (p'.2 - x) = p.2 - p'.2 by ring, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ht.le, div_le_iff₀ ht, ← dist_eq_norm] at h4
      linarith
  rwa [Finset.card_product, Finset.card_range] at hcard

/-- The index set of the boxes. -/
abbrev Nets.Idx {τ : ℝ} (Y : Nets τ) : Type := {p : ℕ × ℂ // p.2 ∈ Y.Z p.1}

instance {τ : ℝ} (Y : Nets τ) : Countable Y.Idx := by
  have : ({p : ℕ × ℂ | p.2 ∈ Y.Z p.1}).Countable := by
    have e : {p : ℕ × ℂ | p.2 ∈ Y.Z p.1} = ⋃ k : ℕ, (fun z => (k, z)) '' Y.Z k := by
      ext ⟨k, z⟩; simp
    rw [e]
    exact countable_iUnion fun k => (Y.fin k).countable.image _
  exact this.to_subtype

/-- The box of an index. -/
def Nets.bx {τ : ℝ} (Y : Nets τ) (p : Y.Idx) : Set ℂ := box p.1.2 (sc τ p.1.1)

/-- **The areas of the images of all boxes add up to a multiple of the whole area.** -/
theorem area_sum {M : ℕ} (hM : ∀ {τ : ℝ}, 0 < τ → ∀ (Y : Nets τ) (x : ℂ) (s : Finset (ℕ × ℂ)),
      (∀ p ∈ s, p.2 ∈ Y.Z p.1 ∧ x ∈ box p.2 (sc τ p.1)) → s.card ≤ M)
    {τ : ℝ} (hτ : 0 < τ) (Y : Nets τ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) :
    ∑' p : Y.Idx, volume (f '' Y.bx p) ≤ M * volume (f '' D) := by
  have hbD : ∀ p : Y.Idx, Y.bx p ⊆ D := fun p => box_subset (sc_pos hτ _)
  have hbo : ∀ p : Y.Idx, IsOpen (Y.bx p) := fun p => isOpen_box _ _
  have hDo : IsOpen D := isOpen_ball
  have hmd : Measurable fun z => ‖deriv f z‖ₑ ^ 2 := (measurable_deriv f).enorm.pow_const 2
  have e : ∀ p : Y.Idx, volume (f '' Y.bx p) = ∫⁻ z in D, (Y.bx p).indicator (fun z => ‖deriv f z‖ₑ ^ 2) z := by
    intro p
    rw [QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv (hbo p) (hf.mono (hbD p)) (hi.mono (hbD p)),
      lintegral_indicator (hbo p).measurableSet, Measure.restrict_restrict (hbo p).measurableSet,
      inter_eq_self_of_subset_left (hbD p)]
  simp_rw [e]
  rw [← lintegral_tsum fun p => (hmd.indicator (hbo p).measurableSet).aemeasurable,
    QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv hDo hf hi, ← lintegral_const_mul _ hmd]
  refine lintegral_mono fun z => ?_
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h1 : ∑ p ∈ s, (Y.bx p).indicator (fun z => ‖deriv f z‖ₑ ^ 2) z =
      ((s.filter fun p => z ∈ Y.bx p).card : ℝ≥0∞) * ‖deriv f z‖ₑ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by simp only [indicator_apply]
  rw [h1]
  refine mul_le_mul_left ?_ _
  have h2 := hM hτ Y z ((s.filter fun p => z ∈ Y.bx p).map (Function.Embedding.subtype _)) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨q.2, (Finset.mem_filter.1 hq).2⟩)
  rw [Finset.card_map] at h2
  exact_mod_cast h2

/-- **The chain between two points of a cell.** -/
theorem cell_chain {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hi : InjOn f D) {τ M N : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (Y : Nets τ) {S : Set ℂ} (hSD : S ⊆ D) {q : ℂ} (hq : q ∈ closure S) (hq1 : ‖q‖ = 1)
    (hbox : ∀ p : Y.Idx, ∀ j, Touch S p.1.2 (sc τ p.1.1) j →
      volume (f '' Y.bx p) ≤ ENNReal.ofReal ((M * wt j) ^ 2))
    (htot : volume (f '' D) ≤ ENNReal.ofReal (N ^ 2)) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    dist (f a) (f b) ≤ 24 * M + 24 * N / τ := by
  have hNt : 0 ≤ 8 * N / τ := by positivity
  have hNt' : 24 * N / τ = 3 * (8 * N / τ) := by ring
  rcases eq_or_ne a b with rfl | hab
  · rw [dist_self]; linarith
  have hbd : Bornology.IsBounded (closure S) := (isBounded_ball.subset hSD).closure
  have hn : ∀ x ∈ S, ‖x‖ < 1 := fun x hx => by simpa [D] using hSD hx
  have hdep : ∀ x ∈ S, 1 - ‖x‖ ≤ diam (closure S) := fun x hx => by
    have h1 := dist_le_diam_of_mem hbd hq (subset_closure hx)
    have h2 := norm_sub_norm_le q x
    rw [dist_eq_norm] at h1; rw [hq1] at h2; linarith
  have hab' : dist a b ≤ diam (closure S) := dist_le_diam_of_mem hbd (subset_closure ha) (subset_closure hb)
  have hd : 0 < diam (closure S) := (dist_pos.2 hab).trans_le hab'
  have hex : ∃ k, sc τ k ≤ diam (closure S) := ((sc_lim τ).eventually (ge_mem_nhds hd)).exists
  classical
  set k := Nat.find hex with hkdef
  have hk : sc τ k ≤ diam (closure S) := Nat.find_spec hex
  have hk' : k = 0 ∨ diam (closure S) < 2 * sc τ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inl h
    · right
      have h1 := not_le.1 (Nat.find_min hex (show k - 1 < k by omega))
      have h2 : sc τ k = sc τ (k - 1) / 2 := by rw [← sc_succ]; congr 1; omega
      linarith
  have hbox' : ∀ k, ∀ ζ ∈ Y.Z k, ∀ j, Touch S ζ (sc τ k) j →
      volume (f '' box ζ (sc τ k)) ≤ ENNReal.ofReal ((M * wt j) ^ 2) := fun k ζ hζ j ht => hbox ⟨(k, ζ), hζ⟩ j ht
  have ca := half_chain hf hi hτ hτ4 hM hN Y.near hbox' htot hk hk' ha (hn a ha) (hdep a ha)
  have cb := half_chain hf hi hτ hτ4 hM hN Y.near hbox' htot hk hk' hb (hn b hb) (hdep b hb)
  set t := sc τ k with ht
  have ht0 : 0 < t := sc_pos hτ _
  have ht4 : t ≤ 1 / 4 := (sc_le hτ k).trans hτ4
  have mid : dist (f (push a t)) (f (push b t)) ≤ 8 * M + 8 * N / τ := by
    have na := norm_push (hn a ha) (by linarith : t ≤ 1)
    have nb := norm_push (hn b hb) (by linarith : t ≤ 1)
    rcases hk' with h | h
    · have htτ : t = τ := by rw [ht, h]; simp [sc]
      have := total_osc hf hi hτ hN (z := push a t) (w := push b t) (by linarith) (by linarith) htot
      linarith
    · have hda := hdep a ha
      obtain ⟨ζ, hζ, hdz⟩ := exists_near (Y.near k) (a := a) (by linarith) (hn a ha)
      have d1 : dist (push a t) a ≤ t := by
        have := dist_push (hn a ha) t 0; rwa [push_zero, sub_zero, abs_of_pos ht0] at this
      have d2 : dist (push a t) (push b t) ≤ dist a b := by
        rw [dist_eq_norm, push, push, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h1 := dist_triangle (push a t) a ζ
      have h2 := dist_triangle_left (push b t) ζ (push a t)
      have hto : Touch S ζ (sc τ k) 0 :=
        ⟨⟨a, subset_closure ha, (hn a ha).le, by rw [← ht]; linarith, by rw [← ht]; linarith⟩, by simpa using hk⟩
      have h3 := box_osc hf hi (ζ := ζ) (M := M * wt 0) ht0 (mul_nonneg hM (wt_pos 0).le) (z := push a t) (w := push b t)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (hbox' k ζ hζ 0 hto)
      have h4 : wt 0 = 1 / 2 := by norm_num [wt]
      rw [h4] at h3
      linarith
  have h1 := dist_triangle4 (f a) (f (push a t)) (f (push b t)) (f b)
  rw [dist_comm] at ca
  linarith

end CriticalFK.P213
