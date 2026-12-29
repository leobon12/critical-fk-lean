import CriticalFK.P2199Sample
import CriticalFK.P2025Defs

/-! P2199: `P2025.Covers` and `P2025.trace` of a list of slots numbered from 0, from the limit of its length and from the parts `P2178.Show` of it. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 P701 P2178

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {F : ℕ → List (ℕ × ℕ)}

/-- The positions which are taken are those below the length. -/
theorem covers_iff {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) (hF : ∀ j, ∃ l : List ℕ, F j = l.zipIdx) {Λ : ℝ} (hL : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 Λ)) {α β : ℝ} (h0 : 0 ≤ α) (h1 : α < β) :
    P2025.Covers P F α β ↔ β ≤ Λ := by
  constructor
  · intro h
    by_contra hn
    have hn := not_le.1 hn
    set m := max α Λ
    have hm : m < β := max_lt h1 hn
    have hm0 : 0 ≤ m := h0.trans (le_max_left _ _)
    obtain ⟨u, u1, u2⟩ := exists_between hm
    obtain ⟨w, w1, w2⟩ := exists_between u2
    have g : Tendsto (fun j => (⌊w * P j⌋₊ : ℝ) / P j) atTop (𝓝 w) := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ((hm0.trans u1.le).trans w1.le)).comp hP
    obtain ⟨j, k1, k2, k3, k4⟩ := ((h u w ((le_max_left _ _).trans_lt u1) w1.le w2).and ((hP.eventually_gt_atTop 0).and ((g.eventually_const_lt w1).and (hL.eventually_lt_const ((le_max_right α Λ).trans_lt u1))))).exists
    have k5 := ((lt_div_iff₀ k2).1 k3).le
    obtain ⟨a, a1, a2⟩ := k1 _ k5 (Nat.floor_le (mul_nonneg ((hm0.trans u1.le).trans w1.le) k2.le))
    obtain ⟨l, hl⟩ := hF j
    rw [hl] at a1 k4
    obtain ⟨-, a3, -⟩ := List.mem_zipIdx (x := a.1) (i := a.2) a1
    rw [List.length_zipIdx, div_lt_iff₀ k2] at k4
    have a3 : (a.2 : ℝ) < l.length := by exact_mod_cast (by omega : a.2 < l.length)
    rw [a2] at a3
    linarith
  · intro h u w h2 h3 h4
    filter_upwards [hL.eventually_const_lt (h4.trans_le h), hP.eventually_gt_atTop 0] with j k1 k2 n _ hn
    obtain ⟨l, hl⟩ := hF j
    rw [hl, List.length_zipIdx, lt_div_iff₀ k2] at k1
    have : n < l.length := by exact_mod_cast hn.trans_lt k1
    exact ⟨(l[n], n), by rw [hl]; exact mem_zip.2 (List.getElem?_eq_getElem this), rfl⟩

theorem trace_show (α β : ℝ) : P2025.trace x ω F α β = ⋂ n : ℕ, Show x ω F (α - 1 / (n + 1)) (β + 1 / (n + 1)) := by
  unfold P2025.trace Show P2178.trace P2025.edges
  simp only [image_iUnion]

theorem show_mono {φ φ' ψ ψ' : ℝ} (hs : ∀ᶠ j in atTop, 0 < x.primary.scale j) (h1 : φ' ≤ φ) (h2 : ψ ≤ ψ') : Show x ω F φ ψ ⊆ Show x ω F φ' ψ' := by
  refine P2078.upper_mono (hs.mono fun j hj => biUnion_subset_biUnion_left ?_)
  rintro a ⟨a1, a2, a3⟩
  exact ⟨a1, (mul_le_mul_of_nonneg_right h1 hj.le).trans a2, a3.trans (mul_le_mul_of_nonneg_right h2 hj.le)⟩

theorem trace_iff (hs : ∀ᶠ j in atTop, 0 < x.primary.scale j) {lo hi α β : ℝ} (h1 : lo < α) (h2 : β < hi) {w : ST1.Sphere} :
    w ∈ P2025.trace x ω F α β ↔ ∀ φ ψ, lo < φ → φ < α → β < ψ → ψ < hi → w ∈ Show x ω F φ ψ := by
  rw [trace_show, mem_iInter]
  constructor
  · intro h φ ψ _ k1 k2 _
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 k1) (sub_pos.2 k2))
    obtain ⟨n1, n2⟩ := lt_min_iff.1 hn
    exact show_mono hs (by linarith) (by linarith) (h n)
  · intro h n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨φ, f1, f2⟩ := exists_between (max_lt h1 (show α - 1 / ((n : ℝ) + 1) < α by linarith))
    obtain ⟨ψ, p1, p2⟩ := exists_between (lt_min h2 (show β < β + 1 / ((n : ℝ) + 1) by linarith))
    exact show_mono hs ((le_max_right _ _).trans f1.le) (p2.le.trans (min_le_right _ _)) (h φ ψ ((le_max_left _ _).trans_lt f1) f2 p1 (p2.trans_le (min_le_left _ _)))

/-- **Two families of slots with corresponding parts convert.** -/
theorem converts_of {Ω' : Type} [MeasurableSpace Ω'] {y : RawSurfaceData Ω'} {ω' : Ω'} {F' : ℕ → List (ℕ × ℕ)} {t : ℝ} {z a : ℂ} (ht : 0 < t) (hx : Tendsto x.primary.scale atTop atTop) (hy : Tendsto y.primary.scale atTop atTop)
    (hF : ∀ j, ∃ l : List ℕ, F j = l.zipIdx) (hF' : ∀ j, ∃ l : List ℕ, F' j = l.zipIdx) {Λ : ℝ} (hL : Tendsto (fun j => ((F j).length : ℝ) / x.primary.scale j) atTop (𝓝 Λ)) (hL' : Tendsto (fun j => ((F' j).length : ℝ) / y.primary.scale j) atTop (𝓝 (Λ / t)))
    (h : ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < Λ → Show y ω' F' (φ / t) (ψ / t) = affineSphere z a ⁻¹' Show x ω F φ ψ) : P2025.Converts x y t z a ω ω' F F' := by
  intro α β h0 h1
  have h1' : α / t < β / t := by gcongr
  refine ⟨by rw [covers_iff hx hF hL h0 h1, covers_iff hy hF' hL' (by positivity) h1', div_le_div_iff_of_pos_right ht], fun hc α' β' k1 k2 k3 => ?_⟩
  have hβ := (covers_iff hx hF hL h0 h1).1 hc
  have k1' : α / t < α' / t := by gcongr
  have k3' : β' / t < β / t := by gcongr
  ext w
  rw [mem_preimage, trace_iff (hy.eventually_gt_atTop 0) k1' k3', trace_iff (hx.eventually_gt_atTop 0) k1 k3]
  constructor
  · intro H φ ψ a1 a2 a3 a4
    have := H (φ / t) (ψ / t) (by gcongr) (by gcongr) (by gcongr) (by gcongr)
    rwa [h φ ψ (h0.trans a1.le) ((a2.trans_le k2).trans a3) (a4.trans_le hβ)] at this
  · intro H φ ψ a1 a2 a3 a4
    have b1 := (div_lt_iff₀ ht).1 a1
    have b2 := (lt_div_iff₀ ht).1 a2
    have b3 := (div_lt_iff₀ ht).1 a3
    have b4 := (lt_div_iff₀ ht).1 a4
    have := H (φ * t) (ψ * t) b1 b2 b3 b4
    have e := h (φ * t) (ψ * t) (h0.trans b1.le) ((b2.trans_le k2).trans b3) (b4.trans_le hβ)
    rw [mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ ht.ne'] at e
    rw [e]; exact this

end CriticalFK.P2199
