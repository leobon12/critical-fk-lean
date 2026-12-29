import CriticalFK.P2199Names
import CriticalFK.P2199Face

/-! P2200: tools for `P2025.Gap2`. `converts_from`: `P2025.Converts` for interfaces whose taken positions are those below a length (`covers_of`; the position 0 may be missing). `rises_seen`, `fresh_seen`, `spent_seen`: the names of created slots and the lengths of
a passage under a similarity and a change of the unit (`P2199Names` has those of consumed slots). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2200
open I01 P701 P2178 P2199
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt)
open P1996 (seenBy side_unit perim_unit life_unit born_seen core_seen time_back)

/-- All positions below the length L are taken from some size on, and no position is taken twice. -/
def Taken (P : ℕ → ℝ) (F : ℕ → List (ℕ × ℕ)) (L : ℝ) : Prop :=
  (∀ ψ < L, ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ ψ * P j → ∃ a ∈ F j, a.2 = n) ∧ ∀ᶠ j in atTop, ((F j).map Prod.snd).Nodup

theorem covers_of {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {F : ℕ → List (ℕ × ℕ)} {L : ℝ} (hL : Tendsto (fun j => ((F j).length : ℝ) / P j) atTop (𝓝 L)) (h : Taken P F L) {α β : ℝ} (h0 : 0 ≤ α) (h1 : α < β) :
    P2025.Covers P F α β ↔ β ≤ L := by
  constructor
  · intro hc
    by_contra hn
    have hn := not_le.1 hn
    obtain ⟨u, u1, u2⟩ := exists_between (max_lt h1 hn)
    obtain ⟨w, w1, w2⟩ := exists_between u2
    obtain ⟨a1, a2⟩ := max_lt_iff.1 u1
    have u0 : 0 < u := h0.trans_lt a1
    set d := (w - u) / 2 with hd
    have d0 : 0 < d := by rw [hd]; linarith
    have big : Tendsto (fun j => d * P j) atTop atTop := hP.const_mul_atTop d0
    obtain ⟨j, k1, k2, k3, k4, k5, k6⟩ := ((h.1 (L - d) (by linarith)).and (h.2.and ((hc u w a1 w1.le w2).and ((hP.eventually_gt_atTop 0).and ((big.eventually_gt_atTop 8).and
      (hL.eventually_lt_const (show L < L + d / 2 by linarith))))))).exists
    rw [div_lt_iff₀ k4] at k6
    -- positions which are taken for sure
    set A := Finset.Icc 1 ⌊(L - d) * P j⌋₊
    set B := Finset.Icc ⌈u * P j⌉₊ ⌊w * P j⌋₊
    have sub : A ∪ B ⊆ ((F j).map Prod.snd).toFinset := by
      intro n hn
      rw [List.mem_toFinset, List.mem_map]
      rcases Finset.mem_union.1 hn with hn | hn
      · obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hn
        exact k1 n m1 ((Nat.le_floor_iff' (by omega)).1 m2)
      · obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 hn
        have hup : 0 < u * P j := mul_pos u0 k4
        have hn0 : n ≠ 0 := by
          rintro rfl
          have := Nat.ceil_le.1 m1
          simp only [Nat.cast_zero] at this
          linarith
        exact k3 n (Nat.ceil_le.1 m1) ((Nat.le_floor_iff' hn0).1 m2)
    have dis : Disjoint A B := by
      refine Finset.disjoint_left.2 fun n h1 h2 => ?_
      obtain ⟨m1, m2⟩ := Finset.mem_Icc.1 h1
      obtain ⟨m3, -⟩ := Finset.mem_Icc.1 h2
      have e1 := (Nat.le_floor_iff' (by omega : n ≠ 0)).1 m2
      have e2 := Nat.ceil_le.1 m3
      have : (L - d) * P j < u * P j := mul_lt_mul_of_pos_right (by linarith) k4
      linarith
    have card := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis, List.toFinset_card_of_nodup k2, List.length_map, Nat.card_Icc, Nat.card_Icc] at card
    have card' : (⌊(L - d) * P j⌋₊ : ℝ) + ⌊w * P j⌋₊ + 1 ≤ (F j).length + ⌈u * P j⌉₊ := by exact_mod_cast (by omega : ⌊(L - d) * P j⌋₊ + ⌊w * P j⌋₊ + 1 ≤ (F j).length + ⌈u * P j⌉₊)
    have f1 := Nat.lt_floor_add_one ((L - d) * P j)
    have f2 := Nat.lt_floor_add_one (w * P j)
    have f3 := Nat.ceil_lt_add_one (mul_nonneg u0.le k4.le)
    have e : (w - u) * P j = 2 * (d * P j) := by rw [hd]; ring
    nlinarith
  · intro hb u w h2 h3 h4
    filter_upwards [h.1 w (h4.trans_le hb), hP.eventually_gt_atTop 0] with j k1 k2 n hn hn'
    refine k1 n ?_ hn'
    have : 0 < u * P j := mul_pos (h0.trans_lt h2) k2
    exact_mod_cast this.trans_le hn

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **Two interfaces with corresponding parts convert.** -/
theorem converts_from {x : RawSurfaceData Ω} {ω : Ω} {F : ℕ → List (ℕ × ℕ)} {y : RawSurfaceData Ω'} {ω' : Ω'} {F' : ℕ → List (ℕ × ℕ)} {t : ℝ} {z a : ℂ} (ht : 0 < t) (hx : Tendsto x.primary.scale atTop atTop) (hy : Tendsto y.primary.scale atTop atTop)
    {Λ : ℝ} (hc : ∀ α β, 0 ≤ α → α < β → (P2025.Covers x.primary.scale F α β ↔ β ≤ Λ)) (hc' : ∀ α β, 0 ≤ α → α < β → (P2025.Covers y.primary.scale F' α β ↔ β ≤ Λ / t))
    (h : ∀ φ ψ, 0 ≤ φ → φ < ψ → ψ < Λ → Show y ω' F' (φ / t) (ψ / t) = affineSphere z a ⁻¹' Show x ω F φ ψ) : P2025.Converts x y t z a ω ω' F F' := by
  intro α β h0 h1
  have h1' : α / t < β / t := by gcongr
  refine ⟨by rw [hc α β h0 h1, hc' _ _ (by positivity) h1', div_le_div_iff_of_pos_right ht], fun c α' β' k1 k2 k3 => ?_⟩
  have hβ := (hc α β h0 h1).1 c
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

/-- Closures of named places under the similarity. -/
theorem closure_back {t : ℝ} {z a₀ : ℂ} (ht : 0 < t) (ha : a₀ ≠ 0) {φ ψ : ℝ} {A A' : ℝ → ST1.Sphere → Prop} (h : ∀ c u, φ < c → c < ψ → (A' (c / t) u ↔ A c (affineSphere z a₀ u))) :
    closure {u | ∃ c, φ / t < c ∧ c < ψ / t ∧ A' c u} = affineSphere z a₀ ⁻¹' closure {u | ∃ c, φ < c ∧ c < ψ ∧ A c u} := by
  rw [← P1991.move_coe ha, Homeomorph.preimage_closure]
  congr 1; ext u
  rw [P1991.move_coe ha]
  constructor
  · rintro ⟨c, c1, c2, c3⟩
    have c1 := (div_lt_iff₀ ht).1 c1
    have c2 := (lt_div_iff₀ ht).1 c2
    refine ⟨c * t, c1, c2, (h _ _ c1 c2).1 ?_⟩
    rwa [mul_div_cancel_right₀ _ ht.ne']
  · rintro ⟨c, c1, c2, c3⟩
    exact ⟨c / t, by gcongr, by gcongr, (h _ _ c1 c2).2 c3⟩

/-! ### Created slots seen through a similarity -/

section seen
variable {t : ℝ} {z a : ℂ} {v : SurfaceInput} (ht : 0 < t)
include ht

theorem rises_seen {b : S12.Address} {s r : ℝ≥0} {k : Fin 2} {E c e : ℝ} {i : ℕ} :
    Rises (seenBy t z a v) b s r k (E / t) (c / t) i (e / t) ↔ Rises v b (t.toNNReal * s) (t.toNNReal * r) k E c i e := by
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have key : ∀ (p q : S12.PrimaryNode) (σ : ℝ≥0), (sideOf (convertNode t p) k σ - perimOf (convertNode t q) < E / t - c / t ∧ (∀ u, σ ≤ u → u < r → E / t - c / t < sideOf (convertNode t p) k u) ∧
      e / t = sideOf (convertNode t p) k σ - (E / t - c / t)) ↔
      (sideOf p k (t.toNNReal * σ) - perimOf q < E - c ∧ (∀ u, t.toNNReal * σ ≤ u → u < t.toNNReal * r → E - c < sideOf p k u) ∧ e = sideOf p k (t.toNNReal * σ) - (E - c)) := fun p q σ => by
    simp only [side_unit ht, perim_unit ht, div_eq_inv_mul, ← mul_sub, mul_lt_mul_iff_right₀ hi, mul_right_inj' hi.ne']
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h u h1 h2 => ?_, fun h u h1 h2 => h _ (by gcongr) (by gcongr)⟩
    rw [← time_back ht u] at h1 h2 ⊢
    exact h _ (le_of_mul_le_mul_left h1 hT) (lt_of_mul_lt_mul_left h2 hT.le)
  constructor
  · rintro ⟨p, q, σ, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨p, m1, rfl⟩ := node_back h1
    obtain ⟨q, m2, rfl⟩ := node_back h2
    exact ⟨p, q, _, m1, m2, (born_seen ht _ _ _ _).1 h3, by gcongr, by gcongr, h6, (key p q σ).1 h7⟩
  · rintro ⟨p, q, σ, h1, h2, h3, h4, h5, h6, h7⟩
    rw [← time_back ht σ] at h3 h4 h5 h7
    exact ⟨convertNode t p, convertNode t q, _, by rw [node_seen, h1]; rfl, by rw [node_seen, h2]; rfl, (born_seen ht _ _ _ _).2 h3, lt_of_mul_lt_mul_left h4 hT.le, lt_of_mul_lt_mul_left h5 hT.le, h6, (key p q _).2 h7⟩

theorem fresh_seen (ha : a ≠ 0) (hd : Function.Injective v.2.1.1.1.2) (g g' : Rule) {b : S12.Address} {s r : ℝ≥0} {k : Fin 2} {E c : ℝ} {w : ST1.Sphere} :
    Fresh g g' (seenBy t z a v) b s r k (E / t) (c / t) w ↔ Fresh g g' v b (t.toNNReal * s) (t.toNNReal * r) k E c (affineSphere z a w) := by
  have ht0 := ht.ne'
  constructor
  · rintro ⟨i, e, q, k', c', h1, h2, h3, h4, h5⟩
    obtain ⟨q, m2, rfl⟩ := node_back h2
    obtain ⟨e, rfl⟩ : ∃ e', e = e' / t := ⟨e * t, by field_simp⟩
    obtain ⟨c', rfl⟩ : ∃ e', c' = e' / t := ⟨c' * t, by field_simp⟩
    rw [rule_seen ht] at h3
    rw [loc_seen ht ha hd] at h5
    exact ⟨i, e, q, k', c', (rises_seen ht).1 h1, m2, (on_seen ht).1 h3, by simpa using (deep_seen ht g).1 h4, by simpa using h5⟩
  · rintro ⟨i, e, q, k', c', h1, h2, h3, h4, h5⟩
    refine ⟨i, e / t, convertNode t q, k', c' / t, (rises_seen ht).2 h1, by rw [node_seen, h2]; rfl, by rw [rule_seen ht]; exact (on_seen ht).2 h3, (deep_seen ht g).2 (by simpa using h4), ?_⟩
    rw [loc_seen ht ha hd]; simpa using h5

theorem spent_seen {p : S12.PrimaryNode} {k : Fin 2} {s r : ℝ≥0} {E L L' : ℝ} (h : Spent p k (t.toNNReal * s) (t.toNNReal * r) E L L') : Spent (convertNode t p) k s r (E / t) (L / t) (L' / t) := by
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have im : sideOf (convertNode t p) k '' Ico s r = (fun x => t⁻¹ * x) '' (sideOf p k '' Ico (t.toNNReal * s) (t.toNNReal * r)) := by
    ext w
    constructor
    · rintro ⟨u, ⟨u1, u2⟩, rfl⟩
      exact ⟨_, ⟨t.toNNReal * u, ⟨by gcongr, by gcongr⟩, rfl⟩, (side_unit ht _ _ _).symm⟩
    · rintro ⟨_, ⟨u, ⟨u1, u2⟩, rfl⟩, rfl⟩
      rw [← time_back ht u] at u1 u2 ⊢
      exact ⟨_, ⟨le_of_mul_le_mul_left u1 hT, lt_of_mul_lt_mul_left u2 hT.le⟩, side_unit ht _ _ _⟩
  have glb : ∀ {A : Set ℝ} {m : ℝ}, IsGLB A m → IsGLB ((fun x => t⁻¹ * x) '' A) (t⁻¹ * m) := fun hA => (OrderIso.mulLeft₀ _ hi).isGLB_image'.2 hA
  refine ⟨?_, ?_, ?_⟩
  · have m : Tendsto (fun w : ℝ≥0 => t.toNNReal * w) (𝓝[<] r) (𝓝[<] (t.toNNReal * r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto r).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w (hw : w < r)
      exact mem_Iio.2 (by gcongr)
    rw [div_eq_inv_mul]
    exact ((h.1.comp m).const_mul t⁻¹).congr fun w => (side_unit ht _ _ _).symm
  · rw [im, side_unit ht, div_eq_inv_mul, ← mul_sub]; exact glb h.2.1
  · rw [im, div_eq_inv_mul, div_eq_inv_mul, ← mul_sub]; exact glb h.2.2

end seen
end CriticalFK.P2200
