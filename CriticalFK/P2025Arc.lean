import CriticalFK.P2025Defs

/-! P2025: two interfaces with the same labels along an interval stand at the same places there (`arc_overlap`); places convert between twins (`overlap_convert`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 P701

/-! ### Arithmetic of one shift -/

theorem shift_forth {rev : Bool} {b n w : ℤ} {P v η α β : ℝ} (hw : (v - η) * P ≤ w ∧ (w : ℝ) ≤ (v + η) * P) (h : b - sgn rev * n = w)
    (hn : α * P ≤ n ∧ (n : ℝ) ≤ β * P) : (lower rev v α β - η) * P ≤ b ∧ (b : ℝ) ≤ (lower rev v β α + η) * P := by
  have h' : (b : ℝ) - sgn rev * n = w := by exact_mod_cast h
  cases rev <;> simp only [sgn, lower, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at h' ⊢ <;> constructor <;> nlinarith [hw.1, hw.2, hn.1, hn.2]

theorem shift_back {rev : Bool} {b w : ℤ} {P v η α β : ℝ} (hw : (v - η) * P ≤ w ∧ (w : ℝ) ≤ (v + η) * P)
    (hb : lower rev v α β * P ≤ b ∧ (b : ℝ) ≤ lower rev v β α * P) (h0 : 0 ≤ (α - η) * P) :
    ∃ n : ℕ, b - sgn rev * n = w ∧ (α - η) * P ≤ n ∧ (n : ℝ) ≤ (β + η) * P := by
  have key : ∀ m : ℤ, b - sgn rev * m = w → (α - η) * P ≤ m ∧ (m : ℝ) ≤ (β + η) * P := by
    intro m h
    have h' : (b : ℝ) - sgn rev * m = w := by exact_mod_cast h
    cases rev <;> simp only [sgn, lower, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at h' hb <;> constructor <;> nlinarith [hw.1, hw.2, hb.1, hb.2]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, b - sgn rev * m = w := by
    cases rev
    · exact ⟨b - w, by simp [sgn]⟩
    · exact ⟨w - b, by simp [sgn]⟩
  obtain ⟨h1, h2⟩ := key m hm
  have hm0 : 0 ≤ m := by exact_mod_cast h0.trans h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  exact ⟨n, hm, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem upper_mono {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j ⊆ B j) : spatialUpperLimit A ⊆ spatialUpperLimit B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine subset_iInter fun k => (iInter_subset _ (max k N)).trans (closure_mono ?_)
  exact iUnion₂_subset fun j hj => (hN j ((le_max_right _ _).trans hj)).trans (subset_iUnion₂_of_subset j ((le_max_left _ _).trans hj) subset_rfl)

/-- An integer in a long window. -/
theorem window_int {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {α β : ℝ} (h0 : 0 ≤ α) (h : α < β) : ∀ᶠ j in atTop, ∃ n : ℕ, α * P j ≤ n ∧ (n : ℝ) ≤ β * P j := by
  have h1 : Tendsto (fun j => (β - α) * P j) atTop atTop := hP.const_mul_atTop (sub_pos.2 h)
  filter_upwards [h1.eventually_ge_atTop 1, hP.eventually_ge_atTop 0] with j h2 h3
  refine ⟨⌈α * P j⌉₊, Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (mul_nonneg h0 h3)
  linarith

section One
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {s : Ω × MosaicMarks} {p q : BoundaryPort} {rev : Bool} {w : ℕ → ℤ} {v α ω : ℝ}

theorem near (hP : Tendsto x.primary.scale atTop atTop) (hw : ValAt x w v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, 0 < x.primary.scale j ∧ (v - η) * x.primary.scale j ≤ w j ∧ (w j : ℝ) ≤ (v + η) * x.primary.scale j := by
  filter_upwards [hP.eventually_gt_atTop 0, (tendsto_order.1 hw).1 (v - η) (by linarith), (tendsto_order.1 hw).2 (v + η) (by linarith)] with j h1 h2 h3
  exact ⟨h1, ((lt_div_iff₀ h1).1 h2).le, ((div_lt_iff₀ h1).1 h3).le⟩

theorem Arc.lower_nonneg (h : Arc x c s p q rev w α ω) (hP : Tendsto x.primary.scale atTop atTop) (hw : ValAt x w v) : 0 ≤ lower rev v α ω := by
  obtain ⟨h0, h1, h2⟩ := h
  by_contra hlt
  rw [not_le] at hlt
  -- a window whose image is negative
  obtain ⟨α', β', a1, a2, a3, a4⟩ : ∃ α' β', α < α' ∧ α' < β' ∧ β' < ω ∧ lower rev v β' α' < 0 := by
    cases rev
    · simp only [lower, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have : α < min ω (-v) := lt_min h1 (by linarith)
      obtain ⟨β', b1, b2⟩ := exists_between this
      obtain ⟨α', b3, b4⟩ := exists_between b1
      exact ⟨α', β', b3, b4, b2.trans_le (min_le_left _ _), by have := b2.trans_le (min_le_right _ _); linarith⟩
    · simp only [lower, ↓reduceIte] at hlt ⊢
      have : max α v < ω := max_lt h1 (by linarith)
      obtain ⟨α', b1, b2⟩ := exists_between this
      obtain ⟨β', b3, b4⟩ := exists_between b2
      exact ⟨α', β', (le_max_left _ _).trans_lt b1, b3, b4, by have := (le_max_right α v).trans_lt b1; linarith⟩
  have hη : 0 < -lower rev v β' α' / 2 := by linarith
  obtain ⟨j, k1, ⟨k2, k3⟩, n, k4, k5⟩ := ((h2 α' β' a1 a2.le a3).and ((near hP hw hη).and (window_int hP (h0.trans a1.le) a2))).exists
  obtain ⟨⟨a, ha, han⟩, k6⟩ := k1.1 n k4 k5
  obtain ⟨b, -, -, hb⟩ := k6 a ha han
  have k7 := (shift_forth (n := (n : ℤ)) k3 hb ⟨by exact_mod_cast k4, by exact_mod_cast k5⟩).2
  have k8 : (0 : ℝ) ≤ ((b.2 : ℤ) : ℝ) := by exact_mod_cast Nat.zero_le _
  have k9 : (lower rev v β' α' + -lower rev v β' α' / 2) * x.primary.scale j < 0 := mul_neg_of_neg_of_pos (by linarith) k2
  linarith

/-- **Same labels stand at the same places.** -/
theorem arc_overlap (h : Arc x c s p q rev w α ω) (hP : Tendsto x.primary.scale atTop atTop) (hw : ValAt x w v) : Overlap x c s p q rev v α ω := by
  have hl := h.lower_nonneg hP hw
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, hl, fun α' β' a1 a2 a3 => (h2 α' β' a1 a2 a3).mono fun j hj n n1 n2 => (hj.1 n n1 n2).1, fun γ δ g1 g2 g3 => ?_, fun α' β' a1 a2 a3 => ?_⟩
  · -- the image is covered
    obtain ⟨α', β', a1, a2, a3, e1, e2⟩ : ∃ α' β', α < α' ∧ α' ≤ β' ∧ β' < ω ∧ lower rev v α' β' = γ ∧ lower rev v β' α' = δ := by
      cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] at g1 g3 ⊢
      · exact ⟨γ - v, δ - v, by linarith, by linarith, by linarith, by ring, by ring⟩
      · exact ⟨v - δ, v - γ, by linarith, by linarith, by linarith, by ring, by ring⟩
    obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (sub_pos.2 a1) (sub_pos.2 a3))
    have b1 := hη'.trans_le (min_le_left _ _)
    have b2 := hη'.trans_le (min_le_right _ _)
    filter_upwards [h2 (α' - η) (β' + η) (by linarith) (by linarith) (by linarith), near hP hw hη] with j k1 ⟨k2, k3⟩ m m1 m2
    obtain ⟨n, n1, n2, n3⟩ := shift_back (rev := rev) (b := (m : ℤ)) (α := α') (β := β') k3 ⟨by rw [e1]; exact_mod_cast m1, by rw [e2]; exact_mod_cast m2⟩ (mul_nonneg (by linarith) k2.le)
    obtain ⟨⟨a, ha, han⟩, k6⟩ := k1.1 n n2 n3
    obtain ⟨b, hb, -, hbn⟩ := k6 a ha han
    exact ⟨b, hb, by omega⟩
  · -- the places
    have frac : ∀ η : ℝ, 0 < η → ∃ m : ℕ, 1 / ((m : ℝ) + 1) < η := fun η hη => exists_nat_one_div_lt hη
    refine Subset.antisymm (subset_iInter fun n => ?_) (subset_iInter fun n => ?_)
    · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨m, hm⟩ := frac (min (1 / ((n : ℝ) + 1) / 2) (min (α' - α) (ω - β'))) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      have m1 := hm.trans_le (min_le_left _ _)
      have m2 := (hm.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
      have m3 := (hm.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      have m0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      refine (iInter_subset _ m).trans (upper_mono ?_)
      filter_upwards [h2 (α' - 1 / (m + 1)) (β' + 1 / (m + 1)) (by linarith) (by linarith) (by linarith), near hP hw m0] with j k1 ⟨k2, k3⟩
      refine image_mono (iUnion₂_subset fun a ha => ?_)
      obtain ⟨b, hb, hba, hbn⟩ := (k1.1 a.2 ha.2.1 ha.2.2).2 a ha.1 rfl
      have k4 := shift_forth (n := (a.2 : ℤ)) (α := α' - 1 / ((m : ℝ) + 1)) (β := β' + 1 / ((m : ℝ) + 1)) k3 hbn (by rw [Int.cast_natCast]; exact ha.2)
      rw [Int.cast_natCast] at k4
      rw [← hba]
      refine subset_iUnion₂_of_subset b ⟨hb, ?_, ?_⟩ subset_rfl
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ k2.le) k4.1
        cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> linarith
      · refine le_trans k4.2 (mul_le_mul_of_nonneg_right ?_ k2.le)
        cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> linarith
    · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨m, hm⟩ := frac (min (1 / ((n : ℝ) + 1) / 2) (min ((α' - α) / 2) ((ω - β') / 2))) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      have m1 := hm.trans_le (min_le_left _ _)
      have m2 := (hm.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
      have m3 := (hm.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      have m0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      refine (iInter_subset _ m).trans (upper_mono ?_)
      filter_upwards [h2 (α' - 2 * (1 / (m + 1))) (β' + 2 * (1 / (m + 1))) (by linarith) (by linarith) (by linarith), near hP hw m0] with j k1 ⟨k2, k3⟩
      refine image_mono (iUnion₂_subset fun b hb => ?_)
      have e : lower rev v (α' - 1 / (m + 1)) (β' + 1 / (m + 1)) = lower rev v α' β' - 1 / (m + 1) ∧
          lower rev v (β' + 1 / (m + 1)) (α' - 1 / (m + 1)) = lower rev v β' α' + 1 / (m + 1) := by
        cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> ring
      obtain ⟨i, i1, i2, i3⟩ := shift_back (rev := rev) (b := (b.2 : ℤ)) (α := α' - 1 / (m + 1)) (β := β' + 1 / (m + 1)) k3
        ⟨by rw [e.1]; exact_mod_cast hb.2.1, by rw [e.2]; exact_mod_cast hb.2.2⟩ (mul_nonneg (by linarith) k2.le)
      have i2' : (α' - 2 * (1 / (m + 1))) * x.primary.scale j ≤ i := le_trans (le_of_eq (by ring)) i2
      have i3' : (i : ℝ) ≤ (β' + 2 * (1 / (m + 1))) * x.primary.scale j := i3.trans (le_of_eq (by ring))
      obtain ⟨a, ha, hai, hab⟩ := k1.2 b hb.1 i i2' i3' i1
      rw [hab]
      refine subset_iUnion₂_of_subset a ⟨ha, ?_, ?_⟩ subset_rfl
      · rw [hai]; exact le_trans (mul_le_mul_of_nonneg_right (by linarith) k2.le) i2'
      · rw [hai]; exact i3'.trans (mul_le_mul_of_nonneg_right (by linarith) k2.le)
end One

/-! ### Twins -/
section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c c' : FiniteChartCode} {s : Ω × MosaicMarks} {s' : Ω' × MosaicMarks}
  {p q p' q' : BoundaryPort} {rev : Bool} {t v α ω : ℝ} {z a : ℂ}

theorem affine_surjective (ha : a ≠ 0) : Function.Surjective (affineSphere z a) := by
  intro w
  induction w using OnePoint.rec with
  | infty => exact ⟨OnePoint.infty, rfl⟩
  | coe w => exact ⟨((a⁻¹ * (w - z) : ℂ) : OnePoint ℂ), by
      change ((z + a * (a⁻¹ * (w - z)) : ℂ) : OnePoint ℂ) = _
      rw [mul_inv_cancel_left₀ ha]; congr 1; ring⟩

theorem lower_div (v α ω t : ℝ) (rev : Bool) : lower rev (v / t) (α / t) (ω / t) = lower rev v α ω / t := by
  cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem overlap_convert (ht : 0 < t) (ha : a ≠ 0) (hp : Converts x y t z a s.1 s'.1 (face x c s p) (face y c' s' p')) (hq : Converts x y t z a s.1 s'.1 (face x c s q) (face y c' s' q')) :
    Overlap x c s p q rev v α ω ↔ Overlap y c' s' p' q' rev (v / t) (α / t) (ω / t) := by
  have inj : ∀ A B : Set ST1.Sphere, affineSphere z a ⁻¹' A = affineSphere z a ⁻¹' B → A = B := fun A B h => (affine_surjective ha).preimage_injective h
  have low : ∀ {α' β'}, α < α' → β' < ω → α' ≤ β' → lower rev v α ω < lower rev v α' β' ∧ lower rev v α' β' ≤ lower rev v β' α' ∧ lower rev v β' α' < lower rev v ω α := by
    intro α' β' h1 h2 h3
    cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have wide : α < ω → lower rev v α ω < lower rev v ω α := by intro h; cases rev <;> simp only [lower, Bool.false_eq_true, ↓reduceIte] <;> linarith
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨by positivity, by gcongr, by rw [lower_div]; positivity, (hp α ω h0 h1).1.1 h3, ?_, fun α' β' a1 a2 a3 => ?_⟩
    · rw [lower_div, lower_div]; exact (hq _ _ h2 (wide h1)).1.1 h4
    · have b1 : α < t * α' := by rwa [div_lt_iff₀' ht] at a1
      have b3 : t * β' < ω := by rwa [lt_div_iff₀' ht] at a3
      have b2 : t * α' ≤ t * β' := by gcongr
      have k1 := (hp α ω h0 h1).2 h3 _ _ b1 b2 b3
      have k2 := (hq _ _ h2 (wide h1)).2 h4 _ _ (low b1 b3 b2).1 (low b1 b3 b2).2.1 (low b1 b3 b2).2.2
      rw [mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne'] at k1
      rw [← lower_div, ← lower_div, mul_div_cancel_left₀ _ ht.ne', mul_div_cancel_left₀ _ ht.ne'] at k2
      exact k1.trans ((congrArg _ (h5 _ _ b1 b2 b3)).trans k2.symm)
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have h0' : 0 ≤ α := by have := mul_nonneg ht.le h0; rwa [mul_div_cancel₀ _ ht.ne'] at this
    have h1' : α < ω := (div_lt_div_iff_of_pos_right ht).1 h1
    rw [lower_div] at h2 h4
    have h2' : 0 ≤ lower rev v α ω := by have := mul_nonneg ht.le h2; rwa [mul_div_cancel₀ _ ht.ne'] at this
    rw [lower_div] at h4
    have c1 := (hp α ω h0' h1').1.2 h3
    have c2 := (hq _ _ h2' (wide h1')).1.2 h4
    refine ⟨h0', h1', h2', c1, c2, fun α' β' b1 b2 b3 => inj _ _ ?_⟩
    have k1 := (hp α ω h0' h1').2 c1 _ _ b1 b2 b3
    have k2 := (hq _ _ h2' (wide h1')).2 c2 _ _ (low b1 b3 b2).1 (low b1 b3 b2).2.1 (low b1 b3 b2).2.2
    have k3 := h5 (α' / t) (β' / t) (by gcongr) (by gcongr) (by gcongr)
    rw [lower_div, lower_div] at k3
    exact k1.symm.trans (k3.trans k2)
end Two

end CriticalFK.P2025
