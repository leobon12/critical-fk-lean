import CriticalFK.P2025Arc

/-! P2202: two families of lists of labels with positions, one a shifted (or reflected) part of the other. The places of the part are places of the whole, so if the wholes convert between twins, the parts do (`part_converts`). The
proof for the places is the one of `P2025.arc_overlap`, for lists instead of interfaces of pieces. Also: the two sides of a frame as parts of its rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2202
open I01 P701 P2025

/-- Along (α,ω) the labels of F j are those of G j, moved by w j (`rev`: reflected at w j). -/
def Part (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) (rev : Bool) (w : ℕ → ℤ) (α ω : ℝ) : Prop :=
  ∀ α' β', α < α' → α' ≤ β' → β' < ω → ∀ᶠ j in atTop,
    (∀ n : ℕ, α' * P j ≤ n → (n : ℝ) ≤ β' * P j → (∃ a ∈ F j, a.2 = n) ∧ ∀ a ∈ F j, a.2 = n → ∃ b ∈ G j, b.1 = a.1 ∧ (b.2 : ℤ) - sgn rev * n = w j) ∧
    ∀ b ∈ G j, ∀ n : ℕ, α' * P j ≤ n → (n : ℝ) ≤ β' * P j → (b.2 : ℤ) - sgn rev * n = w j → ∃ a ∈ F j, a.2 = n ∧ b.1 = a.1

theorem near {P : ℕ → ℝ} {w : ℕ → ℤ} {v : ℝ} (hP : Tendsto P atTop atTop) (hw : Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 v)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, 0 < P j ∧ (v - η) * P j ≤ w j ∧ (w j : ℝ) ≤ (v + η) * P j := by
  filter_upwards [hP.eventually_gt_atTop 0, (tendsto_order.1 hw).1 (v - η) (by linarith), (tendsto_order.1 hw).2 (v + η) (by linarith)] with j h1 h2 h3
  exact ⟨h1, ((lt_div_iff₀ h1).1 h2).le, ((div_lt_iff₀ h1).1 h3).le⟩

variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)} {rev : Bool} {w : ℕ → ℤ} {v α ω : ℝ}

theorem Part.covers (h2 : Part P F G rev w α ω) : Covers P F α ω := fun α' β' a1 a2 a3 => (h2 α' β' a1 a2 a3).mono fun _ hj n n1 n2 => (hj.1 n n1 n2).1

/-- The image is covered. -/
theorem Part.image (h2 : Part P F G rev w α ω) (h0 : 0 ≤ α) (hP : Tendsto P atTop atTop) (hw : Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 v)) :
    Covers P G (lower rev v α ω) (lower rev v ω α) := by
  intro γ δ g1 g2 g3
  obtain ⟨α', β', a1, a2, a3, e1, e2⟩ : ∃ α' β', α < α' ∧ α' ≤ β' ∧ β' < ω ∧ lower rev v α' β' = γ ∧ lower rev v β' α' = δ := by
    cases rev <;> simp only [P2025.lower, Bool.false_eq_true, ↓reduceIte] at g1 g3 ⊢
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

/-- The places. -/
theorem Part.places {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {o : Ω} (h2 : Part x.primary.scale F G rev w α ω) (h0 : 0 ≤ α) (hP : Tendsto x.primary.scale atTop atTop)
    (hw : Tendsto (fun j => (w j : ℝ) / x.primary.scale j) atTop (𝓝 v)) {α' β' : ℝ} (a1 : α < α') (a2 : α' ≤ β') (a3 : β' < ω) :
    trace x o F α' β' = trace x o G (lower rev v α' β') (lower rev v β' α') := by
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
      cases rev <;> simp only [P2025.lower, Bool.false_eq_true, ↓reduceIte] <;> linarith
    · refine le_trans k4.2 (mul_le_mul_of_nonneg_right ?_ k2.le)
      cases rev <;> simp only [P2025.lower, Bool.false_eq_true, ↓reduceIte] <;> linarith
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
      cases rev <;> simp only [P2025.lower, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> ring
    obtain ⟨i, i1, i2, i3⟩ := shift_back (rev := rev) (b := (b.2 : ℤ)) (α := α' - 1 / (m + 1)) (β := β' + 1 / (m + 1)) k3
      ⟨by rw [e.1]; exact_mod_cast hb.2.1, by rw [e.2]; exact_mod_cast hb.2.2⟩ (mul_nonneg (by linarith) k2.le)
    have i2' : (α' - 2 * (1 / (m + 1))) * x.primary.scale j ≤ i := le_trans (le_of_eq (by ring)) i2
    have i3' : (i : ℝ) ≤ (β' + 2 * (1 / (m + 1))) * x.primary.scale j := i3.trans (le_of_eq (by ring))
    obtain ⟨a, ha, hai, hab⟩ := k1.2 b hb.1 i i2' i3' i1
    rw [hab]
    refine subset_iUnion₂_of_subset a ⟨ha, ?_, ?_⟩ subset_rfl
    · rw [hai]; exact le_trans (mul_le_mul_of_nonneg_right (by linarith) k2.le) i2'
    · rw [hai]; exact i3'.trans (mul_le_mul_of_nonneg_right (by linarith) k2.le)

/-- **Parts of converting families convert.** The part has the positions from 0 to about len j. -/
theorem part_converts {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {o : Ω} {o' : Ω'} {t : ℝ} {z a : ℂ} {F G F' G' : ℕ → List (ℕ × ℕ)}
    {rev : Bool} {w w' : ℕ → ℤ} {v l : ℝ} {n n' : ℕ → ℕ} (ht : 0 < t) (hP : Tendsto x.primary.scale atTop atTop) (hP' : Tendsto y.primary.scale atTop atTop)
    (hG : Converts x y t z a o o' G G')
    (h : Part x.primary.scale F G rev w 0 l) (h' : Part y.primary.scale F' G' rev w' 0 (l / t))
    (hw : Tendsto (fun j => (w j : ℝ) / x.primary.scale j) atTop (𝓝 v)) (hw' : Tendsto (fun j => (w' j : ℝ) / y.primary.scale j) atTop (𝓝 (v / t)))
    (hv : 0 ≤ lower rev v 0 l) (hn : Tendsto (fun j => (n j : ℝ) / x.primary.scale j) atTop (𝓝 l)) (hn' : Tendsto (fun j => (n' j : ℝ) / y.primary.scale j) atTop (𝓝 (l / t)))
    (hF : ∀ᶠ j in atTop, ∀ b ∈ F j, b.2 ≤ n j + 1) (hF' : ∀ᶠ j in atTop, ∀ b ∈ F' j, b.2 ≤ n' j + 1) : Converts x y t z a o o' F F' := by
  have bound : ∀ {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {n : ℕ → ℕ} {l α β : ℝ}, Tendsto P atTop atTop → Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 l) → (∀ᶠ j in atTop, ∀ b ∈ F j, b.2 ≤ n j + 1) →
      0 ≤ α → α < β → Covers P F α β → β ≤ l := by
    intro P F n l α β hP hn hF h0 h1 hC
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨α', b1, b2⟩ := exists_between (max_lt h1 hlt)
    obtain ⟨β', b3, b4⟩ := exists_between b2
    have c1 := (le_max_left _ _).trans_lt b1
    have c2 := (le_max_right _ _).trans_lt b1
    have hn1 : Tendsto (fun j => ((n j : ℝ) + 1) / P j) atTop (𝓝 l) := by
      simpa [add_div] using hn.add (tendsto_const_nhds.div_atTop hP : Tendsto (fun j => (1 : ℝ) / P j) atTop (𝓝 0))
    obtain ⟨j, d1, ⟨m, d2, d3⟩, d4, d5, d6⟩ := ((hC α' β' c1 b3.le b4).and ((window_int hP (h0.trans c1.le) b3).and (hF.and ((hn1.eventually_lt_const c2).and (hP.eventually_gt_atTop 0))))).exists
    obtain ⟨b, e1, e2⟩ := d1 m d2 d3
    have e3 := d4 b e1
    rw [e2] at e3
    have e4 : (m : ℝ) ≤ n j + 1 := by exact_mod_cast e3
    rw [div_lt_iff₀ d6] at d5
    linarith
  have small : ∀ {P : ℕ → ℝ} {F : ℕ → List (ℕ × ℕ)} {l α β : ℝ}, Covers P F 0 l → 0 ≤ α → β ≤ l → Covers P F α β := fun hC h0 h1 α' β' a1 a2 a3 => hC α' β' (h0.trans_lt a1) a2 (a3.trans_le h1)
  intro α β h0 h1
  refine ⟨⟨fun hC => ?_, fun hC => ?_⟩, fun hC α' β' a1 a2 a3 => ?_⟩
  · exact small h'.covers (by positivity) (div_le_div_of_nonneg_right (bound hP hn hF h0 h1 hC) ht.le)
  · exact small h.covers h0 ((div_le_div_iff_of_pos_right ht).1 (bound hP' hn' hF' (by positivity) (by gcongr) hC))
  · have hl := bound hP hn hF h0 h1 hC
    have b1 := h0.trans_lt a1
    have b3 := a3.trans_le hl
    rw [h.places le_rfl hP hw b1 a2 b3, h'.places le_rfl hP' hw' (by positivity) (by gcongr) (by gcongr), lower_div, lower_div]
    refine (hG (lower rev v 0 l) (lower rev v l 0) hv ?_).2 (h.image le_rfl hP hw) _ _ ?_ ?_ ?_ <;>
      cases rev <;> simp only [P2025.lower, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-! ### The sides of a frame -/
open S08 P656

theorem mem_rim {f : SlotFrame} {b : ℕ × ℕ} : b ∈ (frameRim f).zipIdx ↔ (frameRim f)[b.2]? = some b.1 := List.mem_zipIdx_iff_getElem?

/-- The left side with the target: the first slots of the rim. -/
theorem left_mem {f : SlotFrame} {b : ℕ × ℕ} : b ∈ (f.active :: f.left.reverse ++ [f.target]).zipIdx ↔ b ∈ (frameRim f).zipIdx ∧ b.2 ≤ f.left.length + 1 := by
  rw [mem_rim, List.mem_zipIdx_iff_getElem?]
  have e : frameRim f = (f.active :: f.left.reverse ++ [f.target]) ++ f.right := by simp [frameRim]
  rw [e]
  by_cases h : b.2 < (f.active :: f.left.reverse ++ [f.target]).length
  · rw [List.getElem?_append_left h]
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at h
    exact ⟨fun q => ⟨q, by omega⟩, fun q => q.1⟩
  · rw [List.getElem?_eq_none (not_lt.1 h)]
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at h
    exact ⟨fun q => (by cases q), fun q => by omega⟩

/-- The right side: position n ≥ 1 is the slot (perimeter minus n) of the rim. -/
theorem right_mem {f : SlotFrame} {u n : ℕ} (hn : 0 < n) : (u, n) ∈ sideLabels f .right ↔ n ≤ f.right.length ∧ (u, f.left.length + f.right.length + 2 - n) ∈ (frameRim f).zipIdx := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold sideLabels
  rw [mem_rim, List.mem_zipIdx_iff_getElem?]
  simp only [SlotFrame.sideList, List.getElem?_cons_succ, Nat.succ_eq_add_one]
  by_cases h : n < f.right.length
  · rw [List.getElem?_reverse h]
    have e : (frameRim f)[f.left.length + f.right.length + 2 - (n + 1)]? = f.right[f.right.length - 1 - n]? := by
      have : frameRim f = (f.active :: f.left.reverse ++ [f.target]) ++ f.right := by simp [frameRim]
      rw [this, List.getElem?_append_right (by simp; omega)]
      congr 1
      simp; omega
    rw [e]
    exact ⟨fun q => ⟨h, q⟩, fun q => q.2⟩
  · rw [List.getElem?_eq_none (by simpa using h)]
    exact ⟨fun q => (by cases q), fun q => by omega⟩

theorem right_le {f : SlotFrame} {b : ℕ × ℕ} (hb : b ∈ sideLabels f .right) : b.2 ≤ f.right.length := by
  unfold sideLabels at hb
  have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hb)).1
  simp only [SlotFrame.sideList, List.length_cons, List.length_reverse] at this
  omega

section frames
variable {P : ℕ → ℝ} {G : ℕ → List (ℕ × ℕ)} {f : ℕ → SlotFrame} {l r : ℝ} (hP : Tendsto P atTop atTop) (hG : ∀ᶠ j in atTop, G j = (frameRim (f j)).zipIdx)
include hP hG

omit hP hG in
theorem covered {j : ℕ} {n : ℕ} (h : n < (frameRim (f j)).length) : ∃ u, (u, n) ∈ (frameRim (f j)).zipIdx := ⟨_, mem_rim.2 (List.getElem?_eq_getElem h)⟩

/-- **The left side.** -/
theorem left_part {F : ℕ → List (ℕ × ℕ)} (hF : ∀ᶠ j in atTop, F j = ((f j).active :: (f j).left.reverse ++ [(f j).target]).zipIdx)
    (hl : Tendsto (fun j => ((f j).left.length : ℝ) / P j) atTop (𝓝 l)) : Part P F G false (fun _ => 0) 0 l := by
  intro α' β' _ _ a3
  filter_upwards [hG, hF, hl.eventually_const_lt a3, hP.eventually_gt_atTop 0] with j e1 e2 e3 e4
  rw [lt_div_iff₀ e4] at e3
  rw [e1, e2]
  have len : ∀ n : ℕ, (n : ℝ) ≤ β' * P j → n ≤ (f j).left.length := fun n hn => by exact_mod_cast hn.trans e3.le
  refine ⟨fun n _ n2 => ⟨?_, fun a ha hn => ⟨a, (left_mem.1 ha).1, rfl, by simp [sgn, hn]⟩⟩, fun b hb n _ n2 hn => ⟨b, left_mem.2 ⟨hb, ?_⟩, ?_, rfl⟩⟩
  · obtain ⟨u, hu⟩ := covered (f := f) (j := j) (n := n) (by have := len n n2; simp [frameRim]; omega)
    exact ⟨(u, n), left_mem.2 ⟨hu, (len n n2).trans (Nat.le_succ _)⟩, rfl⟩
  · have := len n n2; simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hn; omega
  · simp only [sgn, Bool.false_eq_true, ↓reduceIte] at hn; omega

/-- **The right side**, a reflected part. -/
theorem right_part {F : ℕ → List (ℕ × ℕ)} (hF : ∀ᶠ j in atTop, F j = sideLabels (f j) .right)
    (hr : Tendsto (fun j => ((f j).right.length : ℝ) / P j) atTop (𝓝 r)) : Part P F G true (fun j => ((f j).left.length + (f j).right.length + 2 : ℕ)) 0 r := by
  intro α' β' a1 _ a3
  filter_upwards [hG, hF, hr.eventually_const_lt a3, hP.eventually_gt_atTop 0] with j e1 e2 e3 e4
  rw [lt_div_iff₀ e4] at e3
  rw [e1, e2]
  have len : ∀ n : ℕ, (n : ℝ) ≤ β' * P j → n ≤ (f j).right.length := fun n hn => by exact_mod_cast hn.trans e3.le
  have pos : ∀ n : ℕ, α' * P j ≤ n → 0 < n := fun n hn => by exact_mod_cast (mul_pos a1 e4).trans_le hn
  refine ⟨fun n n1 n2 => ⟨?_, ?_⟩, fun b hb n n1 n2 hn => ?_⟩
  · obtain ⟨u, hu⟩ := covered (f := f) (j := j) (n := (f j).left.length + (f j).right.length + 2 - n) (by have := pos n n1; simp [frameRim]; omega)
    exact ⟨(u, n), (right_mem (pos n n1)).2 ⟨len n n2, hu⟩, rfl⟩
  · rintro ⟨u, m⟩ ha rfl
    have := len _ n2
    refine ⟨_, ((right_mem (pos _ n1)).1 ha).2, rfl, ?_⟩
    simp only [sgn, ↓reduceIte] at this ⊢; omega
  · obtain ⟨u, m⟩ := b
    have := len n n2
    simp only [sgn, ↓reduceIte] at hn
    refine ⟨(u, n), (right_mem (pos n n1)).2 ⟨this, ?_⟩, rfl, rfl⟩
    rwa [show (f j).left.length + (f j).right.length + 2 - n = m by omega]
end frames

end CriticalFK.P2202
