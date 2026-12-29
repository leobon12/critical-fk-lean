import CriticalFK.P266Cells
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! P266: the two moves on polygons. Merge: a triangle is glued to a polygon along one side.
Fold: two neighbouring sides of a polygon are glued. -/
noncomputable section
open Set Topology Metric
namespace CriticalFK.P266
open F01 (Triangle Interval edge triangleSet planeCoord sideReparam)

/-! The triangle as a cell. -/

def triLoop (x : ℝ) : ℝ × ℝ := (max (1 - x) 0 + max (x - 2) 0, max (min x (2 - x)) 0)

theorem triLoop_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : triLoop x = (1 - x, x) := by
  unfold triLoop
  rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left h0, add_zero]

theorem triLoop_two {x : ℝ} (h0 : 1 ≤ x) (h1 : x ≤ 2) : triLoop x = (0, 2 - x) := by
  unfold triLoop
  rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_left (by linarith), add_zero]

theorem triLoop_three {x : ℝ} (h0 : 2 ≤ x) : triLoop x = (x - 2, 0) := by
  unfold triLoop
  rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith), zero_add]

theorem triangle_interior : interior triangleSet = {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
  apply Subset.antisymm
  · intro p hp
    have hK := interior_subset hp
    refine ⟨?_, ?_, ?_⟩
    · refine lt_of_le_of_ne hK.1 fun h => notMem_interior (v := (-1, 0)) (fun t ht hm => ?_) hp
      have : 0 ≤ p.1 + t * (-1) := hm.1
      linarith
    · refine lt_of_le_of_ne hK.2.1 fun h => notMem_interior (v := (0, -1)) (fun t ht hm => ?_) hp
      have : 0 ≤ p.2 + t * (-1) := hm.2.1
      linarith
    · refine lt_of_le_of_ne hK.2.2 fun h => notMem_interior (v := (1, 1)) (fun t ht hm => ?_) hp
      have : (p.1 + t * 1) + (p.2 + t * 1) ≤ 1 := hm.2.2
      linarith
  · refine interior_maximal (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ?_
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem triLoop_image : triLoop '' Ico 0 3 = frontier triangleSet := by
  rw [F01.isClosed_triangleSet.frontier_eq, triangle_interior]
  ext ⟨a, b⟩
  constructor
  · rintro ⟨x, hx, h⟩
    rcases le_total x 1 with h1 | h1
    · rw [triLoop_one hx.1 h1] at h; cases h
      exact ⟨⟨by simpa using h1, hx.1, by simp⟩, fun h => by have := h.2.2; simp at this⟩
    rcases le_total x 2 with h2 | h2
    · rw [triLoop_two h1 h2] at h; cases h
      exact ⟨⟨le_rfl, by simpa using h2, by simp; linarith⟩, fun h => lt_irrefl _ h.1⟩
    · rw [triLoop_three h2] at h; cases h
      exact ⟨⟨by simpa using h2, le_rfl, by simp; linarith [hx.2]⟩, fun h => lt_irrefl _ h.2.1⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    simp only at h1 h2 h3
    by_cases hs : a + b = 1
    · refine ⟨b, ⟨h2, by linarith⟩, ?_⟩
      rw [triLoop_one h2 (by linarith)]; exact Prod.ext (by simp; linarith) rfl
    by_cases ha : a = 0
    · refine ⟨2 - b, ⟨by linarith, by linarith⟩, ?_⟩
      rw [triLoop_two (by linarith) (by linarith)]; exact Prod.ext ha.symm (by simp)
    have hb : b = 0 := by
      by_contra hb
      exact h4 ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 (Ne.symm hb), lt_of_le_of_ne h3 hs⟩
    refine ⟨2 + a, ⟨by linarith, ?_⟩, ?_⟩
    · have := lt_of_le_of_ne h3 hs; linarith
    · rw [triLoop_three (by linarith)]; exact Prod.ext (by simp) hb.symm

theorem triLoop_inj : InjOn triLoop (Ico 0 3) := by
  have key : ∀ x ∈ Ico (0 : ℝ) 3, ∀ y ∈ Ico (0 : ℝ) 3, x < y → triLoop x ≠ triLoop y := by
    intro x hx y hy hxy h
    rcases le_total y 1 with hy1 | hy1
    · rw [triLoop_one hx.1 (by linarith), triLoop_one hy.1 hy1] at h
      have := (Prod.mk.inj h).2; linarith
    rcases le_total y 2 with hy2 | hy2
    · rw [triLoop_two hy1 hy2] at h
      rcases le_total x 1 with hx1 | hx1
      · rw [triLoop_one hx.1 hx1] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h; linarith
      · rw [triLoop_two hx1 (by linarith)] at h
        have := (Prod.mk.inj h).2; linarith
    · rw [triLoop_three hy2] at h
      rcases le_total x 1 with hx1 | hx1
      · rw [triLoop_one hx.1 hx1] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h; linarith [hy.2]
      rcases le_total x 2 with hx2 | hx2
      · rw [triLoop_two hx1 hx2] at h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h; linarith
      · rw [triLoop_three hx2] at h
        have := (Prod.mk.inj h).1; linarith
  intro x hx y hy h
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact (key x hx y hy h1 h).elim
  · exact h1
  · exact (key y hy x hx h1 h.symm).elim

theorem planeCoord_linear : IsLinearMap ℝ planeCoord where
  map_add p q := by
    change ((p.1 + q.1 : ℝ) : ℂ) + ((p.2 + q.2 : ℝ) : ℂ) * F01.omega =
      ((p.1 : ℂ) + p.2 * F01.omega) + ((q.1 : ℂ) + q.2 * F01.omega)
    push_cast; ring
  map_smul c p := by
    change ((c * p.1 : ℝ) : ℂ) + ((c * p.2 : ℝ) : ℂ) * F01.omega = c • ((p.1 : ℂ) + p.2 * F01.omega)
    rw [Complex.real_smul]; push_cast; ring

theorem triangleSet_convex : Convex ℝ triangleSet := by
  intro p hp q hq a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨h4, h5, h6⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ a * p.1 + b * q.1; positivity
  · change 0 ≤ a * p.2 + b * q.2; positivity
  · change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ 1; nlinarith

/-- The triangle is a disc, with its sides 1, 2, 0 on the three thirds of the circle. -/
theorem exists_triangle_disc : ∃ T : Dsk ≃ₜ Triangle, ∀ t : Interval,
    T (bd (t / 3)) = edge 1 t ∧ T (bd ((1 + t) / 3)) = edge 2 t ∧ T (bd ((2 + t) / 3)) = edge 0 t := by
  have hb : IsBdry (planeCoord '' triangleSet) 3 (planeCoord ∘ triLoop) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (planeCoord.continuous.comp (by unfold triLoop; fun_prop)).continuousOn
    · change planeCoord (triLoop 0) = planeCoord (triLoop 3)
      rw [triLoop_one le_rfl zero_le_one, triLoop_three (by norm_num)]; norm_num
    · exact planeCoord.injective.comp_injOn triLoop_inj
    · rw [image_comp, triLoop_image, planeCoord.image_frontier]
  obtain ⟨H, hH⟩ := exists_cell (F01.isCompact_triangleSet.image planeCoord.continuous)
    (triangleSet_convex.is_linear_image planeCoord_linear) (by
      rw [← planeCoord.image_interior, triangle_interior]
      exact ⟨_, (1 / 3, 1 / 3), by norm_num, rfl⟩) (by norm_num) hb
  have h1 : ∀ x ∈ Icc (0 : ℝ) 3, ∀ q : Triangle, triLoop x = q.val →
      H.trans (planeCoord.image triangleSet).symm (bd (x / 3)) = q := by
    intro x hx q hq
    apply (planeCoord.image triangleSet).injective
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext
    rw [hH x hx]
    exact congrArg planeCoord hq
  refine ⟨H.trans (planeCoord.image triangleSet).symm, fun t => ?_⟩
  obtain ⟨h2, h3⟩ := t.2
  refine ⟨h1 _ ⟨h2, by linarith⟩ _ (triLoop_one h2 h3), h1 _ ⟨by linarith, by linarith⟩ _ ?_,
    h1 _ ⟨by linarith, by linarith⟩ _ ?_⟩
  · rw [triLoop_two (by linarith) (by linarith)]
    exact Prod.ext rfl (by simp [edge]; ring)
  · rw [triLoop_three (by linarith)]
    exact Prod.ext (by simp [edge]) rfl

/-! Merge. -/

theorem exists_merge {p : ℝ} (hp : 0 < p) : ∃ (u : Dsk → Dsk) (v : Triangle → Dsk),
    Continuous u ∧ Continuous v ∧ Function.Injective u ∧ Function.Injective v ∧
    (∀ z, (∃ y, u y = z) ∨ ∃ q, v q = z) ∧
    (∀ y ∈ Icc 0 p, u (bd (y / (p + 1))) = bd (y / (p + 2))) ∧
    (∀ t : Interval, v (edge 1 t) = bd ((p + t) / (p + 2)) ∧ v (edge 2 t) = bd ((p + 1 + t) / (p + 2)) ∧
      u (bd ((p + (1 - t)) / (p + 1))) = v (edge 0 t)) ∧
    (∀ z q, u z = v q → ∃ t : Interval, z = bd ((p + (1 - t)) / (p + 1)) ∧ q = edge 0 t) := by
  obtain ⟨U, hU⟩ := exists_cell halfDisc_compact halfDisc_convex halfDisc_nonempty (by linarith)
    (halfLoop_bdry hp (lt_add_one p))
  obtain ⟨V, hV⟩ := exists_cell halfDisc_compact halfDisc_convex halfDisc_nonempty (by norm_num)
    (halfLoop_bdry (p := 2) (m := 3) (by norm_num) (by norm_num))
  obtain ⟨T, hT⟩ := exists_triangle_disc
  obtain ⟨Q, hQ⟩ := exists_cell (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩) (by linarith) (speedLoop_bdry hp two_pos)
  let a : halfDisc → Dsk := fun z => ⟨z, z.2.1⟩
  let b : halfDisc → Dsk := fun z => ⟨-z, by
    have := z.2.1; rw [mem_closedBall_zero_iff] at this ⊢; rwa [norm_neg]⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : Continuous b := continuous_subtype_val.neg.subtype_mk _
  have cover : ∀ z : Dsk, (∃ w, a w = z) ∨ ∃ w, b w = z := by
    intro z
    rcases le_total 0 (z : ℂ).im with h | h
    · exact Or.inl ⟨⟨z, z.2, h⟩, rfl⟩
    · refine Or.inr ⟨⟨-z, ?_, ?_⟩, Subtype.ext (neg_neg _)⟩
      · have := z.2; rw [mem_closedBall_zero_iff] at this ⊢; rwa [norm_neg]
      · change 0 ≤ (-(z : ℂ)).im; rw [Complex.neg_im]; linarith
  have hQ' : ∀ (x : ℝ) (w : Dsk), x ∈ Icc 0 (p + 2) → (w : ℂ) = speedLoop p 2 x →
      Q.symm w = bd (x / (p + 2)) := by
    intro x w hx hw
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hw.trans (hQ x hx).symm)
  have hline : ∀ t : Interval, (a (U (bd ((p + (1 - t)) / (p + 1)))) : ℂ) = b (V (T.symm (edge 0 t))) := by
    intro t
    obtain ⟨h1, h2⟩ := t.2
    change (U _ : ℂ) = -(V _ : ℂ)
    rw [← (hT t).2.2, Homeomorph.symm_apply_apply, hU _ ⟨by linarith, by linarith⟩,
      hV _ ⟨by linarith, by linarith⟩, halfLoop_line hp (by linarith), halfLoop_line two_pos (by linarith),
      ← Complex.ofReal_neg]
    congr 1; ring
  refine ⟨fun y => Q.symm (a (U y)), fun q => Q.symm (b (V (T.symm q))),
    Q.symm.continuous.comp (ha.comp U.continuous),
    Q.symm.continuous.comp (hb.comp (V.continuous.comp T.symm.continuous)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z h
    have h0 : a (U y) = a (U z) := Q.symm.injective h
    have h1 : (U y : ℂ) = U z := congrArg (fun w : Dsk => (w : ℂ)) h0
    exact U.injective (Subtype.ext h1)
  · intro y z h
    have h0 : b (V (T.symm y)) = b (V (T.symm z)) := Q.symm.injective h
    have h1 : -(V (T.symm y) : ℂ) = -(V (T.symm z) : ℂ) := congrArg (fun w : Dsk => (w : ℂ)) h0
    exact T.symm.injective (V.injective (Subtype.ext (neg_injective h1)))
  · intro z
    rcases cover (Q z) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨U.symm w, by simp only [Homeomorph.apply_symm_apply, hw, Homeomorph.symm_apply_apply]⟩
    · refine Or.inr ⟨T (V.symm w), ?_⟩
      simp only [Homeomorph.apply_symm_apply, hw, Homeomorph.symm_apply_apply]
  · intro y hy
    apply hQ' y _ ⟨hy.1, by linarith [hy.2]⟩
    change (U _ : ℂ) = _
    rw [hU y ⟨hy.1, by linarith [hy.2]⟩, halfLoop_arc hy.2, speedLoop_low hy.2]
  · intro t
    obtain ⟨h1, h2⟩ := t.2
    have neg_ex : ∀ x : ℝ, -ex x = ex (1 / 2 + x) := by intro x; rw [ex_add, ex_half]; ring
    refine ⟨?_, ?_, congrArg Q.symm (Subtype.ext (hline t))⟩
    · apply hQ' _ _ ⟨by linarith, by linarith⟩
      change -(V _ : ℂ) = _
      rw [← (hT t).1, Homeomorph.symm_apply_apply, hV _ ⟨h1, by linarith⟩, halfLoop_arc (by linarith),
        speedLoop_high hp (by linarith), neg_ex]
      congr 2; ring
    · apply hQ' _ _ ⟨by linarith, by linarith⟩
      change -(V _ : ℂ) = _
      rw [← (hT t).2.1, Homeomorph.symm_apply_apply, hV _ ⟨by linarith, by linarith⟩, halfLoop_arc (by linarith),
        speedLoop_high hp (by linarith), neg_ex]
      congr 2; ring
  · intro z q h
    have h1 : (U z : ℂ) = -(V (T.symm q) : ℂ) := congrArg Subtype.val (Q.symm.injective h)
    have h2 : (U z : ℂ).im = 0 := by
      have h3 := (U z).2.2
      have h4 := (V (T.symm q)).2.2
      change 0 ≤ (U z : ℂ).im at h3
      change 0 ≤ (V (T.symm q) : ℂ).im at h4
      have h5 := congrArg Complex.im h1
      rw [Complex.neg_im] at h5; linarith
    have h3 : (U z : ℂ) = ((U z : ℂ).re : ℂ) := Complex.ext rfl (by rw [h2, Complex.ofReal_im])
    have h4 : |(U z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp (U z).2.1)
    obtain ⟨h5, h6⟩ := abs_le.mp h4
    let t : Interval := ⟨(1 - (U z : ℂ).re) / 2, by constructor <;> linarith⟩
    have hz : z = bd ((p + (1 - t)) / (p + 1)) := by
      apply U.injective
      apply Subtype.ext
      have ht : (t : ℝ) = (1 - (U z : ℂ).re) / 2 := rfl
      rw [hU _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, halfLoop_line hp (by linarith [t.2.2]), h3]
      congr 1
      rw [ht]; ring
    refine ⟨t, hz, ?_⟩
    apply T.symm.injective
    apply V.injective
    apply Subtype.ext
    apply neg_injective
    rw [← h1, hz]
    exact hline t

/-- The same for any side `k` of the triangle. -/
theorem sideReparam_next (k : Fin 3) (t : Interval) :
    sideReparam k (edge k t) = edge 0 t ∧ sideReparam k (edge (k + 1) t) = edge 1 t ∧
      sideReparam k (edge (k + 2) t) = edge 2 t := by
  refine ⟨F01.sideReparam_edge k t, ?_, ?_⟩ <;>
    fin_cases k <;> apply Subtype.ext <;> simp [sideReparam, F01.rotateTriangle, edge]

/-! Fold. -/

theorem exists_fold {p : ℝ} (hp : 0 < p) : ∃ F : Dsk → Dsk, Continuous F ∧ Function.Surjective F ∧
    (∀ y ∈ Icc 0 p, F (bd (y / (p + 2))) = bd (y / p)) ∧
    (∀ t : Interval, F (bd ((p + t) / (p + 2))) = F (bd ((p + 1 + (1 - t)) / (p + 2)))) ∧
    (∀ z w, F z = F w → z = w ∨ ∃ t : Interval,
      (z = bd ((p + t) / (p + 2)) ∧ w = bd ((p + 1 + (1 - t)) / (p + 2))) ∨
      (w = bd ((p + t) / (p + 2)) ∧ z = bd ((p + 1 + (1 - t)) / (p + 2)))) ∧
    (∀ x, F (bd ((p + 1) / (p + 2))) ≠ bd x) := by
  obtain ⟨U, hU⟩ := exists_cell halfDisc_compact halfDisc_convex halfDisc_nonempty (by linarith)
    (halfLoop_bdry hp (by linarith : p < p + 2))
  have line : ∀ s ∈ Icc (0 : ℝ) 2, (U (bd ((p + s) / (p + 2))) : ℂ) = ((s - 1 : ℝ) : ℂ) := by
    intro s hs
    rw [hU _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, halfLoop_line hp (by linarith [hs.1])]
    congr 1; ring_nf
  let F : Dsk → Dsk := fun z => ⟨(U z : ℂ) ^ 2, by
    have := mem_closedBall_zero_iff.mp (U z).2.1
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) this⟩
  have hF : ∀ z, (F z : ℂ) = (U z : ℂ) ^ 2 := fun _ => rfl
  refine ⟨F, ((continuous_subtype_val.comp U.continuous).pow 2).subtype_mk _, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) (n := 2) two_pos
    have hn : ‖s‖ ≤ 1 := by
      have h1 := mem_closedBall_zero_iff.mp w.2
      rw [← hs, norm_pow] at h1
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
    have key : ∀ s : ℂ, s ^ 2 = w → ‖s‖ ≤ 1 → 0 ≤ s.im → ∃ z, F z = w := by
      intro s h1 h2 h3
      refine ⟨U.symm ⟨s, mem_closedBall_zero_iff.mpr h2, h3⟩, Subtype.ext ?_⟩
      rw [hF, Homeomorph.apply_symm_apply]; exact h1
    rcases le_total 0 s.im with h | h
    · exact key s hs hn h
    · exact key (-s) (by rw [neg_sq, hs]) (by rwa [norm_neg]) (by rw [Complex.neg_im]; linarith)
  · intro y hy
    apply Subtype.ext
    rw [hF, hU _ ⟨hy.1, by linarith [hy.2]⟩, halfLoop_arc hy.2, sq, ← ex_add]
    change _ = ex _
    congr 1; field_simp; ring
  · intro t
    obtain ⟨h1, h2⟩ := t.2
    apply Subtype.ext
    rw [hF, hF, line t ⟨h1, by linarith⟩, add_assoc, line (1 + (1 - t)) ⟨by linarith, by linarith⟩]
    push_cast; ring
  · intro z w h
    have h1 : (U z : ℂ) ^ 2 = (U w : ℂ) ^ 2 := congrArg Subtype.val h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1 | h1
    · exact Or.inl (U.injective (Subtype.ext h1))
    right
    have h2 : (U z : ℂ).im = 0 := by
      have h3 : 0 ≤ (U z : ℂ).im := (U z).2.2
      have h4 : 0 ≤ (U w : ℂ).im := (U w).2.2
      have h5 := congrArg Complex.im h1
      rw [Complex.neg_im] at h5; linarith
    have h3 : (U z : ℂ) = ((U z : ℂ).re : ℂ) := Complex.ext rfl (by rw [h2, Complex.ofReal_im])
    have h4 : |(U z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp (U z).2.1)
    obtain ⟨h5, h6⟩ := abs_le.mp h4
    have at_z : z = bd ((p + ((U z : ℂ).re + 1)) / (p + 2)) := by
      apply U.injective; apply Subtype.ext
      rw [line _ ⟨by linarith, by linarith⟩, add_sub_cancel_right]; exact h3
    have at_w : w = bd ((p + (1 - (U z : ℂ).re)) / (p + 2)) := by
      apply U.injective; apply Subtype.ext
      rw [line _ ⟨by linarith, by linarith⟩, ← neg_eq_iff_eq_neg.mpr h1]
      conv_lhs => rw [h3]
      push_cast; ring
    rcases le_total (U z : ℂ).re 0 with h | h
    · refine ⟨⟨(U z : ℂ).re + 1, by constructor <;> linarith⟩, Or.inl ⟨at_z, ?_⟩⟩
      rw [at_w]; congr 2; ring
    · refine ⟨⟨1 - (U z : ℂ).re, by constructor <;> linarith⟩, Or.inr ⟨at_w, ?_⟩⟩
      conv_lhs => rw [at_z]
      congr 2; ring
  · intro x h
    have h1 : (F (bd ((p + 1) / (p + 2))) : ℂ) = 0 := by
      rw [hF, line 1 ⟨by norm_num, by norm_num⟩]; simp
    rw [h] at h1
    exact ex_ne_zero x h1

end CriticalFK.P266
