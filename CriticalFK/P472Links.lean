import CriticalFK.P472Levels
import CriticalFK.S07DefsCanonical

/-! P472, part 32: links of the two contours of a path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S07

variable {v : CornerPath} {a : Side}

/-- The open places of a contour: the initial front and the open apertures. -/
def Opn (v : CornerPath) (a : Side) : Set ℝ := Iio 1 ∪ ⋃ t : {t : ℝ≥0 // (t : ℝ≥0∞) < v.1}, Ioo (contourBefore v a t) (contourAfter v a t)

/-- The copies of the tips. -/
def Tps (v : CornerPath) (a : Side) : Set ℝ := {r | ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ (r = contourBefore v a t ∨ r = contourAfter v a t)}

theorem opn_open : IsOpen (Opn v a) := isOpen_Iio.union (isOpen_iUnion fun _ => isOpen_Ioo)

theorem before_one (t : ℝ≥0) : 1 ≤ contourBefore v a t := by
  rw [P142.contourBefore_eq]
  have := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
  have h2 : (0 : ℝ) ≤ t := t.coe_nonneg
  linarith

/-- Two times with a common place are equal. -/
theorem time_one {r : ℝ} {s t : ℝ≥0} (h1 : contourBefore v a s ≤ r) (h2 : r ≤ contourAfter v a s) (h3 : contourBefore v a t ≤ r)
    (h4 : r ≤ contourAfter v a t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · linarith [P183.after_lt_before v a h]
  · exact h
  · linarith [P183.after_lt_before v a h]

theorem tps_opn : Disjoint (Tps v a) (Opn v a) := by
  rw [disjoint_left]
  rintro r ⟨t, -, ht⟩ (h | h)
  · have h1 : r < 1 := h
    have h2 := before_one (v := v) (a := a) t
    have h3 := P183.before_le_after v a t
    rcases ht with rfl | rfl <;> linarith
  · obtain ⟨⟨s, hs⟩, h⟩ := mem_iUnion.1 h
    have h3 := P183.before_le_after v a t
    have e : t = s := time_one (r := r) (by rcases ht with rfl | rfl <;> linarith) (by rcases ht with rfl | rfl <;> linarith) h.1.le h.2.le
    subst e
    rcases ht with rfl | rfl
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ h.2

/-- Every place before the end has a time. -/
theorem time_of (hv : CornerRegular v) {r : ℝ} (h1 : 1 ≤ r) (h2 : r < contourEnd v a) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ contourBefore v a t ≤ r ∧ r ≤ contourAfter v a t := by
  have h3 : r ∈ Icc 1 (P142.B (P142.Wc v a) (P142.ST v) v.1.toNNReal) := ⟨h1, by rw [← P142.contourEnd_eq hv.2.1]; exact h2.le⟩
  obtain ⟨t, ht, k1, k2, -⟩ := (P142.completed_canon hv a).param P142.Wc_nonneg P142.Wc_summable h3
  rw [← P142.contourBefore_eq] at k1
  rw [← P142.contourAfter_eq] at k2
  refine ⟨t, ?_, k1, k2⟩
  rcases ht.lt_or_eq with h | h
  · rw [← ENNReal.coe_toNNReal hv.2.1.ne]; exact ENNReal.coe_lt_coe.2 h
  · rw [h, P142.contourBefore_eq, ← P142.contourEnd_eq hv.2.1] at k1
    exact absurd h2 (not_lt.2 k1)

theorem cover (hv : CornerRegular v) {r : ℝ} (h2 : r < contourEnd v a) : r ∈ Tps v a ∪ Opn v a := by
  rcases lt_or_ge r 1 with h | h
  · exact Or.inr (Or.inl h)
  obtain ⟨t, ht, k1, k2⟩ := time_of hv h h2
  rcases k1.eq_or_lt with h3 | h3
  · exact Or.inl ⟨t, ht, Or.inl h3.symm⟩
  rcases k2.eq_or_lt with h4 | h4
  · exact Or.inl ⟨t, ht, Or.inr h4⟩
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨t, ht⟩, h3, h4⟩))

/-- Jumps of each side are dense. -/
theorem jumps_dense (hI : IntrinsicClock v) (a : Side) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < v.1) :
    ∃ u ∈ Ioo s t, IsJump v (u, a) := by
  obtain ⟨t', h1, h2⟩ := exists_between hst
  have ht' : (t' : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 h2).trans ht
  by_contra k
  push Not at k
  have hgap : (0 : ℝ) < (t' : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 h1)
  obtain ⟨n, hn⟩ := ((hI t' ht' a).2 (((t' : ℝ) - s) / 2) (by linarith)).exists
  have h3 := hn s h1.le
  have h4 := hn t' le_rfl
  have e : positiveCount v a ((1 / 2 : ℝ) ^ n) s = positiveCount v a ((1 / 2 : ℝ) ^ n) t' := by
    unfold positiveCount
    congr 2
    ext m
    refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun ha => ⟨fun h => ⟨h.1.trans h1.le, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    by_contra c
    refine k j.1 ⟨not_le.1 c, h.1.trans_lt h2⟩ ?_
    have := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨m, hj⟩
    rw [← ha]; exact this
  rw [e] at h3
  rw [abs_lt] at h3 h4
  linarith [h3.1, h3.2, h4.1, h4.2]

/-- Every interval of places has an open place. -/
theorem opn_dense (hv : CornerRegular v) (hI : IntrinsicClock v) {x y : ℝ} (hxy : x < y) (hy : y < contourEnd v a) : ∃ z ∈ Ioo x y, z ∈ Opn v a := by
  rcases lt_or_ge x 1 with h | h
  · obtain ⟨z, h1, h2⟩ := exists_between (lt_min hxy h)
    exact ⟨z, ⟨h1, h2.trans_le (min_le_left _ _)⟩, Or.inl (h2.trans_le (min_le_right _ _))⟩
  obtain ⟨s, hs, s1, s2⟩ := time_of hv h (hxy.trans hy)
  obtain ⟨t, ht, t1, t2⟩ := time_of hv (h.trans hxy.le) hy
  rcases lt_trichotomy s t with hst | rfl | hst
  · obtain ⟨u, hu, hj⟩ := jumps_dense hI a hst ht
    have h1 : contourBefore v a u < contourAfter v a u := by
      rw [P142.contourBefore_eq, P142.contourAfter_eq]
      exact (P142.jump_iff P142.dur_pos P142.dur_summable u).2 hj
    obtain ⟨z, h2, h3⟩ := exists_between h1
    refine ⟨z, ⟨?_, ?_⟩, Or.inr (mem_iUnion.2 ⟨⟨u, (ENNReal.coe_lt_coe.2 hu.2).trans ht⟩, h2, h3⟩)⟩
    · linarith [P183.after_lt_before v a hu.1]
    · linarith [P183.after_lt_before v a hu.2]
  · obtain ⟨z, h2, h3⟩ := exists_between hxy
    exact ⟨z, ⟨h2, h3⟩, Or.inr (mem_iUnion.2 ⟨⟨s, hs⟩, s1.trans_lt h2, h3.trans_le t2⟩)⟩
  · linarith [P183.after_lt_before v a hst]

/-- Two different copies of tips are not linked. -/
theorem no_tip_link (hv : CornerRegular v) (hP : ∀ s t, RecordLink v a s t → s = t) {r r' : ℝ} (h0 : 0 ≤ r) (h1 : r' ≤ contourEnd v a)
    (hr : r ∈ Tps v a) (hr' : r' ∈ Tps v a) (hrr : r < r') (e : contourHeight v a r = contourHeight v a r')
    (hx : ∀ x ∈ Icc r r', contourHeight v a r ≤ contourHeight v a x) : False := by
  obtain ⟨s, hs, k⟩ := hr
  obtain ⟨t, ht, k'⟩ := hr'
  have hst : s = t := hP s t ⟨⟨(a, r), h0, hrr.le.trans h1⟩, ⟨(a, r'), h0.trans hrr.le, h1⟩, rfl, rfl, ⟨hs, k⟩, ⟨ht, k'⟩, rfl, e, by
    show ∀ x ∈ Icc (min r r') (max r r'), _
    rw [min_eq_left hrr.le, max_eq_right hrr.le]; exact hx⟩
  subst hst
  have h3 := P183.before_le_after v a s
  obtain ⟨rfl, rfl⟩ : r = contourBefore v a s ∧ r' = contourAfter v a s := by
    rcases k with rfl | rfl <;> rcases k' with rfl | rfl
    · exact absurd hrr (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · linarith
    · exact absurd hrr (lt_irrefl _)
  rw [(P143.tips hv hs).1, (P143.tips hv hs).2] at e
  exact P143.jump_ne (P143.jump_of_lt hrr) e

/-- **Strict links.** -/
theorem strict_links (hv : CornerRegular v) (hP : ∀ s t, RecordLink v a s t → s = t) (hI : IntrinsicClock v) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Icc 0 (contourEnd v a))) (h0 : ψ 0 = ψ (contourEnd v a))
    (H : ∀ p ∈ Opn v a, ∀ q ∈ Opn v a, 0 < p → p < q → q < contourEnd v a → contourHeight v a p = contourHeight v a q →
      (∀ x ∈ Ioo p q, contourHeight v a p < contourHeight v a x) → ψ p = ψ q)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ contourEnd v a) (e : contourHeight v a p = contourHeight v a q)
    (hx : ∀ x ∈ Ioo p q, contourHeight v a p < contourHeight v a x) : ψ p = ψ q := by
  have hE := P142.one_lt_end (a := a) hv
  set f := contourHeight v a with hf
  set E := contourEnd v a with hEd
  have hfc : ContinuousOn f (Icc 0 E) := P142.height_continuousOn hv
  rcases hp.eq_or_lt with rfl | hp0
  · have hq2 : q = E := by
      by_contra k
      have := P142.height_pos hv (a := a) ⟨hpq, lt_of_le_of_ne hq k⟩
      rw [← hf, ← e, hf, P142.height_zero] at this; exact lt_irrefl _ this
    rw [hq2]; exact h0
  have hqE : q < E := by
    refine lt_of_le_of_ne hq fun k => ?_
    have := P142.height_pos hv (a := a) ⟨hp0, hpq.trans_le hq⟩
    rw [← hf, e, k, hf, hEd, P142.height_end hv] at this; exact lt_irrefl _ this
  obtain ⟨c, hc1, hc2⟩ := exists_between hpq
  have hM := hx c ⟨hc1, hc2⟩
  set F := f p with hF
  have hfl : ContinuousOn f (Icc p c) := hfc.mono (Icc_subset_Icc hp0.le (hc2.le.trans hq))
  have hfr : ContinuousOn (fun x => f (-x)) (Icc (-q) (-c)) :=
    (hfc.mono (Icc_subset_Icc (hp0.trans hc1).le hq)).comp (continuous_neg.continuousOn) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- a level between two given ones with two open ends
  have key : ∀ u₁, F < u₁ → u₁ ≤ f c → ∃ u ∈ Ioo F u₁, ∃ r ∈ Ioo p c, ∃ r' ∈ Ioo c q, f r = u ∧ f r' = u ∧ (∀ x ∈ Ioo r r', u < f x) ∧ ψ r = ψ r' := by
    intro u₁ hu1 hu2
    obtain ⟨w₀, w₁, a1, a2, a3, a4⟩ := open_levels hfl (opn_open (v := v) (a := a)) tps_opn (fun r hr => cover hv (hr.2.trans (hc2.trans_le hq)))
      (fun r hr r' hr' t t' hrr e hx => no_tip_link hv hP (hp0.trans hr.1).le (hr'.2.trans (hc2.trans_le hq)).le t t' hrr e hx)
      (fun x y _ hxy hy => opn_dense hv hI hxy (hy.trans (hc2.trans_le hq))) hu1 le_rfl hu2 hc1.le
    obtain ⟨z₀, z₁, b1, b2, b3, b4⟩ := open_levels hfr (Tip := Neg.neg ⁻¹' Tps v a) (Op := Neg.neg ⁻¹' Opn v a) (opn_open.preimage continuous_neg)
      (tps_opn.preimage _) (fun r hr => cover (r := -r) hv (by linarith [hr.1]))
      (fun r hr r' hr' t t' hrr e hx => no_tip_link hv hP (r := -r') (r' := -r) (by linarith [hr'.2, hp0]) (by linarith [hr.1]) t' t (by linarith) e.symm
        fun x hx' => by show f (-r') ≤ f x; rw [← e]; have := hx (-x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩; simpa using this)
      (fun x y hx hxy hy => by
        obtain ⟨z, hz, hz'⟩ := opn_dense (a := a) hv hI (show -y < -x by linarith) (by linarith)
        exact ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by simpa using hz'⟩) a2 (by simp only [neg_neg]; rw [← e]; exact a1) (by simp only [neg_neg]; exact a3.trans hu2) (by linarith)
    obtain ⟨u, hu⟩ := exists_between b2
    have huw : u ∈ Ioo w₀ w₁ := ⟨b1.trans_lt hu.1, hu.2.trans_le b3⟩
    obtain ⟨r, ⟨r1, r2⟩, r3, r4⟩ := a4 u huw
    obtain ⟨r', ⟨s1, s2⟩, s3, s4⟩ := b4 u hu
    have hall : ∀ x ∈ Ioo r (-r'), u < f x := fun x hx => by
      rcases le_or_gt x c with h | h
      · exact r4 x ⟨hx.1, h⟩
      · have := s4 (-x) ⟨by linarith [hx.2], by linarith⟩; simpa using this
    refine ⟨u, ⟨a1.trans_lt huw.1, huw.2.trans_le a3⟩, r, r1, -r', ⟨by linarith [s1.2], by linarith [s1.1]⟩, r3, s3, hall, ?_⟩
    exact H r r2 (-r') s2 (hp0.trans r1.1) (by linarith [r1.2, s1.2]) (by linarith [s1.1]) (r3.trans s3.symm) (by show ∀ x ∈ Ioo r (-r'), f r < f x; rw [r3]; exact hall)
  -- the limit
  by_contra hne
  have hd : 0 < dist (ψ p) (ψ q) := dist_pos.2 hne
  have cp := hψ p ⟨hp0.le, hpq.le.trans hq⟩
  have cq := hψ q ⟨(hp0.trans hpq).le, hq⟩
  obtain ⟨δ₁, d1, d2⟩ := Metric.continuousWithinAt_iff.1 cp _ (half_pos hd)
  obtain ⟨δ₂, d3, d4⟩ := Metric.continuousWithinAt_iff.1 cq _ (half_pos hd)
  -- a level under which the ends are near
  have near : ∃ u₁, F < u₁ ∧ u₁ ≤ f c ∧ (∀ x ∈ Icc p c, f x < u₁ → x < p + δ₁) ∧ ∀ x ∈ Icc c q, f x < u₁ → q - δ₂ < x := by
    have m1 : ∃ m > F, ∀ x ∈ Icc p c, f x < m → x < p + δ₁ := by
      by_cases hn : (Icc (p + δ₁) c).Nonempty
      · obtain ⟨z, hz, hzm⟩ := isCompact_Icc.exists_isMinOn hn (hfl.mono (Icc_subset_Icc_left (by linarith)))
        refine ⟨f z, hx z ⟨by linarith [hz.1], hz.2.trans_lt hc2⟩, fun x hx' hlt => ?_⟩
        by_contra k
        exact absurd (hzm (⟨not_lt.1 k, hx'.2⟩ : x ∈ Icc (p + δ₁) c)) (not_le.2 hlt)
      · refine ⟨F + 1, by linarith, fun x hx' _ => ?_⟩
        by_contra k
        exact hn ⟨x, not_lt.1 k, hx'.2⟩
    have m2 : ∃ m > F, ∀ x ∈ Icc c q, f x < m → q - δ₂ < x := by
      by_cases hn : (Icc c (q - δ₂)).Nonempty
      · obtain ⟨z, hz, hzm⟩ := isCompact_Icc.exists_isMinOn hn (hfc.mono (Icc_subset_Icc (hp0.trans hc1).le (by linarith)))
        refine ⟨f z, hx z ⟨hc1.trans_le hz.1, by linarith [hz.2]⟩, fun x hx' hlt => ?_⟩
        by_contra k
        exact absurd (hzm (⟨hx'.1, not_lt.1 k⟩ : x ∈ Icc c (q - δ₂))) (not_le.2 hlt)
      · refine ⟨F + 1, by linarith, fun x hx' _ => ?_⟩
        by_contra k
        exact hn ⟨x, hx'.1, not_lt.1 k⟩
    obtain ⟨m, hm, h1⟩ := m1
    obtain ⟨m', hm', h2⟩ := m2
    exact ⟨min (min m m') (f c), lt_min (lt_min hm hm') hM, min_le_right _ _,
      fun x hx' h => h1 x hx' (h.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      fun x hx' h => h2 x hx' (h.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
  obtain ⟨u₁, n1, n2, n3, n4⟩ := near
  obtain ⟨u, hu, r, hr, r', hr', e1, e2, -, e3⟩ := key u₁ n1 n2
  have k1 := n3 r (Ioo_subset_Icc_self hr) (by rw [e1]; exact hu.2)
  have k2 := n4 r' (Ioo_subset_Icc_self hr') (by rw [e2]; exact hu.2)
  have g1 := d2 (x := r) ⟨(hp0.trans hr.1).le, (hr.2.trans hc2).le.trans hq⟩ (by rw [Real.dist_eq, abs_of_pos (by linarith [hr.1])]; linarith)
  have g2 := d4 (x := r') ⟨((hp0.trans hc1).trans hr'.1).le, hr'.2.le.trans hq⟩ (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hr'.2])]; linarith)
  have g3 := dist_triangle_left (ψ p) (ψ q) (ψ r)
  rw [e3] at g3 g1
  linarith

/-- The height is one to one in an aperture. -/
theorem aperture_inj (hv : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) (hj : contourBefore v a t < contourAfter v a t) :
    InjOn (contourHeight v a) (Icc (contourBefore v a t) (contourAfter v a t)) := by
  have hc := P142.completed_canon hv a t (by
    have : (t : ℝ≥0∞) ≤ (v.1.toNNReal : ℝ≥0∞) := by rw [ENNReal.coe_toNNReal hv.2.1.ne]; exact ht.le
    exact ENNReal.coe_le_coe.1 this)
  rw [← P142.contourBefore_eq, ← P142.contourAfter_eq] at hc
  have hne := P143.jump_ne (P143.jump_of_lt hj)
  intro x hx y hy e
  obtain ⟨r, hr, rfl⟩ := P142.exists_ratio hx.1 hx.2
  obtain ⟨r', hr', rfl⟩ := P142.exists_ratio hy.1 hy.2
  rw [hc r hr, hc r' hr'] at e
  have h1 : (r - r') * (sidePath v a t - Function.leftLim (sidePath v a) t) = 0 := by linear_combination e
  rcases mul_eq_zero.1 h1 with h | h
  · rw [sub_eq_zero.1 h]
  · exact absurd (sub_eq_zero.1 h).symm hne

/-- The places of one height on a link are countably many. -/
theorem level_countable (hv : CornerRegular v) (hP : ∀ s t, RecordLink v a s t → s = t) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h1 : r₂ ≤ contourEnd v a)
    (hx : ∀ x ∈ Icc r₁ r₂, contourHeight v a r₁ ≤ contourHeight v a x) :
    {r | r ∈ Icc r₁ r₂ ∧ contourHeight v a r = contourHeight v a r₁}.Countable := by
  set Z := {r | r ∈ Icc r₁ r₂ ∧ contourHeight v a r = contourHeight v a r₁} with hZ
  have c1 : (Z ∩ Tps v a).Subsingleton := by
    have key : ∀ r ∈ Z ∩ Tps v a, ∀ r' ∈ Z ∩ Tps v a, ¬ r < r' := fun r hr r' hr' hlt =>
      no_tip_link hv hP (h0.trans hr.1.1.1) (hr'.1.1.2.trans h1) hr.2 hr'.2 hlt (hr.1.2.trans hr'.1.2.symm) fun x hx' => by
        rw [hr.1.2]; exact hx x ⟨hr.1.1.1.trans hx'.1, hx'.2.trans hr'.1.1.2⟩
    intro r hr r' hr'
    exact le_antisymm (not_lt.1 (key r' hr' r hr)) (not_lt.1 (key r hr r' hr'))
  have c2 : (Z ∩ Iio 1).Subsingleton := by
    rintro r ⟨hr, hr1⟩ r' ⟨hr', hr1'⟩
    have e := hr.2.trans hr'.2.symm
    have p0 : 0 < sidePath v a 0 := P142.sidePath_pos hv (by simpa using hv.1)
    simp only [contourHeight, (show r ≤ 1 from le_of_lt hr1), (show r' ≤ 1 from le_of_lt hr1'), ite_true] at e
    exact mul_right_cancel₀ p0.ne' e
  have c3 : {t : ℝ≥0 | IsJump v (t, a)}.Countable := by
    refine (countable_range fun n => ((jumpEnumeration v n).getD (0, a)).1).mono fun t ht => ?_
    obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 (t, a)).1 ht
    exact ⟨n, by simp [hn]⟩
  have c4 : (⋃ t ∈ {t : ℝ≥0 | IsJump v (t, a)}, Z ∩ Ioo (contourBefore v a t) (contourAfter v a t)).Countable := by
    refine c3.biUnion fun t ht => Set.Subsingleton.countable ?_
    rintro r ⟨hr, hr1⟩ r' ⟨hr', hr1'⟩
    exact aperture_inj hv ht.2.1 (hr1.1.trans hr1.2) (Ioo_subset_Icc_self hr1) (Ioo_subset_Icc_self hr1') (hr.2.trans hr'.2.symm)
  refine (((c1.countable.union c2.countable).union c4).union (countable_singleton (contourEnd v a))).mono fun r hr => ?_
  rcases (hr.1.2.trans h1).eq_or_lt with h | h
  · exact Or.inr h
  rcases cover hv h with h | h | h
  · exact Or.inl (Or.inl (Or.inl ⟨hr, h⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hr, h⟩))
  · obtain ⟨⟨t, ht⟩, h⟩ := mem_iUnion.1 h
    exact Or.inl (Or.inr (mem_biUnion (P143.jump_of_lt (h.1.trans h.2)) ⟨hr, h⟩))

/-- **All links.** -/
theorem all_links (hv : CornerRegular v) (hP : ∀ s t, RecordLink v a s t → s = t) (hI : IntrinsicClock v) {ψ : ℝ → ℂ}
    (hψ : ContinuousOn ψ (Icc 0 (contourEnd v a))) (h0 : ψ 0 = ψ (contourEnd v a))
    (H : ∀ p ∈ Opn v a, ∀ q ∈ Opn v a, 0 < p → p < q → q < contourEnd v a → contourHeight v a p = contourHeight v a q →
      (∀ x ∈ Ioo p q, contourHeight v a p < contourHeight v a x) → ψ p = ψ q)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) (hr₂ : r₂ ≤ contourEnd v a) (e : contourHeight v a r₁ = contourHeight v a r₂)
    (hx : ∀ x ∈ Icc r₁ r₂, contourHeight v a r₁ ≤ contourHeight v a x) : ψ r₁ = ψ r₂ := by
  have hsub : Icc r₁ r₂ ⊆ Icc 0 (contourEnd v a) := Icc_subset_Icc hr₁ hr₂
  have hfc : ContinuousOn (contourHeight v a) (Icc r₁ r₂) := (P142.height_continuousOn hv).mono hsub
  set Z := {r | r ∈ Icc r₁ r₂ ∧ contourHeight v a r = contourHeight v a r₁} with hZ
  have hZc : IsCompact Z := by
    have : Z = Icc r₁ r₂ ∩ contourHeight v a ⁻¹' {contourHeight v a r₁} := rfl
    rw [this]
    exact isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hZn := level_countable hv hP hr₁ hr₂ hx
  by_contra hne
  let D : ℝ → ℝ := fun z => dist (ψ z) (ψ r₁)
  have hDc : ContinuousOn D Z := (continuous_id.dist continuous_const).comp_continuousOn ((hψ.mono hsub).mono (show Z ⊆ Icc r₁ r₂ from fun z hz => hz.1))
  have hd : 0 < D r₂ := dist_pos.2 (Ne.symm hne)
  have D1 : D r₁ = 0 := dist_self _
  obtain ⟨δ, hδ, hδn⟩ : ∃ δ ∈ Ioo 0 (D r₂), δ ∉ D '' Z := by
    by_contra k
    push Not at k
    have h1 := ((hZn.image D).mono k).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h1
    exact absurd hd (not_lt.2 h1)
  have m1 : r₁ ∈ Z := ⟨⟨le_rfl, hrr⟩, rfl⟩
  have m2 : r₂ ∈ Z := ⟨⟨hrr, le_rfl⟩, e.symm⟩
  have hK : IsCompact (Z ∩ D ⁻¹' Iic δ) := hZc.of_isClosed_subset (hDc.preimage_isClosed_of_isClosed hZc.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨z₀, hz0, hm0⟩ := hK.exists_isGreatest ⟨r₁, m1, by show D r₁ ≤ δ; rw [D1]; exact hδ.1.le⟩
  have hK' : IsCompact ((Z ∩ D ⁻¹' Ici δ) ∩ Ici z₀) :=
    (hZc.of_isClosed_subset (hDc.preimage_isClosed_of_isClosed hZc.isClosed isClosed_Ici) inter_subset_left).inter_right isClosed_Ici
  have hz2 : z₀ ≤ r₂ := hz0.1.1.2
  obtain ⟨z₁, hz1, hm1⟩ := hK'.exists_isLeast ⟨r₂, ⟨m2, hδ.2.le⟩, hz2⟩
  have d0 : D z₀ < δ := lt_of_le_of_ne hz0.2 fun k => hδn ⟨z₀, hz0.1, k⟩
  have d1 : δ < D z₁ := lt_of_le_of_ne hz1.1.2 fun k => hδn ⟨z₁, hz1.1.1, k.symm⟩
  have h01 : z₀ < z₁ := lt_of_le_of_ne hz1.2 fun k => by rw [k] at d0; linarith
  have strict : ∀ x ∈ Ioo z₀ z₁, contourHeight v a z₀ < contourHeight v a x := fun x hx' => by
    have hxI : x ∈ Icc r₁ r₂ := ⟨hz0.1.1.1.trans hx'.1.le, hx'.2.le.trans hz1.1.1.1.2⟩
    refine lt_of_le_of_ne (by rw [hz0.1.2]; exact hx x hxI) fun k => ?_
    have hxZ : x ∈ Z := ⟨hxI, k.symm.trans hz0.1.2⟩
    rcases le_total (D x) δ with h | h
    · exact absurd (hm0 ⟨hxZ, h⟩) (not_le.2 hx'.1)
    · exact absurd (hm1 ⟨⟨hxZ, h⟩, hx'.1.le⟩) (not_le.2 hx'.2)
  have := strict_links hv hP hI hψ h0 H (hr₁.trans hz0.1.1.1) h01 (hz1.1.1.1.2.trans hr₂) (hz0.1.2.trans hz1.1.1.2.symm) strict
  have h3 : D z₀ = D z₁ := congrArg (fun w => dist w (ψ r₁)) this
  linarith

end CriticalFK.P472
