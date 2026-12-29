import CriticalFK.P142Link

/-! Two presentations of the same completed graph differ by an increasing
change of parameter, which keeps all heights and labels. -/
noncomputable section
open Set
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142
open S07

variable {w w' : ℕ → ℝ} {s : ℕ → ℝ≥0} {T : ℝ≥0}

/-- `u` and `u'` are the same point of the completed graph, or of the initial arc. -/
def Same (w w' : ℕ → ℝ) (s : ℕ → ℝ≥0) (T : ℝ≥0) (u u' : ℝ) : Prop :=
  (0 ≤ u ∧ u ≤ 1 ∧ u' = u) ∨ ∃ t ≤ T, ∃ r ∈ Icc (0 : ℝ) 1,
    u = (1 - r) * B w s t + r * A w s t ∧ u' = (1 - r) * B w' s t + r * A w' s t

lemma Same.symm {u u' : ℝ} (h : Same w w' s T u u') : Same w' w s T u' u := by
  rcases h with ⟨h1, h2, rfl⟩ | ⟨t, ht, r, hr, h1, h2⟩
  · exact .inl ⟨h1, h2, rfl⟩
  · exact .inr ⟨t, ht, r, hr, h2, h1⟩

/-- Same positions of the durations. -/
structure Pair (w w' : ℕ → ℝ) (s : ℕ → ℝ≥0) : Prop where
  nn : ∀ n, 0 ≤ w n
  nn' : ∀ n, 0 ≤ w' n
  sm : Summable w
  sm' : Summable w'
  jump : ∀ t, B w s t < A w s t ↔ B w' s t < A w' s t

lemma Pair.symm (h : Pair w w' s) : Pair w' w s := ⟨h.nn', h.nn, h.sm', h.sm, fun t => (h.jump t).symm⟩

lemma one_le_B (h0 : ∀ n, 0 ≤ w n) (t : ℝ≥0) : 1 ≤ B w s t := by
  have := one_add_le_B (s := s) h0 t
  have := t.coe_nonneg
  linarith

lemma Same.lt (h : Pair w w' s) {u u' x x' : ℝ} (h1 : Same w w' s T u u') (h2 : Same w w' s T x x')
    (hux : u < x) : u' < x' := by
  rcases h1 with ⟨a1, a2, rfl⟩ | ⟨t, ht, r, hr, rfl, rfl⟩ <;>
    rcases h2 with ⟨b1, b2, rfl⟩ | ⟨q, hq, ρ, hρ, rfl, rfl⟩
  · exact hux
  · have m := ratio_mem (B_le_A (s := s) h.nn h.sm q) hρ
    have m' := ratio_mem (B_le_A (s := s) h.nn' h.sm' q) hρ
    have o := one_le_B (s := s) h.nn q
    have o' := one_le_B (s := s) h.nn' q
    rcases (o'.trans m'.1).eq_or_lt with e | e
    · rw [← e]
      rcases a2.eq_or_lt with e2 | e2
      · -- then `q = 0` and the point `x` is one
        exfalso
        have e3 : B w' s q = 1 := le_antisymm (m'.1.trans e.ge) o'
        have hq0 : q = 0 := by
          have := one_add_le_B (s := s) h.nn' q
          exact le_antisymm (NNReal.coe_le_coe.1 (by rw [e3] at this; push_cast; linarith)) zero_le
        have hj := h.jump q
        by_cases hc : B w s q < A w s q
        · have hc' := hj.1 hc
          have hρ0 : ρ = 0 := by
            have : ρ * (A w' s q - B w' s q) = 0 := by linarith [e, e3]
            exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 hc').ne'
          rw [hρ0, hq0, B_zero] at hux; linarith
        · have hc2 : A w s q = B w s q := le_antisymm (not_lt.1 hc) (B_le_A h.nn h.sm q)
          rw [hc2, hq0, B_zero] at hux; linarith
      · exact e2
    · exact a2.trans_lt e
  · have m := ratio_mem (B_le_A (s := s) h.nn h.sm t) hr
    linarith [one_le_B (s := s) h.nn t]
  · have m := ratio_mem (B_le_A (s := s) h.nn h.sm t) hr
    have m2 := ratio_mem (B_le_A (s := s) h.nn h.sm q) hρ
    have m' := ratio_mem (B_le_A (s := s) h.nn' h.sm' t) hr
    have m2' := ratio_mem (B_le_A (s := s) h.nn' h.sm' q) hρ
    rcases lt_trichotomy t q with c | rfl | c
    · linarith [A_lt_B (s := s) h.nn' h.sm' c]
    · have hc : B w s t < A w s t := by
        by_contra hc
        linarith [B_le_A (s := s) h.nn h.sm t]
      have hc' := (h.jump t).1 hc
      have hrρ : r < ρ := by
        by_contra hn
        nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) (sub_nonneg.2 hc.le)]
      nlinarith [mul_pos (sub_pos.2 hrρ) (sub_pos.2 hc')]
    · linarith [A_lt_B (s := s) h.nn h.sm c]

lemma Same.inj (h : Pair w w' s) {u x x' : ℝ} (h1 : Same w w' s T u x) (h2 : Same w w' s T u x') : x = x' := by
  rcases lt_trichotomy x x' with c | c | c
  · exact absurd (h1.symm.lt h.symm h2.symm c) (lt_irrefl _)
  · exact c
  · exact absurd (h2.symm.lt h.symm h1.symm c) (lt_irrefl _)

lemma B_le_end (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (hT : ∀ n, w n = 0 ∨ s n < T) {t : ℝ≥0} (ht : t ≤ T) :
    A w s t ≤ B w s T := by
  rcases ht.eq_or_lt with rfl | e
  · rw [A_end hT, B_end hT]
  · exact (A_lt_B h0 hs e).le

lemma exists_same (h : Pair w w' s) (hT' : ∀ n, w' n = 0 ∨ s n < T) {u : ℝ}
    (hu : u ∈ Icc 0 (B w s T)) : ∃ u' ∈ Icc 0 (B w' s T), Same w w' s T u u' := by
  rcases le_total u 1 with c | c
  · exact ⟨u, ⟨hu.1, c.trans (one_le_B h.nn' T)⟩, .inl ⟨hu.1, c, rfl⟩⟩
  · obtain ⟨t, ht, h1, h2⟩ := exists_param h.nn h.sm c hu.2
    obtain ⟨r, hr, he⟩ := exists_ratio h1 h2
    have m := ratio_mem (B_le_A (s := s) h.nn' h.sm' t) hr
    exact ⟨_, ⟨by linarith [one_le_B (s := s) h.nn' t], m.2.trans (B_le_end h.nn' h.sm' hT' ht)⟩,
      .inr ⟨t, ht, r, hr, he, rfl⟩⟩

/-- The increasing change of parameter. -/
theorem exists_orderIso (h : Pair w w' s) (hT : ∀ n, w n = 0 ∨ s n < T) (hT' : ∀ n, w' n = 0 ∨ s n < T) :
    ∃ g : Icc (0 : ℝ) (B w s T) ≃o Icc (0 : ℝ) (B w' s T), ∀ u, Same w w' s T u.val (g u).val := by
  have hx := fun u : Icc (0 : ℝ) (B w s T) => exists_same h hT' u.2
  choose g hg hg' using hx
  have hm : StrictMono fun u => (⟨g u, hg u⟩ : Icc (0 : ℝ) (B w' s T)) :=
    fun u x hux => (hg' u).lt h (hg' x) hux
  refine ⟨hm.orderIsoOfSurjective _ fun y => ?_, hg'⟩
  obtain ⟨u, hu, hs⟩ := exists_same h.symm hT y.2
  exact ⟨⟨u, hu⟩, Subtype.ext ((hg' ⟨u, hu⟩).inj h hs.symm)⟩

/-- D5.2, second half: heights and labels do not depend on the durations. -/
theorem DurationIndependence_holds : DurationIndependence := by
  intro v hv e f he hf a
  have e0 := fun n => (he.1 n).le
  have f0 := fun n => (hf.1 n).le
  have hP : Pair (W e.duration v a) (W f.duration v a) (ST v) :=
    ⟨W_nonneg e0, W_nonneg f0, W_summable e0 he.2.1, W_summable f0 hf.2.1,
      fun t => (jump_iff he.1 he.2.1 t).trans (jump_iff hf.1 hf.2.1 t).symm⟩
  obtain ⟨g, hg⟩ := exists_orderIso (T := v.1.toNNReal) hP
    (fun n => (W_time hv.2.1 n).imp_right And.right) (fun n => (W_time hv.2.1 n).imp_right And.right)
  rw [end_eq hv.2.1, end_eq hv.2.1]
  refine ⟨g, fun u => ?_, fun u hu => ?_, fun t ht u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rcases hg u with ⟨h1, h2, h3⟩ | ⟨t, ht, r, hr, h1, h2⟩
    · rw [h3, ((he.2.2 a).2.1 _ ⟨h1, h2⟩), ((hf.2.2 a).2.1 _ ⟨h1, h2⟩)]
    · rw [h1, h2, completed_of_presents hv he a t ht r hr, completed_of_presents hv hf a t ht r hr]
  · exact (hg u).inj hP (.inl ⟨u.2.1, hu, rfl⟩)
  · rw [before_eq] at hu ⊢
    exact (hg u).inj hP (.inr ⟨t, ((lt_life hv).1 ht).le, 0, by simp, by rw [hu]; ring, by ring⟩)
  · rw [after_eq e0 he.2.1 e.height] at hu
    rw [after_eq f0 hf.2.1 f.height]
    exact (hg u).inj hP (.inr ⟨t, ((lt_life hv).1 ht).le, 1, by simp, by rw [hu]; ring, by ring⟩)

end CriticalFK.P142
