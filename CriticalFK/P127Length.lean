import CriticalFK.S06DefsCertificates

/-! P127, deterministic part 1: first and last hitting times, lower bounds for lengths by disjoint
time intervals, and the cost of crossing a round annulus. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P127
open CriticalFK.S06

/-- The infimum of `D` between the circles of radius `r` and `2r` around `w`. -/
def cross (D : ℂ → ℂ → ℝ≥0∞) (w : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ x ∈ Metric.sphere w r, ⨅ y ∈ Metric.sphere w (2 * r), D x y

theorem cross_le {D : ℂ → ℂ → ℝ≥0∞} {w x y : ℂ} {r : ℝ} (hx : dist x w = r) (hy : dist y w = 2 * r) :
    cross D w r ≤ D x y :=
  (iInf₂_le x hx).trans (iInf₂_le y hy)

/-- A traverse from `a` to `b`. -/
theorem traverse_up {f : ℝ → ℝ} (hf : Continuous f) {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b)
    (h0 : f s ≤ a) (h1 : b ≤ f t) :
    ∃ t0 t1, s ≤ t0 ∧ t0 ≤ t1 ∧ t1 ≤ t ∧ f t0 = a ∧ f t1 = b ∧ ∀ u ∈ Icc t0 t1, f u ∈ Icc a b := by
  have cA : IsCompact (Icc s t ∩ f ⁻¹' Iic a) := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨t0, ⟨⟨h2, h3⟩, h4⟩, hm⟩ := cA.exists_isGreatest ⟨s, ⟨le_rfl, hst⟩, h0⟩
  have e0 : f t0 = a := by
    obtain ⟨u, hu, hua⟩ := intermediate_value_Icc h3 hf.continuousOn ⟨h4, hab.trans h1⟩
    have : u ≤ t0 := hm ⟨⟨h2.trans hu.1, hu.2⟩, hua.le⟩
    rw [← le_antisymm this hu.1, hua]
  have cB : IsCompact (Icc t0 t ∩ f ⁻¹' Ici b) := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
  obtain ⟨t1, ⟨⟨h5, h6⟩, h7⟩, hl⟩ := cB.exists_isLeast ⟨t, ⟨h3, le_rfl⟩, h1⟩
  have e1 : f t1 = b := by
    obtain ⟨u, hu, hub⟩ := intermediate_value_Icc h5 hf.continuousOn ⟨e0.le.trans hab, h7⟩
    have : t1 ≤ u := hl ⟨⟨hu.1, hu.2.trans h6⟩, hub.ge⟩
    rw [le_antisymm this hu.2, hub]
  refine ⟨t0, t1, h2, h5, h6, e0, e1, fun u hu => ⟨?_, ?_⟩⟩
  · by_contra h
    have : u ≤ t0 := hm ⟨⟨h2.trans hu.1, hu.2.trans h6⟩, (not_le.1 h).le⟩
    rw [le_antisymm this hu.1, e0] at h
    exact h le_rfl
  · by_contra h
    have : t1 ≤ u := hl ⟨⟨hu.1, hu.2.trans h6⟩, (not_le.1 h).le⟩
    rw [le_antisymm hu.2 this, e1] at h
    exact h le_rfl

/-- A traverse from `b` down to `a`. -/
theorem traverse_down {f : ℝ → ℝ} (hf : Continuous f) {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b)
    (h0 : b ≤ f s) (h1 : f t ≤ a) :
    ∃ t0 t1, s ≤ t0 ∧ t0 ≤ t1 ∧ t1 ≤ t ∧ f t0 = b ∧ f t1 = a ∧ ∀ u ∈ Icc t0 t1, f u ∈ Icc a b := by
  obtain ⟨t0, t1, a1, a2, a3, a4, a5, a6⟩ := traverse_up (f := fun u => -f u) hf.neg hst
    (neg_le_neg hab) (neg_le_neg h0) (neg_le_neg h1)
  exact ⟨t0, t1, a1, a2, a3, neg_injective a4, neg_injective a5,
    fun u hu => ⟨neg_le_neg_iff.1 (a6 u hu).2, neg_le_neg_iff.1 (a6 u hu).1⟩⟩

theorem sum_le_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (n : ℕ) (t : ℕ → ℝ) (h : Monotone t)
    (h0 : t 0 = a) (h1 : t n = b) : ∑ i ∈ Finset.range n, D (p (t i)) (p (t (i + 1))) ≤ length D p a b :=
  le_iSup₂_of_le n t (le_iSup₂_of_le h h0 (le_iSup_of_le h1 le_rfl))

/-- One more piece at the end. -/
theorem length_add_le (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a s t b : ℝ} (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) :
    length D p a s + D (p s) (p t) ≤ length D p a b := by
  have key : ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = a → τ n = s →
      ∑ i ∈ Finset.range n, D (p (τ i)) (p (τ (i + 1))) + D (p s) (p t) ≤ length D p a b := by
    intro n τ hτ h0 hn
    let σ : ℕ → ℝ := fun i => if i ≤ n then τ i else if i = n + 1 then t else b
    have hσ : Monotone σ := by
      refine monotone_nat_of_le_succ fun i => ?_
      simp only [σ]
      split_ifs with c1 c2 c3 c4 c5 c6 c7 <;> try omega
      · exact hτ (Nat.le_succ i)
      · have : i = n := by omega
        subst this; exact hn.le.trans h2
      · first | exact h3 | exact le_rfl
    refine le_trans ?_ (sum_le_length D p (n + 2) σ hσ (by simp [σ, h0]) (by simp [σ]))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine le_trans (le_of_eq ?_) le_self_add
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      simp [σ, this.le, Nat.succ_le_of_lt this]
    · simp [σ, hn]
  by_cases hc : D (p s) (p t) = ⊤
  · have := key 1 (fun i => if i = 0 then a else s) (monotone_nat_of_le_succ fun i => by
      by_cases hi : i = 0 <;> simp [hi, h1]) (by simp) (by simp)
    rw [hc, add_top, top_le_iff] at this
    rw [this]; exact le_top
  · have hcL : D (p s) (p t) ≤ length D p a b := by
      have := key 1 (fun i => if i = 0 then a else s) (monotone_nat_of_le_succ fun i => by
        by_cases hi : i = 0 <;> simp [hi, h1]) (by simp) (by simp)
      exact le_add_self.trans this
    refine le_trans (add_le_add_left (?_ : _ ≤ length D p a b - D (p s) (p t)) _) (tsub_add_cancel_of_le hcL).le
    refine iSup₂_le fun n τ => iSup₂_le fun hτ h0 => iSup_le fun hn => ?_
    exact ENNReal.le_sub_of_add_le_right hc (key n τ hτ h0 hn)

theorem two_le_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a s t b : ℝ} (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) :
    D (p s) (p t) ≤ length D p a b := le_add_self.trans (length_add_le D p h1 h2 h3)

/-- Disjoint time intervals add up. -/
theorem sum_intervals {ι : Type*} (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) (s t : ι → ℝ) {a : ℝ} (F : Finset ι) :
    ∀ b : ℝ, (∀ i ∈ F, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ b) →
    (∀ i ∈ F, ∀ j ∈ F, i ≠ j → t i < s j ∨ t j < s i) →
    ∑ i ∈ F, D (p (s i)) (p (t i)) ≤ length D p a b := by
  classical
  induction' hn : F.card with n ih generalizing F
  · intro b _ _
    rw [Finset.card_eq_zero.1 hn]; simp
  · intro b h1 h2
    have hne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hmax⟩ := F.exists_max_image s hne
    rw [← Finset.sum_erase_add _ _ hm]
    refine le_trans (add_le_add_left ?_ _) (length_add_le D p (h1 m hm).1 (h1 m hm).2.1 (h1 m hm).2.2)
    refine ih (F.erase m) (by rw [Finset.card_erase_of_mem hm]; omega) (s m) (fun i hi => ?_)
      fun i hi j hj => h2 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    have hiF := Finset.mem_of_mem_erase hi
    refine ⟨(h1 i hiF).1, (h1 i hiF).2.1, ?_⟩
    rcases h2 i hiF m hm (Finset.ne_of_mem_erase hi) with h | h
    · exact h.le
    · exact absurd ((h1 m hm).2.1.trans_lt h) (not_lt.2 (hmax i hiF))

/-- A path which visits the small ball and has an end point off the large ball crosses the annulus. -/
theorem exists_crossing {D : ℂ → ℂ → ℝ≥0∞} {p : ℝ → ℂ} (hp : Continuous p) {t0 t1 τ : ℝ}
    (hD : ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, D (p s) (p t) = D (p t) (p s))
    (hτ : τ ∈ Icc t0 t1) {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : dist (p τ) w ≤ r)
    (he : 2 * r ≤ dist (p t0) w ∨ 2 * r ≤ dist (p t1) w) :
    ∃ s t, t0 ≤ s ∧ s ≤ t ∧ t ≤ t1 ∧ (∀ u ∈ Icc s t, dist (p u) w ≤ 2 * r) ∧
      cross D w r ≤ D (p s) (p t) := by
  have hf : Continuous fun u => dist (p u) w := hp.dist continuous_const
  rcases he with he | he
  · obtain ⟨s, t, a1, a2, a3, a4, a5, a6⟩ := traverse_down hf hτ.1 (by linarith : r ≤ 2 * r) he h
    refine ⟨s, t, a1, a2, a3.trans hτ.2, fun u hu => (a6 u hu).2, ?_⟩
    rw [hD s ⟨a1, a2.trans (a3.trans hτ.2)⟩ t ⟨a1.trans a2, a3.trans hτ.2⟩]
    exact cross_le a5 a4
  · obtain ⟨s, t, a1, a2, a3, a4, a5, a6⟩ := traverse_up hf hτ.2 (by linarith : r ≤ 2 * r) h he
    exact ⟨s, t, hτ.1.trans a1, a2, a3, fun u hu => (a6 u hu).2, cross_le a4 a5⟩

end CriticalFK.P127
