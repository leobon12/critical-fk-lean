import CriticalFK.P466Match

/-!
# A countable form of `Continues`

`Ev`: the clauses of `Continues` with a given factor, read at rational times; the tours are read by the rational intervals inside them. `Ev` is
implied by `Continues` when the tours are disjoint, and implies it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal Classical
namespace CriticalFK.P466
open S44 S07 S05
open P110 (Mo Mi)

/-- The interval `[u, v]` is inside a tour. -/
def Spn (g : Geometry) (u v : ℝ≥0) : Prop := ∃ j a b, g.excursion j = some (a, b) ∧ a < u ∧ v < b

/-- Two tours which overlap are the same. -/
def Dis (g : Geometry) : Prop := ∀ j a b j' a' b' t, g.excursion j = some (a, b) → g.excursion j' = some (a', b') → t ∈ Ioo a b → t ∈ Ioo a' b' →
  a = a' ∧ b = b'

theorem Sam.dis {c : ℝ} {x y : ℂ} {J : Fld dWin} {g : Geometry} (S : Sam c x y J g) : Dis g := by
  intro j a b j' a' b' t h h' ht ht'
  have k1 := (S.walk.fiber (a := a) (b := b) (t := t) ⟨j, h⟩).2 (Ioo_subset_Icc_self ht)
  have k2 := (S.walk.fiber (a := a') (b := b') (t := t) ⟨j', h'⟩).2 (Ioo_subset_Icc_self ht')
  exact S.walk.same ⟨j, h⟩ ⟨j', h'⟩ (k1.symm.trans k2)

theorem cov_of {g : Geometry} (hd : Dis g) {u v : ℝ≥0} (huv : u ≤ v) (h : ∀ r ∈ Icc u v, InTour g r) : Spn g u v := by
  obtain ⟨j, a, b, hj, hu⟩ := h u ⟨le_rfl, huv⟩
  refine ⟨j, a, b, hj, hu.1, not_le.1 fun hb => ?_⟩
  obtain ⟨j', a', b', hj', hb'⟩ := h b ⟨hu.2.le, hb⟩
  obtain ⟨r, h1, h2⟩ := exists_between (max_lt (hu.1.trans hu.2) hb'.1)
  have e := hd j a b j' a' b' r hj hj' ⟨(le_max_left _ _).trans_lt h1, h2⟩ ⟨(le_max_right _ _).trans_lt h1, h2.trans hb'.2⟩
  exact hb'.2.ne e.2

theorem Spn.tour {g : Geometry} {u v r : ℝ≥0} (h : Spn g u v) (hr : r ∈ Icc u v) : InTour g r := by
  obtain ⟨j, a, b, hj, h1, h2⟩ := h
  exact ⟨j, a, b, hj, h1.trans_le hr.1, hr.2.trans_lt h2⟩

theorem time_of (q : ℚ) : ∃ n, rationalTime n = Real.toNNReal q := ⟨Encodable.encode q, by unfold rationalTime; rw [Encodable.encodek]; rfl⟩

/-- Rational times on both sides. -/
theorem exists_sides {s : ℝ≥0} {O : Set ℝ≥0} (hO : O ∈ 𝓝 s) : ∃ n m, rationalTime n ≤ s ∧ s ≤ rationalTime m ∧ rationalTime n ∈ O ∧ rationalTime m ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (s : ℝ) - ε < s by linarith)
  obtain ⟨r, h3, h4⟩ := exists_rat_btwn (show (s : ℝ) < s + ε by linarith)
  obtain ⟨n, hn⟩ := time_of q
  obtain ⟨m, hm⟩ := time_of r
  have hs : (0 : ℝ) ≤ s := s.2
  have e2 : ((r : ℝ).toNNReal : ℝ) = r := Real.coe_toNNReal _ (by linarith)
  have e1 : ((q : ℝ).toNNReal : ℝ) ≤ s ∧ s - ε < ((q : ℝ).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal']; exact ⟨max_le h2.le hs, h1.trans_le (le_max_left _ _)⟩
  refine ⟨n, m, ?_, ?_, hb ?_, hb ?_⟩
  · rw [hn]; exact NNReal.coe_le_coe.1 e1.1
  · rw [hm]; exact NNReal.coe_le_coe.1 (by rw [e2]; exact h3.le)
  · rw [Metric.mem_ball, NNReal.dist_eq, hn, abs_lt]; constructor <;> linarith [e1.1, e1.2]
  · rw [Metric.mem_ball, NNReal.dist_eq, hm, e2, abs_lt]; constructor <;> linarith

/-- The countable form. -/
def Ev (x y : ℂ) (g : Geometry) (t : ℝ≥0) (f : ℂ → ℂ) (p q : ℂ) (g' : Geometry) (α : ℝ≥0) : Prop :=
  0 < α ∧ (∀ n, parentTrace (geometricMarks x y) g (t + rationalTime n) = f (parentTrace (geometricMarks p q) g' (α * rationalTime n))) ∧
    ∀ n m, rationalTime n ≤ rationalTime m →
      (Spn g (t + rationalTime n) (t + rationalTime m) ↔ Spn g' (α * rationalTime n) (α * rationalTime m))

theorem ev_of {x y p q : ℂ} {g g' : Geometry} {t : ℝ≥0} {f : ℂ → ℂ} {α : ℝ≥0} (hα : 0 < α) (hd : Dis g) (hd' : Dis g')
    (h1 : ∀ s, parentTrace (geometricMarks x y) g (t + s) = f (parentTrace (geometricMarks p q) g' (α * s)))
    (h2 : ∀ s, InTour g (t + s) ↔ InTour g' (α * s)) : Ev x y g t f p q g' α := by
  refine ⟨hα, fun n => h1 _, fun n m hnm => ⟨fun h => cov_of hd' (by gcongr) fun r hr => ?_, fun h => cov_of hd (by gcongr) fun r hr => ?_⟩⟩
  · have e : α * (r / α) = r := mul_div_cancel₀ _ hα.ne'
    rw [← e] at hr ⊢
    exact (h2 _).1 (h.tour ⟨by gcongr; exact le_of_mul_le_mul_left hr.1 hα, by gcongr; exact le_of_mul_le_mul_left hr.2 hα⟩)
  · obtain ⟨s, rfl⟩ := exists_add_of_le (le_self_add.trans hr.1)
    exact (h2 _).2 (h.tour ⟨by gcongr; exact le_of_add_le_add_left hr.1, by gcongr; exact le_of_add_le_add_left hr.2⟩)

theorem Ev.all {x y p q : ℂ} {g g' : Geometry} {t : ℝ≥0} {f : ℂ → ℂ} {α : ℝ≥0} (h : Ev x y g t f p q g' α)
    (c1 : Continuous (parentTrace (geometricMarks x y) g)) (c2 : Continuous fun s => f (parentTrace (geometricMarks p q) g' s)) :
    (∀ s, parentTrace (geometricMarks x y) g (t + s) = f (parentTrace (geometricMarks p q) g' (α * s))) ∧
      ∀ s, InTour g (t + s) ↔ InTour g' (α * s) := by
  obtain ⟨hα, h1, h2⟩ := h
  have cm : Continuous fun s : ℝ≥0 => α * s := continuous_const.mul continuous_id
  have ca : Continuous fun s : ℝ≥0 => t + s := continuous_const.add continuous_id
  refine ⟨fun s => congrFun (P105.rational_dense.equalizer (c1.comp ca) (c2.comp cm) (funext h1)) s, fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨j, a, b, hj, hI⟩
    obtain ⟨n, m, k1, k2, k3, k4⟩ := exists_sides (ca.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hI))
    exact ((h2 n m (k1.trans k2)).1 ⟨j, a, b, hj, k3.1, k4.2⟩).tour ⟨by gcongr, by gcongr⟩
  · rintro ⟨j, a, b, hj, hI⟩
    obtain ⟨n, m, k1, k2, k3, k4⟩ := exists_sides (cm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hI))
    exact ((h2 n m (k1.trans k2)).2 ⟨j, a, b, hj, k3.1, k4.2⟩).tour ⟨by gcongr, by gcongr⟩

end CriticalFK.P466
