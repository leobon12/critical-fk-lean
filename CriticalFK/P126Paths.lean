import CriticalFK.S06DefsLocal
import LQGMetric.Metric.CurveLength

/-! Deterministic facts on `S06.length` and `S06.weightedLength`: additivity along a path,
and comparison of two length elements which are locally proportional. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06

/-- Triangle inequality, symmetry and zero diagonal of an extended distance on `C`. -/
structure IsTri (C : Set ℂ) (D : ℂ → ℂ → ℝ≥0∞) : Prop where
  self : ∀ x ∈ C, D x x = 0
  symm : ∀ x ∈ C, ∀ y ∈ C, D x y = D y x
  tri : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, D x z ≤ D x y + D y z

theorem isTri_of_interior {C : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : InteriorMetric C D) : IsTri C D :=
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem IsTri.mono {C C' : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) (hC : C' ⊆ C) : IsTri C' D :=
  ⟨fun x hx => h.self x (hC hx), fun x hx y hy => h.symm x (hC hx) y (hC hy),
    fun x hx y hy z hz => h.tri x (hC hx) y (hC hy) z (hC hz)⟩

/-- `C` with the extended distance `D`. -/
def Sp (C : Set ℂ) (_ : ℂ → ℂ → ℝ≥0∞) : Type := C

/-- The extended pseudometric on `C`. -/
@[reducible] def IsTri.space {C : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) : PseudoEMetricSpace (Sp C D) where
  edist x y := D x.1 y.1
  edist_self x := h.self _ x.2
  edist_comm x y := h.symm _ x.2 _ y.2
  edist_triangle x y z := h.tri _ x.2 _ y.2 _ z.2

/-- The partition sums of `S06.length` give the variation. -/
theorem length_eq {C : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) (p : ℝ → ℂ) {a b : ℝ}
    (P : ℝ → Sp C D) (hP : ∀ t ∈ Icc a b, (P t).1 = p t) :
    length D p a b = @curveLength _ h.space P a b := by
  let _ := h.space
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hm : ∀ i, i ≤ n → t i ∈ Icc a b := fun i hi => ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
    have e : ∀ i ∈ Finset.range n, D (p (t i)) (p (t (i + 1))) = edist (P (t (min (i + 1) n))) (P (t (min i n))) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), ← hP _ (hm i hi.le), ← hP _ (hm (i + 1) hi)]
      exact h.symm _ (P _).2 _ (P _).2
    rw [Finset.sum_congr rfl e]
    exact eVariationOn.sum_le (f := P) (s := Icc a b) (u := fun i => t (min i n))
      (fun i j hij => ht (min_le_min_right n hij)) fun i => hm _ (min_le_right _ _)
  · rw [curveLength_eq_partitionLengthSup]
    refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    have hmono : Monotone (fun i => t (min i n)) := fun i j hij =>
      ht.monotoneOn (Set.mem_Iic.2 (min_le_right _ _)) (Set.mem_Iic.2 (min_le_right _ _)) (min_le_min_right n hij)
    refine le_trans (le_of_eq ?_) (le_iSup_of_le n <| le_iSup_of_le (fun i => t (min i n)) <| le_iSup_of_le hmono <|
      le_iSup_of_le (by simpa using h0) <| le_iSup_of_le (by simpa using hn) le_rfl)
    have hm : ∀ i, t (min i n) ∈ Icc a b := fun i =>
      ⟨by have := hmono (Nat.zero_le i); simpa [h0] using this,
        by have := ht.monotoneOn (Set.mem_Iic.2 (min_le_right i n)) (Set.mem_Iic.2 le_rfl) (min_le_right i n); simpa [hn] using this⟩
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e1 : t i = t (min i n) := by rw [min_eq_left hi.le]
    have e2 : t (i + 1) = t (min (i + 1) n) := by rw [min_eq_left (Nat.succ_le_of_lt hi)]
    rw [e1, e2]
    show D _ _ = _
    rw [hP _ (hm _), hP _ (hm _)]
    simpa only [hP _ (hm _)] using h.symm _ (P (t (min (i + 1) n))).2 _ (P (t (min i n))).2

/-- A path in `C` on `[a,b]` as a map into the space. -/
theorem exists_lift {C : Set ℂ} (D : ℂ → ℂ → ℝ≥0∞) {p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, p t ∈ C) :
    ∃ P : ℝ → Sp C D, ∀ t ∈ Icc a b, (P t).1 = p t :=
  ⟨fun t => ⟨p (projIcc a b hab t), hp _ (projIcc a b hab t).2⟩, fun t ht => by
    show p _ = p t; rw [projIcc_of_mem hab ht]⟩

theorem length_add {C : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} (h : IsTri C D) {p : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hp : ∀ t ∈ Icc a c, p t ∈ C) : length D p a b + length D p b c = length D p a c := by
  obtain ⟨P, hP⟩ := exists_lift D (hab.trans hbc) hp
  rw [length_eq h p P hP, length_eq h p P fun t ht => hP t ⟨ht.1, ht.2.trans hbc⟩,
    length_eq h p P fun t ht => hP t ⟨hab.trans ht.1, ht.2⟩]
  exact @curveLength_add _ h.space P _ _ _ hab hbc

theorem le_length (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) : D (p a) (p b) ≤ length D p a b := by
  refine le_iSup_of_le 1 <| le_iSup_of_le (fun i => if i = 0 then a else b) <| le_iSup_of_le ?_ <|
    le_iSup_of_le (by simp) <| le_iSup_of_le (by simp) (by simp)
  intro i j hij
  by_cases hi : i = 0
  · by_cases hj : j = 0 <;> simp [hi, hj, hab]
  · have hj : j ≠ 0 := by omega
    simp [hi, hj]

theorem length_nil (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (hab : b < a) : length D p a b = 0 := by
  refine le_antisymm (iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_) bot_le
  exact absurd (h0 ▸ hn ▸ ht (Nat.zero_le n)) (not_le.2 hab)

/-- Comparison of partition sums. -/
theorem length_le_mul {D D' : ℂ → ℂ → ℝ≥0∞} {p q : ℝ → ℂ} {a b : ℝ} {c : ℝ≥0∞}
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → D (p s) (p t) ≤ c * D' (q s) (q t)) :
    length D p a b ≤ c * length D' q a b := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  have hm : ∀ i, i ≤ n → t i ∈ Icc a b := fun i hi => ⟨h0 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
  calc _ ≤ ∑ i ∈ Finset.range n, c * D' (q (t i)) (q (t (i + 1))) := Finset.sum_le_sum fun i hi =>
        h _ (hm i (Finset.mem_range.1 hi).le) _ (hm (i + 1) (Finset.mem_range.1 hi)) (ht (Nat.le_succ i))
    _ = c * ∑ i ∈ Finset.range n, D' (q (t i)) (q (t (i + 1))) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le h0 <| le_iSup_of_le hn le_rfl

theorem length_congr {D D' : ℂ → ℂ → ℝ≥0∞} {p q : ℝ → ℂ} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → D (p s) (p t) = D' (q s) (q t)) : length D p a b = length D' q a b := by
  refine le_antisymm ?_ ?_
  · simpa using length_le_mul (c := 1) fun s hs t ht hst => by rw [one_mul, h s hs t ht hst]
  · simpa using length_le_mul (c := 1) fun s hs t ht hst => by rw [one_mul, h s hs t ht hst]

/-- Affine change of the time. -/
theorem length_affine (D : ℂ → ℂ → ℝ≥0∞) (p : ℝ → ℂ) {a b : ℝ} (hab : a < b) :
    length D (fun s => p (a + s * (b - a))) 0 1 = length D p a b := by
  have hd : 0 < b - a := sub_pos.2 hab
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    refine le_iSup_of_le n <| le_iSup_of_le (fun i => a + t i * (b - a)) <| le_iSup_of_le (fun i j hij => ?_) <|
      le_iSup_of_le (by simp [h0]) <| le_iSup_of_le (by simp [hn]) le_rfl
    have := ht hij
    show a + t i * (b - a) ≤ a + t j * (b - a)
    gcongr
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
    refine le_trans (le_of_eq ?_) (le_iSup_of_le n <| le_iSup_of_le (fun i => (t i - a) / (b - a)) <| le_iSup_of_le (fun i j hij => ?_) <|
      le_iSup_of_le (by simp [h0]) <| le_iSup_of_le (by simp only [hn]; exact div_self hd.ne') le_rfl)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have e : ∀ j, a + (t j - a) / (b - a) * (b - a) = t j := fun j => by field_simp; ring
      simp only [e]
    · have := ht hij
      show (t i - a) / (b - a) ≤ (t j - a) / (b - a)
      gcongr

end CriticalFK.P126
