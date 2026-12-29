import CriticalFK.P574Selection
import CriticalFK.I01StatementsMainTangents

/-! The positive half of the main record is the same at two neighbouring scales. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574 S20

/-- The clauses of the core statement for one record. -/
def CoreFacts (w : TangentRecord) : Prop :=
  (SingularCore w ∨ FiniteCore w) ∧ (FiniteCore w → w.Coherent ∧
    (∀ j b a, w.offsets j b a ≠ ⊤ ∧ w.offsets j b a ≠ ⊥) ∧ ∀ b, TangentDip w b ∨ TangentPositive w b)

lemma index_facts {t : ℝ} (ht : 0 < t) : windowInner (⌈t⌉₊ + ⌈1/t⌉₊ + 1) < t ∧
    t < windowOuter (⌈t⌉₊ + ⌈1/t⌉₊ + 1) := by
  have h1 := Nat.le_ceil t
  have h2 := Nat.le_ceil (1/t)
  constructor
  · unfold windowInner
    rw [div_lt_comm₀ (by positivity) ht]
    push_cast
    have : (0:ℝ) ≤ ⌈t⌉₊ := by positivity
    linarith
  · unfold windowOuter
    push_cast
    have : (0:ℝ) ≤ ⌈1/t⌉₊ := by positivity
    linarith

lemma tangentAt_eq {w : TangentRecord} (ho : ∀ j b a, w.offsets j b a ≠ ⊤ ∧ w.offsets j b a ≠ ⊥)
    (b : S21.Bit) (t : ℝ) : tangentAt w b false t =
      ((tangentValue w (⌈t⌉₊ + ⌈1/t⌉₊ + 1) b false
        (Real.toNNReal (t - windowInner (⌈t⌉₊ + ⌈1/t⌉₊ + 1))) : ℝ) : EReal) := by
  unfold tangentAt tangentValue
  rw [EReal.coe_add, EReal.coe_toReal (ho _ _ _).1 (ho _ _ _).2]

lemma dip_tangentAt {w : TangentRecord} (hc : w.Coherent)
    (ho : ∀ j b a, w.offsets j b a ≠ ⊤ ∧ w.offsets j b a ≠ ⊥) (b : S21.Bit) :
    TangentDip w b ↔ ∃ t : ℚ, 0 < t ∧ tangentAt w b false t < 0 := by
  constructor
  · intro h
    obtain ⟨j,q,h0,h1,h2⟩ := (dip_iff w b).mp h
    refine ⟨q + 1/(j+1),by positivity,?_⟩
    have hin : (((q + 1/(j+1) : ℚ)) : ℝ) = ((q : ℝ≥0) : ℝ) + windowInner j := by
      have hq : (((q : ℚ≥0) : ℚ) : ℝ) = ((q : ℝ≥0) : ℝ) := by norm_cast
      unfold windowInner; push_cast; rw [← hq]; push_cast; ring
    set t : ℝ := (((q + 1/(j+1) : ℚ)) : ℝ) with ht
    have h0' : (0:ℝ) < ((q : ℝ≥0) : ℝ) := by exact_mod_cast h0
    have hi : 0 < windowInner j := by unfold windowInner; positivity
    have ht0 : 0 < t := by rw [hin]; positivity
    obtain ⟨h3,h4⟩ := index_facts ht0
    rw [tangentAt_eq ho, ← hc.2 j _ b false t (by linarith) (by unfold winLen at h1; linarith) h3 h4,
      hin, add_sub_cancel_right, Real.toNNReal_coe, value_right]
    exact_mod_cast h2
  · rintro ⟨t,h0,h1⟩
    have ht0 : (0:ℝ) < t := by exact_mod_cast h0
    obtain ⟨h3,h4⟩ := index_facts ht0
    rw [tangentAt_eq ho] at h1
    refine ⟨⌈(t:ℝ)⌉₊ + ⌈1/(t:ℝ)⌉₊ + 1,
      Real.toNNReal ((t:ℝ) - windowInner (⌈(t:ℝ)⌉₊ + ⌈1/(t:ℝ)⌉₊ + 1)),false,
      Real.toNNReal_pos.mpr (sub_pos.mpr h3),?_,EReal.coe_neg'.mp h1⟩
    rw [Real.coe_toNNReal _ (sub_pos.mpr h3).le]
    linarith

lemma not_dip_positive {w : TangentRecord} {b : S21.Bit} (h : TangentPositive w b) :
    ¬ TangentDip w b := by
  rintro ⟨j,t,left,h0,h1,h2⟩
  have h0' : (0:ℝ) < t := by exact_mod_cast h0
  obtain ⟨ε,h3,h4⟩ := h j (t/2) ((t + (windowOuter j - windowInner j))/2) (by linarith)
    (by linarith) (by linarith)
  have := h4 t (by linarith) (by linarith) left
  linarith

lemma half_spec {w : TangentRecord} (h : ExactlyOnePositive w) :
    TangentPositive w (positiveHalf w) ∧ ∀ b', b' ≠ positiveHalf w → TangentDip w b' := by
  unfold positiveHalf
  rw [dite_eq_left h.2]
  exact h.2.choose_spec

theorem half_dilate {R : ℕ} (hR : 0 < R) {w w' : TangentRecord} (h0 : CoreFacts w)
    (h1 : CoreFacts w')
    (hosc : ∀ j, w'.oscillation j = (R : ℝ≥0∞) * w.oscillation (R*(j+1)-1))
    (hval : ∀ (t : ℚ) (b : S21.Bit), 0 < t →
      tangentAt w' b false t = (R : EReal) * tangentAt w b false ((t:ℝ)/R)) :
    (ExactlyOnePositive w' ↔ ExactlyOnePositive w) ∧
      (ExactlyOnePositive w → positiveHalf w' = positiveHalf w) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hfin : FiniteCore w' ↔ FiniteCore w := by
    constructor
    · intro h
      refine h0.1.resolve_left fun hs => ?_
      have h2 := h.1 0
      rw [hosc, hs, ENNReal.mul_top (by exact_mod_cast hR.ne')] at h2
      exact lt_irrefl _ h2
    · intro h
      refine h1.1.resolve_left fun hs => ?_
      have h2 := hosc 0
      rw [hs] at h2
      exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top R) (h.1 _)).ne h2.symm
  have hkey : FiniteCore w → (∀ b, TangentDip w' b ↔ TangentDip w b) ∧
      ∀ b, TangentPositive w' b ↔ TangentPositive w b := by
    intro hw
    obtain ⟨hc,ho,ha⟩ := h0.2 hw
    obtain ⟨hc',ho',ha'⟩ := h1.2 (hfin.mpr hw)
    have hd : ∀ b, TangentDip w' b ↔ TangentDip w b := by
      intro b
      have hsign : ∀ t : ℝ, (R : EReal) * tangentAt w b false t < 0 ↔ tangentAt w b false t < 0 := by
        intro t
        rw [tangentAt_eq ho, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul]
        rw [← EReal.coe_zero, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
        constructor
        · intro h; by_contra h2; have := mul_nonneg hR0.le (not_lt.mp h2); linarith
        · exact mul_neg_of_pos_of_neg hR0
      rw [dip_tangentAt hc' ho', dip_tangentAt hc ho]
      constructor
      · rintro ⟨t,ht,h⟩
        rw [hval t b ht, hsign] at h
        exact ⟨t/R,by positivity,by push_cast; exact h⟩
      · rintro ⟨t,ht,h⟩
        refine ⟨t*R,by positivity,?_⟩
        rw [hval _ b (by positivity), hsign]
        push_cast
        rwa [mul_div_cancel_right₀ _ hR0.ne']
    refine ⟨hd,fun b => ⟨fun h => ?_,fun h => ?_⟩⟩
    · exact (ha b).resolve_left fun h2 => not_dip_positive h ((hd b).mpr h2)
    · exact (ha' b).resolve_left fun h2 => not_dip_positive h ((hd b).mp h2)
  have hiff : ExactlyOnePositive w' ↔ ExactlyOnePositive w := by
    unfold ExactlyOnePositive
    rw [hfin]
    refine and_congr_right fun hw => ?_
    obtain ⟨hd,hp⟩ := hkey hw
    simp only [hd, hp]
  refine ⟨hiff,fun h => ?_⟩
  obtain ⟨hd,hp⟩ := hkey h.1
  by_contra hne
  exact not_dip_positive ((hp _).mp (half_spec (hiff.mpr h)).1) ((half_spec h).2 _ hne)

end CriticalFK.P576
