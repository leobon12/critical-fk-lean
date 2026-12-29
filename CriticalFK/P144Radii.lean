import CriticalFK.S07DefsTopology
import CriticalFK.P142Canonical

/-! Small disjoint tangent disks at an arbitrary countable set of jump times.
The radii have explicit geometric bounds, independent of the contour polarity. -/

noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P144
open S07

theorem finite_positive_bound {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) : ∃ r > 0, ∀ i ∈ s, r < b i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr, hs⟩ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hi' := hb i (Finset.mem_insert_self _ _)
    refine ⟨min r (b i / 2), lt_min hr (by linarith), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hs j hj)

theorem jump_same_time {v : CornerPath} (hv : CornerRegular v)
    {j k : ℝ≥0 × Side} (hj : IsJump v j) (hk : IsJump v k)
    (ht : j.1 = k.1) : j = k := by
  apply Prod.ext ht
  by_contra ha
  obtain ⟨t, a⟩ := j
  obtain ⟨s, b⟩ := k
  dsimp at ht ha
  subst s
  rcases hv.2.2.2.2.2.2 t with h | h <;> cases a <;> cases b <;>
    simp_all [IsJump]

theorem diameter_injective {v : CornerPath} (hv : CornerRegular v) :
    Function.Injective (diameterPoint v) := by
  intro s t he
  have hT : v.1.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hv.1.ne', hv.2.1.ne⟩
  have he' := congrArg Complex.re he
  simp only [diameterPoint, Complex.ofReal_re] at he'
  have hx : (s : ℝ) = t := by
    have hd : 2 * (s : ℝ) / v.1.toReal = 2 * (t : ℝ) / v.1.toReal := by linarith
    have hm := (div_left_inj' hT).mp hd
    linarith
  exact NNReal.coe_injective hx

theorem diameter_inside {v : CornerPath} (hv : CornerRegular v)
    {t : ℝ≥0} (ht : 0 < t) (hT : (t : ℝ≥0∞) < v.1) :
    |(diameterPoint v t).re| < 1 := by
  have hTv : 0 < v.1.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  have ht' : (t : ℝ) < v.1.toReal := by
    exact_mod_cast (P142.lt_life hv).mp hT
  have ht0 : (0 : ℝ) < t := ht
  simp only [diameterPoint, Complex.ofReal_re, abs_lt]
  constructor
  · have : 0 < 2 * (t : ℝ) / v.1.toReal := by positivity
    linarith
  · have : 2 * (t : ℝ) / v.1.toReal < 2 := (div_lt_iff₀ hTv).mpr (by linarith)
    linarith

theorem enumeration_times_ne {v : CornerPath} (hv : CornerRegular v)
    {n m : ℕ} {j k : ℝ≥0 × Side} (hn : jumpEnumeration v n = some j)
    (hm : jumpEnumeration v m = some k) (hne : n ≠ m) : j.1 ≠ k.1 := by
  intro he
  have hj := (P142.isJumpEnumeration.2 v).1 j |>.mpr ⟨n, hn⟩
  have hk := (P142.isJumpEnumeration.2 v).1 k |>.mpr ⟨m, hm⟩
  have h := jump_same_time hv hj hk he
  subst k
  exact hne ((P142.isJumpEnumeration.2 v).2 n m j hn hm)

/-- The pairwise bound is only imposed against earlier occupied slots. -/
def RadiusBounds (v : CornerPath) (r : ℕ → ℝ) : Prop :=
  ∀ n j, jumpEnumeration v n = some j →
    0 < r n ∧ r n < (1 / 2 : ℝ) ^ n ∧
    |(diameterPoint v j.1).re| + 2 * r n < 1 ∧
    ∀ m k, m < n → jumpEnumeration v m = some k →
      8 * r n < ((diameterPoint v j.1).re - (diameterPoint v k.1).re) ^ 2

theorem exists_radii {v : CornerPath} (hv : CornerRegular v) :
    ∃ r : ℕ → ℝ, RadiusBounds v r := by
  have heach : ∀ n, ∃ r : ℝ, ∀ j, jumpEnumeration v n = some j →
      0 < r ∧ r < (1 / 2 : ℝ) ^ n ∧ |(diameterPoint v j.1).re| + 2 * r < 1 ∧
      ∀ m k, m < n → jumpEnumeration v m = some k →
        8 * r < ((diameterPoint v j.1).re - (diameterPoint v k.1).re) ^ 2 := by
    intro n
    cases he : jumpEnumeration v n with
    | none => exact ⟨0, by simp⟩
    | some j =>
      have hj := (P142.isJumpEnumeration.2 v).1 j |>.mpr ⟨n, he⟩
      have hd := diameter_inside hv hj.1 hj.2.1
      let b : ℕ → ℝ := fun m => match jumpEnumeration v m with
        | none => 1
        | some k => ((diameterPoint v j.1).re - (diameterPoint v k.1).re) ^ 2 / 8
      have hb : ∀ m ∈ Finset.range n, 0 < b m := by
        intro m hm
        cases he' : jumpEnumeration v m with
        | none => simp [b, he']
        | some k =>
          have hne := enumeration_times_ne hv he he' (ne_of_gt (Finset.mem_range.mp hm))
          have hneq : (diameterPoint v j.1).re ≠ (diameterPoint v k.1).re := by
            intro h
            apply hne (diameter_injective hv ?_)
            apply Complex.ext h
            simp [diameterPoint]
          dsimp [b]
          rw [he']
          exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)) (by norm_num)
      obtain ⟨r, hr, hb'⟩ := finite_positive_bound (Finset.range n) b hb
      let q := min r (min ((1 / 2 : ℝ) ^ n / 2) ((1 - |(diameterPoint v j.1).re|) / 4))
      refine ⟨q, ?_⟩
      intro k hk
      have : k = j := Option.some.inj hk.symm
      subst k
      have hq0 : 0 < q := lt_min hr (lt_min (by positivity) (by linarith))
      have hq1 : q ≤ (1 / 2 : ℝ) ^ n / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hq2 : q ≤ (1 - |(diameterPoint v j.1).re|) / 4 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hpow : 0 < (1 / 2 : ℝ) ^ n := by positivity
      refine ⟨hq0, by linarith, by linarith, ?_⟩
      intro m k hm hk
      have hb'' : q < b m := (min_le_left r _).trans_lt (hb' m (Finset.mem_range.mpr hm))
      simp only [b, hk] at hb''
      linarith
  choose r hr using heach
  exact ⟨r, hr⟩

end CriticalFK.P144
