import CriticalFK.P488Ends
import CriticalFK.P488Jumps

/-! P488: one path: all large pieces belong to large jumps, if there are no thick rings early and no large pieces late. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

def ep (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)
lemma ep_pos (l : ℕ) : 0 < ep l := by unfold ep; positivity
def tm (a b : ℕ) : ℝ≥0 := (a : ℝ≥0) / (b + 1)
lemma tm_lt (a b : ℕ) : tm a b < tm (a + 1) b := by
  unfold tm; push_cast; gcongr; simp

/-- There is a thick ring in the first `N` steps. -/
def Thicks (K N : ℕ) (q : Word) : Prop := ∃ i < N, ∃ x, q.2[i]? = some x ∧ BadRing K x

/-- The limit path is quiet from the time `tm a b` on. -/
def Quiet (l a b : ℕ) (v : S07.CornerPath) : Prop :=
  (tm (a + 1) b : ℝ≥0∞) < v.1 ∧ Rest (ep l / 2) (tm a b) v

/-- There is a large piece after the time `tm (a+1) b`. -/
def Lates (l a b k : ℕ) (q : Word) : Prop :=
  ∃ i p : ℕ, (childPerimeters q.1 q.2)[i]? = some p ∧ (tm (a + 1) b : ℝ) < stepTime k i ∧ 2 * (ep l * k) ≤ p

lemma exists_quiet {v : S07.CornerPath} (hv : Ends v) (l : ℕ) : ∃ a b, Quiet l a b v := by
  obtain ⟨h, h1, h2⟩ := exists_rest hv (half_pos (ep_pos l))
  obtain ⟨H, h3, h4, -⟩ := exists_right h1 univ_mem
  set H := P142.D H
  have h5 : (0 : ℝ) < H - h := sub_pos.2 (by exact_mod_cast h3)
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt (half_pos h5)
  have hb0 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  refine ⟨⌈h * (b + 1)⌉₊, b, lt_trans ?_ h4, fun n h6 h7 => h2 n (le_trans ?_ h6) h7⟩
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    have h6 : (⌈h * (b + 1)⌉₊ : ℝ) < h * (b + 1) + 1 := by
      exact_mod_cast NNReal.coe_lt_coe.2 (Nat.ceil_lt_add_one (a := h * ((b : ℝ≥0) + 1)) zero_le)
    have h7 : ((tm (⌈h * (b + 1)⌉₊ + 1) b : ℝ≥0) : ℝ) = (⌈h * (b + 1)⌉₊ + 1) / ((b : ℝ) + 1) := by
      simp [tm]
    rw [h7, div_lt_iff₀ hb0]
    rw [div_lt_iff₀ hb0] at hb
    nlinarith
  · unfold tm
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _

lemma increment_large {x : Step} {M : ℝ} {K : ℕ} (hM : 8 ≤ M) (hK : (K : ℝ) ≤ 2 * M) (hx : ¬ BadRing K x)
    (hc : 2 * M ≤ (x.child : ℝ)) : 3 / 2 * M ≤ |(x.increment : ℝ)| := by
  cases x with
  | bridge a j =>
    simp only [Step.child, Step.increment] at hc ⊢
    refine le_trans ?_ (neg_le_abs _)
    push_cast
    linarith
  | face a r =>
    simp only [Step.child, Step.increment] at hc ⊢
    have h1 : 7 * r.sum < 8 * r.length := by
      by_contra h
      exact hx ⟨by exact_mod_cast hK.trans hc, not_lt.1 h⟩
    have h2 : (7 * (r.sum : ℕ) : ℝ) < 8 * (r.length : ℕ) := by exact_mod_cast h1
    refine le_trans ?_ (le_abs_self _)
    push_cast at *
    linarith

theorem late_clause {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {q : ℕ → Word}
    (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) {v : S07.CornerPath} (hv : Ends v)
    (hJ : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v) {σ : ℕ → ℕ → ℕ}
    (hσ : ∀ m j, S07.jumpEnumeration v m = some j → ∀ ε > 0, ∀ᶠ n in atTop,
      S48.JumpNear ε (k n) (q n).1 (q n).2 (σ n m) v j.1 j.2)
    (h1 : ∀ l : ℕ, ∀ᶠ n in atTop, ¬ Thicks ⌈ep l * k n⌉₊ (k n ^ 2) (q n))
    (h2 : ∀ l a b : ℕ, Quiet l a b v → ∀ᶠ n in atTop, ¬ Lates l a b (k n) (q n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i p : ℕ, (childPerimeters (q n).1 (q n).2)[i]? = some p → 2 * (ε * k n) ≤ p →
      ∃ m j, S07.jumpEnumeration v m = some j ∧ ε ≤ |S07.sideJump v j.2 j.1| ∧ σ n m = i := by
  have hen := (P142.isJumpEnumeration.2 v).1
  let s : ℝ≥0 × S07.Side → ℕ → ℕ := fun j n => if h : ∃ m, S07.jumpEnumeration v m = some j then σ n h.choose else 0
  have hs : ∀ j, S07.IsJump v j → ∀ ε > 0, ∀ᶠ n in atTop, S48.JumpNear ε (k n) (q n).1 (q n).2 (s j n) v j.1 j.2 := by
    intro j hj ε hε
    have h := (hen j).1 hj
    simp only [s, dite_eq_left h]
    exact hσ _ j h.choose_spec ε hε
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
  change ep l < ε at hl
  obtain ⟨a, b, hab⟩ := exists_quiet hv l
  obtain ⟨H, h3, h4, -⟩ := exists_right hab.1 univ_mem
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hdip := dips_eventually hk hq hv hJ (tm_lt a b) hab.1 (ep_pos l) hε
    (fun t ht ht' => (le_abs_self _).trans (hab.2.all ht ht'))
  have hlar := early_large (hk.eventually_gt_atTop 1) hJ hs h3 h4 hε
  have hbig : ∀ᶠ n in atTop, 8 ≤ ep l * k n := (hkR.const_mul_atTop (ep_pos l)).eventually_ge_atTop 8
  filter_upwards [h1 l, h2 l a b hab, hdip, hlar, hk.eventually_gt_atTop 1, hbig] with n g1 g2 g3 g4 g5 g6 i p hp hpe
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hq n)
  have hP : (1 : ℝ) < k n := by exact_mod_cast g5
  have hP0 : (0 : ℝ) < k n := by linarith
  have hle : ep l * k n ≤ ε * k n := by gcongr
  have hi : stepTime (k n) i ≤ tm (a + 1) b := by
    by_contra hi
    exact g2 ⟨i, p, hp, not_le.1 hi, by linarith⟩
  obtain ⟨i₀, e1, e2, ⟨c₀, e3, e4⟩, -⟩ := g3
  have hi0 : i < i₀ := by
    by_contra h
    exact absurd (e2.trans_le (stepTime_mono hP (not_lt.1 h))) (not_lt.2 hi)
  rcases children_cases hc hp with ⟨x, hx, rfl⟩ | ⟨rfl, rfl⟩
  · have hthin : ¬ BadRing ⌈ep l * k n⌉₊ x := fun hb => g1 ⟨i, hi0.trans_le e1, x, hx, hb⟩
    have hK : (⌈ep l * k n⌉₊ : ℝ) ≤ 2 * (ε * k n) := by
      have := (Nat.ceil_lt_add_one (a := ep l * k n) (by linarith)).le
      linarith
    obtain ⟨j, hj, h5, h6⟩ := g4 i x hx hi (increment_large (by linarith) hK hthin hpe)
    have h := (hen j).1 hj
    refine ⟨h.choose, j, h.choose_spec, h5, ?_⟩
    simpa only [s, dite_eq_left h] using h6
  · rw [List.take_of_length_le hi0.le, hc] at e3
    obtain rfl := Option.some.inj e3
    have : 0 < ε * k n := by positivity
    linarith

end CriticalFK.P488
#print axioms CriticalFK.P488.late_clause
