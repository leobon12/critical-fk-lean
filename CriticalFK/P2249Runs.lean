import CriticalFK.P2179Defs
import CriticalFK.P2223Show

/-! P2249, part 2: from exact numbers on a ring to `P2179.Runs` (`runs_of`), and the limits of the numbers of outer and inner bases (`Even`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2249
open I01 P1548 P2153 P2179
open P965 (innerBefore)
open P1867 (RingRun)
open P2223 (near_of)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {q : BoundaryPort} {g d : S12.Address} {rev : Bool}

/-- The entry m of the interface q is the slot K + m, or K - m, of the side d of the ring over g, for all m below M but few. -/
def Num (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) (g d : S12.Address) (rev : Bool) (K : ℕ → ℤ) (M : ℕ → ℕ) : Prop :=
  ∀ᶠ j in atTop, ∀ m, 2 ≤ m → m + 2 ≤ M j → ∃ ℓ X : ℕ, ((ℓ,m) ∈ b.face y q j ∧ ∀ a ∈ b.face y q j, a.2 = m → a.1 = ℓ) ∧ Ring y b.ω j g d X ℓ ∧ (X : ℤ) = if rev then K j - m else K j + m

/-- **Exact numbers give a run along the ring.** -/
theorem runs_of (hP : Tendsto y.primary.scale atTop atTop) {K : ℕ → ℤ} {M : ℕ → ℕ} {κ L : ℝ} (hK : Tendsto (fun j => (K j : ℝ) / y.primary.scale j) atTop (𝓝 κ)) (hM : Tendsto (fun j => (M j : ℝ) / y.primary.scale j) atTop (𝓝 L))
    (hL : b.Reach y q L) (side : Sides (surfaceInput y b.ω) g d) (h0 : 0 ≤ low rev κ 0 L) (h1 : high rev κ 0 L ≤ size (surfaceInput y b.ω) g d) (H : Num y b q g d rev K M) : Runs y b q d := by
  intro L' hL' u w hu huw hw
  obtain rfl := tendsto_nhds_unique hL' hL
  set u' := u + (w - u) / 3 with hu'
  set w' := u + 2 * (w - u) / 3 with hw'
  have a1 : u < u' := by rw [hu']; linarith
  have a2 : u' < w' := by rw [hu', hw']; linarith
  have a3 : w' < w := by rw [hw']; linarith
  have u0 : 0 < u' := hu.trans_lt a1
  have wL : w' < L' := a3.trans_le hw
  -- all sizes at once, for a small error
  have key : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ᶠ j in atTop, |(K j : ℝ) - κ * y.primary.scale j| ≤ η * y.primary.scale j ∧ (∀ m : ℕ, (u' - η) * y.primary.scale j ≤ m → (m : ℝ) ≤ (w' + η) * y.primary.scale j → 2 ≤ m ∧ m + 2 ≤ M j) ∧
      ∀ m, 2 ≤ m → m + 2 ≤ M j → ∃ ℓ X : ℕ, ((ℓ,m) ∈ b.face y q j ∧ ∀ a ∈ b.face y q j, a.2 = m → a.1 = ℓ) ∧ Ring y b.ω j g d X ℓ ∧ (X : ℤ) = if rev then K j - m else K j + m := by
    intro ε hε
    set η := min ε (min (u' / 2) ((L' - w') / 4)) with hη
    have b1 : η ≤ ε := min_le_left _ _
    have b2 : η ≤ u' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have b3 : η ≤ (L' - w') / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have b0 : 0 < η := lt_min hε (lt_min (by linarith) (by linarith))
    refine ⟨η, b0, b1, ?_⟩
    filter_upwards [near_of hP hK b0, near_of hP hM b0, H, hP.eventually_ge_atTop (2 / η), hP.eventually_gt_atTop 0] with j c1 c2 c3 c4 c5
    rw [div_le_iff₀ b0] at c4
    refine ⟨c1, fun m m1 m2 => ?_, c3⟩
    have d1 : η * y.primary.scale j ≤ (u' - η) * y.primary.scale j := mul_le_mul_of_nonneg_right (by linarith) c5.le
    have d2 : (w' + η) * y.primary.scale j + 2 * (η * y.primary.scale j) ≤ L' * y.primary.scale j := by
      have := mul_le_mul_of_nonneg_right (show w' + η + 2 * η ≤ L' by linarith) c5.le
      linarith
    have d3 := (abs_le.1 c2).1
    constructor
    · have : (2 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    · have : (m : ℝ) + 2 ≤ M j := by linarith
      exact_mod_cast this
  refine ⟨u', w', g, rev, κ, a1, a2, a3, side, ?_, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · unfold low at h0 ⊢; split_ifs at h0 ⊢ <;> linarith
  · unfold high at h1 ⊢; split_ifs at h1 ⊢ <;> linarith
  · obtain ⟨η, b0, b1, hη⟩ := key ε hε
    filter_upwards [hη, hP.eventually_gt_atTop 0] with j ⟨c1, c2, c3⟩ c5 a ha m1 m2
    have e0 : 0 < η * y.primary.scale j := mul_pos b0 c5
    obtain ⟨n1, n2⟩ := c2 a.2 (by linarith [sub_mul u' η (y.primary.scale j)]) (by linarith [add_mul w' η (y.primary.scale j)])
    obtain ⟨ℓ, X, ⟨-, e1⟩, e2, e3⟩ := c3 a.2 n1 n2
    refine ⟨X, by rw [e1 a ha rfl]; exact e2, ?_⟩
    have e4 : (X : ℝ) - spot rev (κ * y.primary.scale j) a.2 = K j - κ * y.primary.scale j := by
      have : (X : ℝ) = if rev then (K j : ℝ) - a.2 else K j + a.2 := by
        cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e3 ⊢ <;> exact_mod_cast e3
      rw [this]; unfold spot; split_ifs <;> ring
    rw [e4]
    exact c1.trans (mul_le_mul_of_nonneg_right b1 c5.le)
  · obtain ⟨η, b0, b1, hη⟩ := key ε hε
    filter_upwards [hη, hP.eventually_gt_atTop 0] with j ⟨c1, c2, c3⟩ c5 X m1 m2
    have k1 := abs_le.1 c1
    have e0 : 0 < η * y.primary.scale j := mul_pos b0 c5
    -- the number in the interface
    set v : ℤ := if rev then K j - X else X - K j with hv
    have hvr : (v : ℝ) = if rev then (K j : ℝ) - X else X - K j := by rw [hv]; split_ifs <;> push_cast <;> rfl
    have r1 : (u' - η) * y.primary.scale j ≤ v ∧ (v : ℝ) ≤ (w' + η) * y.primary.scale j := by
      rw [hvr]; unfold low at m1; unfold high at m2
      split_ifs at m1 m2 ⊢ <;> constructor <;> linarith [k1.1, k1.2, sub_mul u' η (y.primary.scale j), add_mul w' η (y.primary.scale j), sub_mul κ w' (y.primary.scale j), sub_mul κ u' (y.primary.scale j), add_mul κ u' (y.primary.scale j), add_mul κ w' (y.primary.scale j)]
    have v0 : 0 ≤ v := by
      have p1 : 0 ≤ (u' - η) * y.primary.scale j ∨ (u' - η) < 0 := by
        rcases le_or_gt 0 (u' - η) with h | h
        · exact .inl (mul_nonneg h c5.le)
        · exact .inr h
      by_contra hn
      have hv1 : (v : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      rcases p1 with p1 | p1
      · linarith [r1.1]
      · have := (c2 0 (by push_cast; exact (mul_neg_of_neg_of_pos p1 c5).le) (by push_cast; exact mul_nonneg (by linarith) c5.le)).1
        omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le v0
    rw [hm] at r1 hv
    push_cast at r1
    obtain ⟨n1, n2⟩ := c2 m r1.1 r1.2
    obtain ⟨ℓ, X', ⟨e1, -⟩, e2, e3⟩ := c3 m n1 n2
    have e4 : X' = X := by
      have hv' : (m : ℤ) = _ := hv
      split_ifs at hv' e3 <;> omega
    subst e4
    refine ⟨_, e1, e2, ?_⟩
    have e5 : (X' : ℝ) - spot rev (κ * y.primary.scale j) (m : ℝ) = K j - κ * y.primary.scale j := by
      have : (X' : ℝ) = if rev then (K j : ℝ) - m else K j + m := by
        cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e3 ⊢ <;> exact_mod_cast e3
      rw [this]; unfold spot; split_ifs <;> ring
    change |(X' : ℝ) - spot rev (κ * y.primary.scale j) (m : ℝ)| ≤ _
    rw [e5]
    exact c1.trans (mul_le_mul_of_nonneg_right b1 c5.le)

/-! ### Numbers of bases -/

variable {ω : Ω} {R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)} {c : S12.Address} {left : Bool} {ρ : ℝ}

/-- Outer and inner bases are balanced. -/
def Balanced (y : RawSurfaceData Ω) (ω : Ω) (R : ∀ j, RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ o ≤ (R j).outer, |(innerBefore (R j) o : ℝ) - o| ≤ ε * y.primary.scale j

/-- The inner bases before an outer number have the limit of this number. -/
theorem inner_limit (hP : Tendsto y.primary.scale atTop atTop) (B : Balanced y ω R) {f : ℕ → ℕ} (hf : ∀ᶠ j in atTop, f j ≤ (R j).outer) {l : ℝ} (h : Tendsto (fun j => (f j : ℝ) / y.primary.scale j) atTop (𝓝 l)) :
    Tendsto (fun j => (innerBefore (R j) (f j) : ℝ) / y.primary.scale j) atTop (𝓝 l) := by
  refine P1311.tendsto_of_close fun ε hε => ?_
  filter_upwards [B (ε / 2) (half_pos hε), hf, near_of hP h (half_pos hε), hP.eventually_gt_atTop 0] with j h1 h2 h3 h4
  have h5 := h1 _ h2
  have e : (innerBefore (R j) (f j) : ℝ) / y.primary.scale j - l = ((innerBefore (R j) (f j) : ℝ) - l * y.primary.scale j) / y.primary.scale j := by field_simp
  rw [e, abs_div, abs_of_pos h4, div_le_iff₀ h4]
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

end CriticalFK.P2249
#print axioms CriticalFK.P2249.runs_of
#print axioms CriticalFK.P2249.inner_limit
