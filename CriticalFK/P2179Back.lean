import CriticalFK.P2179Rim

/-! P2179, from sets to labels: if near a place the rims of s and t agree and both are open to the same caller, then they have common labels near every place, with the right numbers (`near_labels`); by `Tight` all slots between two of them are common, with one constant (`common_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2179
open I01 P1548 P2153

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {s t : BoundaryPort} {d : S12.Address} {σ : Bool} {o φ L M α β : ℝ}

theorem near_labels (hs : Tendsto y.primary.scale atTop atTop) (hl : Labels y b.ω) (hL : Loops y b.ω) (R : Runs y b s d) (R' : Runs y b t d) (r1 : b.Reach y s L) (r2 : b.Reach y t M)
    (h0 : 0 ≤ α) (h1 : β < L) (h2 : 0 ≤ low σ o α β) (h3 : high σ o α β < M) (A : Agrees y b s t σ o α β) {x₀ x₁ ε : ℝ} (g1 : α ≤ x₀) (g2 : x₀ < x₁) (g3 : x₁ ≤ β) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ a ∈ b.face y s j, ∃ c ∈ b.face y t j, c.1 = a.1 ∧ x₀ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ x₁ * y.primary.scale j ∧ |(c.2 : ℝ) - spot σ (o * y.primary.scale j) a.2| ≤ ε * y.primary.scale j := by
  obtain ⟨u₁, w₁, g, rev, κ, a1, a2, a3, F⟩ := R L r1 x₀ x₁ (h0.trans g1) g2 (g3.trans h1.le)
  obtain ⟨m1, m2⟩ := low_mono σ o (g1.trans a1.le) (a3.le.trans g3)
  have e₁ := low_high σ o u₁ w₁
  obtain ⟨u₂, w₂, g', rev', κ', b1, b2, b3, F'⟩ := R' M r2 (low σ o u₁ w₁) (high σ o u₁ w₁) (h2.trans m1) (by linarith) (m2.trans h3.le)
  obtain ⟨u₃, w₃, c1, c2, c3, rfl, rfl⟩ := pull b1 b2 b3
  set ψ := min w₃ (u₃ + ε / 2) with hψ
  have d1 : u₃ < ψ := lt_min c2 (by linarith)
  have d2 : ψ ≤ w₃ := min_le_left _ _
  have d3 : ψ ≤ u₃ + ε / 2 := min_le_right _ _
  obtain ⟨n1, n2⟩ := low_mono σ o (le_refl u₃) d2
  have e₂ := low_high σ o u₃ ψ
  obtain ⟨rfl, q⟩ := same_place hs hl hL F F' c1.le d1 (d2.trans c3.le) n1 (by linarith) n2 (A u₃ ψ (by linarith) d1 (by linarith)).le
  obtain ⟨q1, q2⟩ := q rfl
  have e₃ := low_high rev κ u₃ ψ
  have e₄ := low_high rev' κ' (low σ o u₃ ψ) (high σ o u₃ ψ)
  obtain ⟨p1, p2⟩ := low_mono rev κ c1.le (d2.trans c3.le)
  obtain ⟨p1', p2'⟩ := low_mono rev' κ' n1 n2
  have hpos := F.pos
  set η := min (ε / 8) (min (u₃ - x₀) (x₁ - w₃)) with hη
  have η0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have η1 : η ≤ ε / 8 := min_le_left _ _
  have η2 : η ≤ u₃ - x₀ := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η ≤ x₁ - w₃ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [nat_in hs (φ := low rev κ u₃ ψ) (ψ := high rev κ u₃ ψ) (by linarith) (by linarith), F.full η η0, F'.full η η0, hl.one g d F.side, hs.eventually_gt_atTop 0] with j ⟨x, x1, x2⟩ k1 k2 k3 k4
  have up : ∀ {A B : ℝ}, A ≤ B → A * y.primary.scale j ≤ B * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h k4.le
  obtain ⟨a, f1, f2, f3⟩ := k1 x ((up p1).trans x1) (x2.trans (up p2))
  obtain ⟨c, f1', f2', f3'⟩ := k2 x ((up (p1'.trans q1)).trans x1) (x2.trans (up (q2.trans p2')))
  obtain ⟨z1, z2⟩ := back x1 x2 f3
  obtain ⟨z1', z2'⟩ := back ((up q1).trans x1) (x2.trans (up q2)) f3'
  have w1 := up (show x₀ ≤ u₃ - η by linarith)
  have w2 := up (show ψ + η ≤ x₁ by linarith)
  have w3 := up (show ψ + η - (u₃ - η) ≤ ε by linarith)
  refine ⟨a, f1, c, f1', k3 _ _ _ f2' f2, w1.trans z1, z2.trans w2, ?_⟩
  rw [abs_le]
  cases σ <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at z1' z2' ⊢ <;> constructor <;> linarith

/-- The sign of σ. -/
def sgn (σ : Bool) : ℤ := if σ then -1 else 1

/-- The numbers of two pairs of slots near neighbouring points of the grid. -/
theorem nums {S h ρ δ π A A' C C' : ℝ} (hS : 0 < S) (z0 : 0 < h) (z1 : h ≤ ρ) (z2 : 4 * h ≤ δ) (p0 : φ - ρ ≤ π) (p1 : π + h ≤ φ + ρ) (a4 : (π - h / 8) * S ≤ A) (a5 : A ≤ (π + h / 8) * S) (b4 : (π + h - h / 8) * S ≤ A')
    (b5 : A' ≤ (π + h + h / 8) * S) (a6 : |C - spot σ (o * S) A| ≤ h / 8 * S) (b6 : |C' - spot σ (o * S) A'| ≤ h / 8 * S) :
    ((φ - 2 * ρ) * S ≤ A ∧ A < A' ∧ A' ≤ (φ + 2 * ρ) * S) ∧ (low σ o (φ - 3 * ρ) (φ + 3 * ρ) * S ≤ C ∧ C ≤ high σ o (φ - 3 * ρ) (φ + 3 * ρ) * S) ∧ (low σ o (φ - 3 * ρ) (φ + 3 * ρ) * S ≤ C' ∧ C' ≤ high σ o (φ - 3 * ρ) (φ + 3 * ρ) * S) ∧
      A' - A ≤ δ * S ∧ |C' - C| ≤ δ * S ∧ (if σ then C' < C else C < C') := by
  have u0 : 0 < h * S := mul_pos z0 hS
  have u1 := mul_le_mul_of_nonneg_right z1 hS.le
  have u2 := mul_le_mul_of_nonneg_right z2 hS.le
  have u3 := mul_le_mul_of_nonneg_right p0 hS.le
  have u4 := mul_le_mul_of_nonneg_right p1 hS.le
  obtain ⟨a6, a7⟩ := abs_le.1 a6
  obtain ⟨b6, b7⟩ := abs_le.1 b6
  rw [abs_le]
  cases σ <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at a6 a7 b6 b7 ⊢
  all_goals refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Two pairs of common labels near neighbouring points of the grid have the same constant, and so have all slots between them. -/
theorem pair_step {S h ρ δ π : ℝ} {j : ℕ} (hS : S = y.primary.scale j) (hS0 : 0 < S) (z0 : 0 < h) (z1 : h ≤ ρ) (z2 : 4 * h ≤ δ) (p0 : φ - ρ ≤ π) (p1 : π + h ≤ φ + ρ)
    (T : TightAt y b s t (φ - 2 * ρ) (φ + 2 * ρ) (low σ o (φ - 3 * ρ) (φ + 3 * ρ)) (high σ o (φ - 3 * ρ) (φ + 3 * ρ)) δ j) {a c a' c' : ℕ × ℕ} (a1 : a ∈ b.face y s j) (a2 : c ∈ b.face y t j) (a3 : c.1 = a.1)
    (a4 : (π - h / 8) * S ≤ a.2) (a5 : (a.2 : ℝ) ≤ (π + h / 8) * S) (a6 : |(c.2 : ℝ) - spot σ (o * S) a.2| ≤ h / 8 * S) (b1 : a' ∈ b.face y s j) (b2 : c' ∈ b.face y t j) (b3 : c'.1 = a'.1)
    (b4 : (π + h - h / 8) * S ≤ a'.2) (b5 : (a'.2 : ℝ) ≤ (π + h + h / 8) * S) (b6 : |(c'.2 : ℝ) - spot σ (o * S) a'.2| ≤ h / 8 * S) :
    a.2 < a'.2 ∧ (c'.2 : ℤ) - sgn σ * a'.2 = c.2 - sgn σ * a.2 ∧
      ∀ f ∈ b.face y s j, a.2 ≤ f.2 → f.2 ≤ a'.2 → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = c.2 - sgn σ * a.2 := by
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, ⟨n6, n7⟩, n8, n9, n10⟩ := nums hS0 z0 z1 z2 p0 p1 a4 a5 b4 b5 a6 b6
  have lt : a.2 < a'.2 := by exact_mod_cast n2
  unfold TightAt at T
  rw [← hS] at T
  obtain ⟨τ, t1, t2, t3⟩ := T a a1 a' b1 c a2 c' b2 a3 b3 n1 lt n3 n4 n5 n6 n7 n8 n9
  have hτ : τ = sgn σ := by
    cases σ
    · have n11 : c.2 < c'.2 := by simpa using n10
      rcases t1 with rfl | rfl
      · rfl
      · omega
    · have n11 : c'.2 < c.2 := by simpa using n10
      rcases t1 with rfl | rfl
      · omega
      · rfl
  subst hτ
  refine ⟨lt, by linarith, fun f f1 f2 f3 => ?_⟩
  obtain ⟨f', g1, g2, g3⟩ := t3 f f1 f2 f3
  exact ⟨f', g1, g2, by linarith⟩

/-- **Common labels near every place make a common place.** -/
theorem common_of (hs : Tendsto y.primary.scale atTop atTop) (T : Tight y b s t) (r1 : b.Reach y s L) (r2 : b.Reach y t M) (h0 : 0 ≤ α) (h1 : β < L) (h2 : 0 ≤ low σ o α β) (h3 : high σ o α β < M) (hα : α < φ) (hβ : φ < β)
    (D : ∀ x₀ x₁ ε : ℝ, α ≤ x₀ → x₀ < x₁ → x₁ ≤ β → 0 < ε → ∀ᶠ j in atTop, ∃ a ∈ b.face y s j, ∃ c ∈ b.face y t j, c.1 = a.1 ∧ x₀ * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ x₁ * y.primary.scale j ∧ |(c.2 : ℝ) - spot σ (o * y.primary.scale j) a.2| ≤ ε * y.primary.scale j) :
    b.Common y s t σ o φ := by
  obtain ⟨ρ, ρ0, ρ1, ρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ α + 4 * ρ ≤ φ ∧ φ + 4 * ρ ≤ β :=
    ⟨min (φ - α) (β - φ) / 4, by have := lt_min (sub_pos.2 hα) (sub_pos.2 hβ); linarith, by linarith [min_le_left (φ - α) (β - φ)], by linarith [min_le_right (φ - α) (β - φ)]⟩
  obtain ⟨δ, δ0, hT⟩ := T L M r1 r2 (φ - 2 * ρ) (φ + 2 * ρ) (low σ o (φ - 3 * ρ) (φ + 3 * ρ)) (high σ o (φ - 3 * ρ) (φ + 3 * ρ)) (by linarith) (by linarith)
    (by cases σ <;> simp only [low, Bool.false_eq_true, ite_false, ite_true] at h2 ⊢ <;> linarith) (by cases σ <;> simp only [high, Bool.false_eq_true, ite_false, ite_true] at h3 ⊢ <;> linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * ρ / δ)
  have K0 : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast K0
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = ρ / K := ⟨_, rfl⟩
  have hKh : K * h = ρ := by rw [hh]; field_simp
  have z0 : 0 < h := by rw [hh]; positivity
  have z1 : h ≤ ρ := by rw [hh]; exact div_le_self ρ0.le K1
  have z2 : 4 * h ≤ δ := by
    rw [div_lt_iff₀ δ0] at hK
    have : K * (4 * h) ≤ K * δ := by linarith
    exact le_of_mul_le_mul_left this K0'
  -- the grid
  set p : ℕ → ℝ := fun i => φ + (i - K) * h with hp
  have p0 : ∀ i : ℕ, φ - ρ ≤ p i := fun i => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) z0.le
    simp only [hp]; linarith
  have p1 : ∀ i : ℕ, i ≤ 2 * K → p i ≤ φ + ρ := fun i hi => by
    have := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ 2 * K by exact_mod_cast hi) z0.le
    simp only [hp]; linarith
  have p2 : ∀ i : ℕ, p (i + 1) = p i + h := fun i => by simp only [hp]; push_cast; ring
  have pz : p 0 = φ - ρ := by simp only [hp]; push_cast; linarith
  have pe : p (2 * K) = φ + ρ := by simp only [hp]; push_cast; linarith
  -- a pair of slots near the grid point i, with error e
  let At : ℕ → ℝ → ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun i e j a c => a ∈ b.face y s j ∧ c ∈ b.face y t j ∧ c.1 = a.1 ∧ (p i - h / 8) * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ (p i + h / 8) * y.primary.scale j ∧
    |(c.2 : ℝ) - spot σ (o * y.primary.scale j) a.2| ≤ e * y.primary.scale j
  have ex : ∀ i ≤ 2 * K, ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∃ a c, At i e j a c := fun i hi e he => by
    filter_upwards [D (p i - h / 8) (p i + h / 8) e (by linarith [p0 i]) (by linarith) (by linarith [p1 i hi]) he] with j ⟨a, a1, c, a2, a3, a4, a5, a6⟩
    exact ⟨a, c, a1, a2, a3, a4, a5, a6⟩
  have step : ∀ᶠ j in atTop, ∀ i, i + 1 ≤ 2 * K → ∀ a c a' c', At i (h / 8) j a c → At (i + 1) (h / 8) j a' c' → a.2 < a'.2 ∧ (c'.2 : ℤ) - sgn σ * a'.2 = c.2 - sgn σ * a.2 ∧
      ∀ f ∈ b.face y s j, a.2 ≤ f.2 → f.2 ≤ a'.2 → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = c.2 - sgn σ * a.2 := by
    filter_upwards [hT, hs.eventually_gt_atTop 0] with j k1 k2 i hi a c a' c' ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩
    have q := p1 (i + 1) hi
    rw [p2 i] at b4 b5 q
    exact pair_step rfl k2 z0 z1 z2 (p0 i) q k1 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
  -- the constant
  let v : ℕ → ℤ := fun j => if H : ∃ a c, At 0 (h / 8) j a c then (H.choose_spec.choose.2 : ℤ) - sgn σ * H.choose.2 else 0
  have hv : ∀ᶠ j in atTop, ∃ a c, At 0 (h / 8) j a c ∧ v j = (c.2 : ℤ) - sgn σ * a.2 := by
    filter_upwards [ex 0 (Nat.zero_le _) (h / 8) (by linarith)] with j H
    exact ⟨_, _, H.choose_spec.choose_spec, dif_pos H⟩
  refine ⟨L, r1, φ - ρ / 2, φ + ρ / 2, by linarith, by linarith, by linarith, by linarith, v, ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have e0 : 0 < min (ε / 2) (h / 8) := lt_min (by linarith) (by linarith)
    filter_upwards [hv, step, ex 1 (by omega) _ e0, hs.eventually_gt_atTop 0] with j ⟨a, c, k1, k2⟩ k3 ⟨a', c', b1, b2, b3, b4, b5, b6⟩ k4
    have hm := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (h / 8)) k4.le
    have hm' := mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (h / 8)) k4.le
    have q := (k3 0 (by omega) a c a' c' k1 ⟨b1, b2, b3, b4, b5, b6.trans hm⟩).2.1
    rw [← k2] at q
    have q' : (v j : ℝ) = c'.2 - (sgn σ : ℝ) * a'.2 := by rw [← q]; push_cast; ring
    have b6 := b6.trans hm'
    rw [abs_le] at b6
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ k4, div_lt_iff₀ k4, q']
    have := mul_pos hε k4
    cases σ <;> simp only [sgn, spot, Bool.false_eq_true, ite_false, ite_true] at b6 ⊢ <;> push_cast <;> constructor <;> linarith [b6.1, b6.2]
  · have all : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (2 * K + 1), ∃ a c, At i (h / 8) j a c := (Filter.eventually_all_finset _).2 fun i hi => ex i (by have := Finset.mem_range.1 hi; omega) _ (by linarith)
    filter_upwards [hv, step, all, hs.eventually_gt_atTop 0] with j ⟨a, c, k1, k2⟩ k3 k4 k5 f f1 f2 f3
    have ind : ∀ i ≤ 2 * K, ∃ a' c', At i (h / 8) j a' c' ∧ (c'.2 : ℤ) - sgn σ * a'.2 = v j ∧ ∀ f ∈ b.face y s j, a.2 < f.2 → f.2 ≤ a'.2 → ∃ f' ∈ b.face y t j, f'.1 = f.1 ∧ (f'.2 : ℤ) - sgn σ * f.2 = v j := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨a, c, k1, k2.symm, fun f _ g1 g2 => absurd g1 (not_lt.2 g2)⟩
      | succ i ih =>
        intro hi
        obtain ⟨a₁, c₁, q1, q2, q3⟩ := ih (by omega)
        obtain ⟨a₂, c₂, q4⟩ := k4 (i + 1) (Finset.mem_range.2 (by omega))
        obtain ⟨q5, q6, q7⟩ := k3 i hi a₁ c₁ a₂ c₂ q1 q4
        refine ⟨a₂, c₂, q4, q6.trans q2, fun f f1 g1 g2 => ?_⟩
        rcases le_total f.2 a₁.2 with h | h
        · exact q3 f f1 g1 h
        · obtain ⟨f', e1, e2, e3⟩ := q7 f f1 h g2
          exact ⟨f', e1, e2, e3.trans q2⟩
    obtain ⟨a', c', q1, -, q3⟩ := ind _ le_rfl
    have w1 := k1.2.2.2.2.1
    have w2 := q1.2.2.2.1
    rw [pz] at w1
    rw [pe] at w2
    have hS : 0 < h * y.primary.scale j := mul_pos z0 k5
    have u1 := mul_le_mul_of_nonneg_right z1 k5.le
    obtain ⟨f', e1, e2, e3⟩ := q3 f f1 (by have : (a.2 : ℝ) < f.2 := by linarith
                                           exact_mod_cast this) (by have : (f.2 : ℝ) ≤ a'.2 := by linarith
                                                                    exact_mod_cast this)
    exact ⟨f', e1, e2, e3⟩

end CriticalFK.P2179
