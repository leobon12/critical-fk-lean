import CriticalFK.P2179Rim

/-! P2179, from labels to sets: a common place of s and t has common rims (`agrees_of`), and s and t are open to the same caller (`same_side`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2179
open I01 P1548 P2153
open P2178 (trace rim_part Show limit_mem)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {s t : BoundaryPort} {d d' : S12.Address} {σ : Bool} {o φ L M α β : ℝ} {v : ℕ → ℤ}

theorem shared_of (h : ∀ᶠ j in atTop, ∀ a ∈ b.face y s j, α * y.primary.scale j ≤ a.2 → (a.2 : ℝ) ≤ β * y.primary.scale j → ∃ c ∈ b.face y t j, c.1 = a.1 ∧ (c.2 : ℤ) - (if σ then -1 else 1) * (a.2 : ℤ) = v j) : Shared y b s t σ v α β := by
  filter_upwards [h] with j hj a a1 a2 a3
  obtain ⟨c, c1, c2, c3⟩ := hj a a1 a2 a3
  refine ⟨c, c1, c2, ?_⟩
  have c3 := congrArg (Int.cast (R := ℝ)) c3
  cases σ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at c3 ⊢ <;> push_cast at c3 <;> linarith

theorem near_v (hs : Tendsto y.primary.scale atTop atTop) (hv : Tendsto (fun j => (v j : ℝ) / y.primary.scale j) atTop (𝓝 o)) {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, |(v j : ℝ) - o * y.primary.scale j| ≤ η * y.primary.scale j := by
  filter_upwards [Metric.tendsto_nhds.1 hv η hη, hs.eventually_gt_atTop 0] with j k1 k2
  rw [Real.dist_eq] at k1
  have e : (v j : ℝ) - o * y.primary.scale j = ((v j : ℝ) / y.primary.scale j - o) * y.primary.scale j := by field_simp
  rw [e, abs_mul, abs_of_pos k2]
  exact mul_le_mul_of_nonneg_right k1.le k2.le

/-- The image of the window lies in the interior of t. -/
theorem image_in (hs : Tendsto y.primary.scale atTop atTop) (R : Runs y b s d) (hF : Full y b t) (r1 : b.Reach y s L) (r2 : b.Reach y t M) (h0 : 0 ≤ α) (h1 : β < L) (hv : Tendsto (fun j => (v j : ℝ) / y.primary.scale j) atTop (𝓝 o))
    (C : Shared y b s t σ v α β) {α₁ β₁ : ℝ} (g1 : α < α₁) (g2 : α₁ < β₁) (g3 : β₁ < β) : 0 < low σ o α₁ β₁ ∧ high σ o α₁ β₁ < M := by
  obtain ⟨α₀, a1, a2⟩ := exists_between g1
  obtain ⟨β₀, b1, b2⟩ := exists_between g3
  have lo := runs_some hs R r1 h0 a1 (by linarith)
  have hi := runs_some hs R r1 (φ := β₀) (ψ := β) (by linarith) b2 h1.le
  cases σ <;> simp only [low, high, Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · have : -α₀ ≤ o := by
        refine ge_of_tendsto hv ?_
        filter_upwards [lo, C, hs.eventually_gt_atTop 0] with j ⟨a, k1, k2, k3⟩ k4 k5
        obtain ⟨c, -, -, c3⟩ := k4 a k1 k2 (k3.trans (mul_le_mul_of_nonneg_right (by linarith) k5.le))
        have := Nat.cast_nonneg (α := ℝ) c.2
        simp only [spot, Bool.false_eq_true, ite_false] at c3
        rw [le_div_iff₀ k5]; linarith
      linarith
    · have : o + β₀ ≤ M := by
        refine le_of_tendsto_of_tendsto (hv.add_const β₀) r2 ?_
        filter_upwards [hi, C, hF, hs.eventually_gt_atTop 0] with j ⟨a, k1, k2, k3⟩ k4 k6 k5
        obtain ⟨c, c1, -, c3⟩ := k4 a k1 ((mul_le_mul_of_nonneg_right (by linarith) k5.le).trans k2) k3
        have : (c.2 : ℝ) < (b.face y t j).length := by exact_mod_cast (k6.2 c c1).1
        simp only [spot, Bool.false_eq_true, ite_false] at c3
        rw [le_div_iff₀ k5, add_mul, div_mul_cancel₀ _ k5.ne']; linarith
      linarith
  · constructor
    · have : β₀ ≤ o := by
        refine ge_of_tendsto hv ?_
        filter_upwards [hi, C, hs.eventually_gt_atTop 0] with j ⟨a, k1, k2, k3⟩ k4 k5
        obtain ⟨c, -, -, c3⟩ := k4 a k1 ((mul_le_mul_of_nonneg_right (by linarith) k5.le).trans k2) k3
        have := Nat.cast_nonneg (α := ℝ) c.2
        simp only [spot, ite_true] at c3
        rw [le_div_iff₀ k5]; linarith
      linarith
    · have : o - α₀ ≤ M := by
        refine le_of_tendsto_of_tendsto (hv.sub_const α₀) r2 ?_
        filter_upwards [lo, C, hF, hs.eventually_gt_atTop 0] with j ⟨a, k1, k2, k3⟩ k4 k6 k5
        obtain ⟨c, c1, -, c3⟩ := k4 a k1 k2 (k3.trans (mul_le_mul_of_nonneg_right (by linarith) k5.le))
        have : (c.2 : ℝ) < (b.face y t j).length := by exact_mod_cast (k6.2 c c1).1
        simp only [spot, ite_true] at c3
        rw [le_div_iff₀ k5, sub_mul, div_mul_cancel₀ _ k5.ne']; linarith
      linarith

theorem mem_often {A : ℕ → Set ST1.Sphere} {z : ST1.Sphere} (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, ∃ w ∈ A j, dist z w < ε) : z ∈ spatialUpperLimit A := by
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, hj⟩ := ((h ε hε).and_eventually (eventually_ge_atTop k)).exists
  exact ⟨w, mem_iUnion₂.2 ⟨j, hj, hw⟩, hd⟩

/-- **Common labels have common rims.** -/
theorem agrees_of (hs : Tendsto y.primary.scale atTop atTop) (R : Runs y b s d) (hF : Full y b t) (hC : Close y b t) (r1 : b.Reach y s L) (r2 : b.Reach y t M) (h0 : 0 ≤ α) (h1 : β < L)
    (hv : Tendsto (fun j => (v j : ℝ) / y.primary.scale j) atTop (𝓝 o)) (C : Shared y b s t σ v α β) {α₁ β₁ : ℝ} (g1 : α < α₁) (g3 : β₁ < β) : Agrees y b s t σ o α₁ β₁ := by
  intro φ ψ a1 a2 a3
  obtain ⟨i1, i2⟩ := image_in hs R hF r1 r2 h0 h1 hv C (g1.trans_le a1) a2 (a3.trans_lt g3)
  have e := low_high σ o φ ψ
  obtain ⟨p, hp⟩ : ∃ p, p = low σ o φ ψ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = high σ o φ ψ := ⟨_, rfl⟩
  rw [← hp] at i1 e ⊢
  rw [← hq] at i2 e ⊢
  have hpq : p < q := by linarith
  -- positions
  have pos : ∀ {S V n κ : ℝ}, 0 < S → |V - o * S| ≤ κ * S → φ * S ≤ n → n ≤ ψ * S → (p - κ) * S ≤ spot σ V n ∧ spot σ V n ≤ (q + κ) * S := by
    intro S V n κ h1 h2 h3 h4
    rw [abs_le] at h2
    rw [hp, hq]
    cases σ <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith [h2.1, h2.2]
  rw [rim_part, rim_part]
  refine Subset.antisymm (fun z hz => mem_often fun ε hε => ?_) fun z hz => mem_often fun ε hε => ?_
  all_goals
    obtain ⟨δ, δ0, hδ⟩ := hC M r2 ((q + M) / 2) (by linarith) (ε / 2) (half_pos hε)
    have κ0 : 0 < min (δ / 2) ((M - q) / 2) := lt_min (half_pos δ0) (by linarith)
    have κ1 := min_le_left (δ / 2) ((M - q) / 2)
    have κ2 := min_le_right (δ / 2) ((M - q) / 2)
    set κ := min (δ / 2) ((M - q) / 2)
  · have x1 : p < min q (p + δ / 2) := lt_min hpq (by linarith)
    have x2 : max p (q - δ / 2) < q := max_lt hpq (by linarith)
    refine ((limit_mem hz (half_pos hε)).and_eventually (hδ.and ((near_v hs hv κ0).and (C.and (hF.and ((nat_in hs i1.le x1).and ((nat_in hs (i1.le.trans (le_max_left p (q - δ / 2))) x2).and
      ((r2.eventually_const_lt i2).and (hs.eventually_gt_atTop 0))))))))).mono ?_
    rintro j ⟨⟨w, hw, hd⟩, k1, k2, k3, k4, ⟨n₁, k5, k5'⟩, ⟨n₂, k6, k6'⟩, k7, k8⟩
    obtain ⟨a, ⟨m1, m2, m3⟩, hw⟩ := mem_iUnion₂.1 hw
    have up : ∀ {A B : ℝ}, A ≤ B → A * y.primary.scale j ≤ B * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h k8.le
    obtain ⟨c, c1, c2, c3⟩ := k3 a m1 ((up (by linarith)).trans m2) (m3.trans (up (by linarith)))
    obtain ⟨c4, c5⟩ := pos k8 k2 m2 m3
    rw [← c3] at c4 c5
    have u1 := up κ1
    have u2 := up κ2
    have u3 := up (min_le_left q (p + δ / 2))
    have u4 := up (min_le_right q (p + δ / 2))
    have u5 := up (le_max_left p (q - δ / 2))
    have u6 := up (le_max_right p (q - δ / 2))
    have u7 := up hpq.le
    obtain ⟨n, n1, n2, n3⟩ : ∃ n : ℕ, p * y.primary.scale j ≤ n ∧ (n : ℝ) ≤ q * y.primary.scale j ∧ |(c.2 : ℝ) - n| ≤ δ * y.primary.scale j := by
      rcases lt_or_ge (c.2 : ℝ) (p * y.primary.scale j) with h | h
      · exact ⟨n₁, k5, k5'.trans u3, by rw [abs_le]; constructor <;> linarith⟩
      rcases lt_or_ge (q * y.primary.scale j) (c.2 : ℝ) with h' | h'
      · exact ⟨n₂, u5.trans k6, k6', by rw [abs_le]; constructor <;> linarith⟩
      · exact ⟨c.2, h, h', by rw [sub_self, abs_zero]; positivity⟩
    rw [lt_div_iff₀ k8] at k7
    obtain ⟨c', d1, d2⟩ := k4.1 n (by exact_mod_cast n2.trans_lt k7)
    obtain ⟨w', hw'⟩ := (k4.2 c' d1).2
    rw [← c2] at hw
    subst d2
    have u8 := up (show q ≤ (q + M) / 2 by linarith)
    have := k1 c c1 c' d1 (c5.trans (up (by linarith))) (n2.trans u8) n3 w hw w' hw'
    exact ⟨w', mem_iUnion₂.2 ⟨c', ⟨d1, n1, n2⟩, hw'⟩, by linarith [dist_triangle z w w']⟩
  · refine ((limit_mem hz (half_pos hε)).and_eventually (hδ.and ((near_v hs hv κ0).and (C.and (hF.and ((runs_net hs R r1 (φ := φ) (ψ := ψ) (by linarith) a2 (by linarith) (half_pos δ0)).and (hs.eventually_gt_atTop 0))))))).mono ?_
    rintro j ⟨⟨w, hw, hd⟩, k1, k2, k3, k4, k5, k8⟩
    obtain ⟨c, ⟨m1, m2, m3⟩, hw⟩ := mem_iUnion₂.1 hw
    have up : ∀ {A B : ℝ}, A ≤ B → A * y.primary.scale j ≤ B * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h k8.le
    obtain ⟨θ, t1, t2, t3⟩ : ∃ θ : ℝ, φ * y.primary.scale j ≤ θ ∧ θ ≤ ψ * y.primary.scale j ∧ spot σ (o * y.primary.scale j) θ = c.2 := by
      rw [hp] at m2; rw [hq] at m3
      cases σ <;> simp only [low, high, spot, Bool.false_eq_true, ite_false, ite_true] at m2 m3 ⊢
      · exact ⟨c.2 - o * y.primary.scale j, by linarith, by linarith, by ring⟩
      · exact ⟨o * y.primary.scale j - c.2, by linarith, by linarith, by ring⟩
    obtain ⟨a, b1, b2, b3, b4⟩ := k5 θ t1 t2
    obtain ⟨c', c1, c2, c3⟩ := k3 a b1 ((up (by linarith)).trans b2) (b3.trans (up (by linarith)))
    obtain ⟨-, c5⟩ := pos k8 k2 b2 b3
    rw [← c3] at c5
    have u1 := up κ1
    obtain ⟨w', hw'⟩ := (k4.2 c' c1).2
    have near : |(c.2 : ℝ) - c'.2| ≤ δ * y.primary.scale j := by
      rw [← t3, c3]
      rw [abs_le] at b4 k2 ⊢
      cases σ <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> linarith [b4.1, b4.2, k2.1, k2.2]
    have := k1 c m1 c' c1 (m3.trans (up (by linarith))) (c5.trans (up (by linarith))) near w hw w' hw'
    exact ⟨w', mem_iUnion₂.2 ⟨a, ⟨b1, b2, b3⟩, c2 ▸ hw'⟩, by linarith [dist_triangle z w w']⟩

/-- **Common labels lie on the same side of the ring.** -/
theorem same_side (hs : Tendsto y.primary.scale atTop atTop) (hl : Labels y b.ω) (hL : Loops y b.ω) (R : Runs y b s d) (R' : Runs y b t d') (r1 : b.Reach y s L) (r2 : b.Reach y t M) (h0 : 0 ≤ α) (h1 : β < L)
    (hv : Tendsto (fun j => (v j : ℝ) / y.primary.scale j) atTop (𝓝 o)) (C : Shared y b s t σ v α β) (hαβ : α < β) (h2 : 0 ≤ low σ o α β) (h3 : high σ o α β ≤ M) (A : Agrees y b s t σ o α β) : d = d' := by
  by_contra hd
  obtain ⟨u₁, w₁, g, rev, κ, a1, a2, a3, F⟩ := R L r1 α β h0 hαβ h1.le
  obtain ⟨m1, m2⟩ := low_mono σ o a1.le a3.le
  have e₁ := low_high σ o u₁ w₁
  obtain ⟨u₂, w₂, g', rev', κ', b1, b2, b3, F'⟩ := R' M r2 (low σ o u₁ w₁) (high σ o u₁ w₁) (h2.trans m1) (by linarith) (m2.trans h3)
  obtain ⟨u₃, w₃, c1, c2, c3, rfl, rfl⟩ := pull b1 b2 b3
  obtain ⟨rfl, -⟩ := same_place hs hl hL F F' c1.le c2 c3.le le_rfl b2 le_rfl (A u₃ w₃ (by linarith) c2 (by linarith)).le
  have η0 : 0 < (w₃ - u₃) / 4 := by linarith
  obtain ⟨j, ⟨a, k1, k2, k3⟩, k4, k5, k6, k7, k8, k9⟩ := ((some_in hs F (φ := u₃ + (w₃ - u₃) / 4) (ψ := w₃ - (w₃ - u₃) / 4) (by linarith) (by linarith) (by linarith)).and ((F.sound 1 one_pos).and ((F'.sound 1 one_pos).and
    (C.and ((near_v hs hv η0).and ((hl.two g d d' F.side F'.side hd).and (hs.eventually_gt_atTop 0))))))).exists
  have up : ∀ {A B : ℝ}, A ≤ B → A * y.primary.scale j ≤ B * y.primary.scale j := fun h => mul_le_mul_of_nonneg_right h k9.le
  obtain ⟨x, x1, -⟩ := k4 a k1 ((up (by linarith)).trans k2) (k3.trans (up (by linarith)))
  obtain ⟨c, d1, d2, d3⟩ := k6 a k1 ((up (by linarith)).trans k2) (k3.trans (up (by linarith)))
  rw [abs_le] at k7
  obtain ⟨x', x2, -⟩ := k5 c d1 (by rw [d3]; cases σ <;> simp only [low, spot, Bool.false_eq_true, ite_false, ite_true] <;> linarith [k7.1, k7.2])
    (by rw [d3]; cases σ <;> simp only [high, spot, Bool.false_eq_true, ite_false, ite_true] <;> linarith [k7.1, k7.2])
  rw [d2] at x2
  exact k8 _ _ _ x1 x2

end CriticalFK.P2179
