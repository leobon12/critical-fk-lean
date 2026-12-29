import CriticalFK.P85ConstrainedProof

/-! The prefactor of the ring identity on the retained window. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03

/-- Half the limiting weight of one blue perimeter. -/
def tau (n k : ℕ) : ℝ := 1/(4*π^2*(k/B n)^5*B n)

theorem prefactor_algebra {n k l K fk fl Z s β L : ℝ} (hn : n ≠ 0) (hs : s ≠ 0) (hβ : β ≠ 0)
    (hL : L ≠ 0) (hk : k = s*β) (hf : fk ≠ 0) (hZ : Z ≠ 0) (hkl : k + l ≠ 0) :
    4*n/(k+l)*K*fk*fl/Z/n = K*(1/(4*π^2*s^5*β)) *
      (2*(fk*s^2*n*L)^2*(fl/fk)/((1+l/k)*(Z*n^2*L^2/(8*π^2)))) := by
  have hk0 : k ≠ 0 := by rw [hk]; positivity
  have h1 : 1+l/k = (k+l)/k := by field_simp
  rw [h1]
  have hpi := pi_ne_zero
  field_simp
  rw [hk]; ring

theorem ratio_continuity {e : ℝ} (he : 0 < e) : ∃ δ : ℝ, 0 < δ ∧ ∀ x y z t : ℝ,
    |x-1| < δ → |y-1| < δ → |z-1| < δ → |t-1| < δ → |2*x^2*y/((1+t)*z)-1| ≤ e := by
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => 2*p.1^2*p.2.1/((1+p.2.2.2)*p.2.2.1))
      (1,1,1,1) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc e he
  refine ⟨δ, hδ, fun x y z t h1 h2 h3 h4 => ?_⟩
  have := @h (x,y,z,t) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt h1 (max_lt h2 (max_lt h3 h4)))
  rw [Real.dist_eq] at this
  norm_num at this
  exact this.le

theorem tau_nonneg {n : ℕ} (hB : 0 < B n) (k : ℕ) : 0 ≤ tau n k := by
  unfold tau; positivity

theorem prefactor_limit (hs : U3_scaling) (hz : E3_1a) {a b e : ℝ} (ha : 0 < a) (hab : a < b)
    (he : 0 < e) : ∃ N : ℕ, 2 ≤ N ∧ ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k →
      centralWindow k l → 0 < B n ∧
      |ringPrefactor n k l/n - ringKernel k l * tau n k| ≤ ringKernel k l * tau n k * e := by
  obtain ⟨δ, hδ, hq⟩ := ratio_continuity he
  set e₁ : ℝ := min (1/2) (δ/2) with he1
  have he0 : 0 < e₁ := by positivity
  have hed : e₁ < δ := (min_le_right _ _).trans_lt (by linarith)
  have heh : e₁ ≤ 1/2 := min_le_left _ _
  obtain ⟨N₁, hN1, h₁⟩ := hs.1 a b e₁ ha hab he0
  obtain ⟨N₂, h₂⟩ := Metric.tendsto_atTop.mp hz e₁ he0
  obtain ⟨N₃, h₃⟩ := ratio_uniform a b e₁ ha hab he0
  obtain ⟨N₄, -, h₄⟩ := window_large (b := b) ha 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄), hN1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun n k l hn hw hc => ?_⟩
  have n1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have n2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have n3 : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n4 : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨-, r1, r2, -, -⟩ := h₁ n k l n1 hw hc
  have r3 := h₂ n n2
  have r4 := h₃ n k l n3 hw hc
  obtain ⟨hk, hB⟩ := h₄ n k n4 hw
  rw [Real.dist_eq] at r3
  refine ⟨hB, ?_⟩
  have hn2 : 2 ≤ n := hN1.trans n1
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hL := log_pos hn1
  have hk0 : (0:ℝ) < k := by linarith
  have hfk : f k ≠ 0 := by
    intro h0; rw [h0] at r1; norm_num at r1; linarith
  have hZ : normalizedZ n ≠ 0 := by
    intro h0; rw [h0] at r3; norm_num at r3; linarith
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hA := prefactor_algebra (n := n) (k := k) (l := l) (K := ringKernel k l) (fk := f k)
    (fl := f l) (Z := normalizedZ n) (s := k/B n) (β := B n) (L := log n) hn0.ne'
    (by positivity) hB.ne' hL.ne' (by field_simp) hfk hZ (by positivity)
  have hQ := hq _ _ _ _ (r1.trans_lt hed) (r2.trans_lt hed) (r3.trans hed) (r4.trans_lt hed)
  have hKt : 0 ≤ ringKernel k l * tau n k := mul_nonneg (ringKernel_nonneg _ _) (tau_nonneg hB k)
  have hP : ringPrefactor n k l/n = ringKernel k l * tau n k *
      (2*(f k*(k/B n)^2*n*log n)^2*(f l/f k)/((1+(l:ℝ)/k)*
        (normalizedZ n*(n:ℝ)^2*log n^2/(8*π^2)))) := by
    unfold ringPrefactor tau; push_cast; exact hA
  rw [hP, ← mul_sub_one, abs_mul, abs_of_nonneg hKt]
  gcongr

theorem expected_core {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) :
    expectedRingCount n k l = ringPrefactor n k l/n * core n k l (fun _ => 1) := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have h : core n k l (fun _ => 1) = n * ((constrainedPair n k l) univ).toReal := by
    rw [← constrainedArea_mass hn, constrainedArea, Measure.smul_apply,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [h, expectedRingCount]; field_simp

/-- Central part of the kernel row, summed over a range containing the window. -/
theorem central_sum {k K : ℕ} (hk : 1 ≤ k) (hK : ∀ l, centralWindow k l → l < K) :
    |(∑ l ∈ Finset.range K, if centralWindow k l then ringKernel k l else 0) - 2| ≤
      12*exp (-(1/16)*sqrt k) := by
  obtain ⟨S, hS, hb⟩ := tail_real k hk
  have h1 := hS.add (hasSum_sum_of_ne_finset_zero
    (f := fun l => if centralWindow k l then ringKernel k l else 0) (s := Finset.range K)
    fun l hl => ite_eq_right fun hc => hl (Finset.mem_range.mpr (hK l hc)))
  have e : (fun l : ℕ => (if ¬centralWindow k l then ringKernel k l else 0) +
      (if centralWindow k l then ringKernel k l else 0)) = ringKernel k := by
    funext l; by_cases h : centralWindow k l <;> simp [h]
  rw [e] at h1
  have h2 := h1.unique (ringKernel_mass_two k)
  have h0 : 0 ≤ S := hS.nonneg fun l => by
    show (0:ℝ) ≤ if ¬centralWindow k l then ringKernel k l else 0
    by_cases h : centralWindow k l <;> simp [h, ringKernel_nonneg]
  rw [show (∑ l ∈ Finset.range K, if centralWindow k l then ringKernel k l else 0) - 2 = -S by
    linarith, abs_neg, abs_of_nonneg h0]
  exact hb
end CriticalFK.P85
