import CriticalFK.P85Density
import CriticalFK.P85Lattice

/-! Uniform convergence of the constrained lattice sum on compact perimeter windows. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03

theorem product_error {x y p q' q g C D e : ℝ} (h1 : |x-p| ≤ e) (h2 : |y-q'| ≤ e)
    (h3 : |q'-q| ≤ e) (hp0 : 0 ≤ p) (hp : p ≤ D) (hq0 : 0 ≤ q) (hq : q ≤ D) (hg : |g| ≤ C)
    (he : e ≤ 1) : |x*y*g - g*p*q| ≤ C*(e*(3*D+2)) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans h1
  have hD : 0 ≤ D := hq0.trans hq
  have hyq : |y-q| ≤ 2*e := by
    have := abs_sub_le y q' q; linarith
  have hx : |x| ≤ D+1 := by
    have := abs_le.mp h1; rw [abs_le]; constructor <;> linarith
  have e1 : x*y*g - g*p*q = g*(x*(y-q) + q*(x-p)) := by ring
  rw [e1, abs_mul]
  have h4 : |x*(y-q) + q*(x-p)| ≤ e*(3*D+2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    have a1 : |x| * |y-q| ≤ (D+1)*(2*e) := by gcongr
    have a2 : q*|x-p| ≤ D*e := by gcongr
    linarith
  gcongr
  exact (abs_nonneg _).trans hg

/-- Geometry of the windows: l/B is close to k/B, and k+l is negligible against n. -/
theorem window_geometry {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      0 < B n ∧ |(l:ℝ)/B n - k/B n| ≤ δ ∧ a/2 ≤ (l:ℝ)/B n ∧ (l:ℝ)/B n ≤ 2*b ∧
      ((k+l:ℕ):ℝ)/(2*(n:ℝ)) ≤ δ ∧ 1/(n:ℝ) ≤ δ := by
  have hb := ha.trans hab
  set e : ℝ := min (1/2) (δ/b) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1/2 := min_le_left _ _
  have he2 : e*b ≤ δ := by rw [← le_div_iff₀ hb]; exact min_le_right _ _
  obtain ⟨N₁, h2, h₁⟩ := window_large (b := b) ha (1/e^4)
  obtain ⟨N₂, h₂⟩ := eventually_atTop.mp (P70.B_div_tendsto.eventually
    (gt_mem_nhds (show (0:ℝ) < δ/(2*b) by positivity)))
  obtain ⟨N₃, h₃⟩ := exists_nat_gt (1/δ)
  refine ⟨max N₁ (max N₂ N₃), h2.trans (le_max_left _ _), fun n k l hn hw hc => ?_⟩
  obtain ⟨hk, hB⟩ := h₁ n k ((le_max_left _ _).trans hn) hw
  have hn2 := h₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn3 : (N₃:ℝ) ≤ n := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) (h₃.trans_le hn3)
  have hr := central_ratio he0 hk hc
  have hr' := abs_le.mp hr
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hka := (le_div_iff₀ hB).mp hw.1
  have hkb := (div_le_iff₀ hB).mp hw.2
  refine ⟨hB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hB, div_le_iff₀ hB]
    calc |(l:ℝ)-k| ≤ e*k := hr
      _ ≤ e*(b*B n) := by gcongr
      _ = (e*b)*B n := by ring
      _ ≤ δ*B n := by gcongr
  · rw [le_div_iff₀ hB]; nlinarith
  · rw [div_le_iff₀ hB]; nlinarith
  · rw [div_lt_div_iff₀ hn0 (by positivity)] at hn2
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ hn0]
    have := (div_lt_iff₀ hδ).mp (h₃.trans_le hn3)
    linarith

theorem test_bound {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) {a : ℝ}
    (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc a b, ∀ v, |ψ (s, clip v)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hψ.mono (show Icc a b ×ˢ Icc (0:ℝ) 1 ⊆ Ioi 0 ×ˢ Icc 0 1 from
      fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, hp.2⟩))
  exact ⟨max C 1, le_max_right _ _, fun s hs v =>
    (hC (s, clip v) ⟨hs, clip_mem v⟩).trans (le_max_left _ _)⟩

theorem core_uniform (h : U3_scaling) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Ioi 0 ×ˢ Icc 0 1)) {eps : ℝ} (heps : 0 < eps) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n k l : ℕ, N ≤ n → scaleWindow a b n k → centralWindow k l →
      |core n k l (fun j => ψ (k/B n, clip (j/(2*n)))) -
        ∫ v in (0:ℝ)..1, dens ψ (k/B n) v| ≤ eps := by
  have hb := ha.trans hab
  obtain ⟨C, hC1, hC⟩ := test_bound hψ ha b
  set D : ℝ := 2/(a/2)^2 with hD
  have hD0 : 0 < D := by positivity
  have hdD : ∀ s y : ℝ, a/2 ≤ s → d s y ≤ D := fun s y hs =>
    (d_le (by linarith) y).trans (by rw [hD]; gcongr)
  set e : ℝ := min 1 (eps/(4*C*(3*D+2))) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : C*(e*(3*D+2)) ≤ eps/4 := by
    have : e ≤ eps/(4*C*(3*D+2)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨δ₁, hδ₁, hd⟩ := uniform_modulus d_continuousOn (half_pos ha) (2*b) 3 e he0
  obtain ⟨δ₂, hδ₂, hG⟩ := uniform_modulus (dens_continuousOn hψ) ha b 3 (eps/6) (by positivity)
  obtain ⟨N₁, -, h₁⟩ := h.1 a b e ha hab he0
  obtain ⟨N₂, hN₂, h₂⟩ := window_geometry (δ := min 1 (min δ₁ δ₂)/2) ha hab (by positivity)
  refine ⟨max N₁ N₂, hN₂.trans (le_max_right _ _), fun n k l hn hw hc => ?_⟩
  obtain ⟨-, -, -, hpk, hpl⟩ := h₁ n k l ((le_max_left _ _).trans hn) hw hc
  obtain ⟨hB, g1, g2, g3, g4, g5⟩ := h₂ n k l ((le_max_right _ _).trans hn) hw hc
  have hn2 : 2 ≤ n := (hN₂.trans (le_max_right _ _)).trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have m1 : min 1 (min δ₁ δ₂) ≤ 1 := min_le_left _ _
  have m2 : min 1 (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min 1 (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have m0 : 0 < min 1 (min δ₁ δ₂) := by positivity
  set s : ℝ := k/B n with hs
  set r : ℕ := k%2 with hr
  have hr1 : r ≤ 1 := by omega
  have hsI : s ∈ Icc a b := hw
  have hs0 : 0 < s := ha.trans_le hsI.1
  have hkl0 : (0:ℝ) ≤ ((k+l:ℕ):ℝ)/(2*(n:ℝ)) := by positivity
  have hR := riemann_parity (dens_continuous hψ hs0) (fun v hv => dens_nonpos ψ s hv)
    (fun v hv => dens_ge_one ψ s hv) (by omega : 1 ≤ n) hr1 (w := eps/6)
    fun x y hx hy hxy => hG s s x y hsI hsI hx hy (by simpa) (by linarith)
  have hterm : ∀ i ∈ Finset.range (n+1),
      |(n:ℝ) * (volumeMass k (2*i+r : ℕ) * volumeMass l (remainingVolume n k l - (2*i+r : ℕ)) *
          ψ (s, clip (((2*i+r:ℕ):ℝ)/(2*n)))) - 1/(n:ℝ) * dens ψ s (((2*i+r:ℕ):ℝ)/(2*n))|
        ≤ 1/(n:ℝ)*(eps/4) := by
    intro i hi
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set j : ℕ := 2*i+r with hj
    have hjn : j ≤ 2*n+1 := by omega
    have hp1 := hpk (j:ℤ) (by omega)
    have hp2 := hpl (remainingVolume n k l - j) (by unfold remainingVolume; omega)
    set v : ℝ := (j:ℝ)/(2*n) with hv
    have hv0 : 0 ≤ v := by positivity
    have hv2 : v ≤ 2 := by
      rw [hv, div_le_iff₀ (by positivity)]
      have : (j:ℝ) ≤ 2*n+1 := by exact_mod_cast hjn
      have : (2:ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hw' : ((remainingVolume n k l - j : ℤ):ℝ)/(2*(n:ℝ)) = 1-v-((k+l:ℕ):ℝ)/(2*(n:ℝ)) := by
      unfold remainingVolume; rw [hv]; push_cast; field_simp; ring
    rw [hw'] at hp2
    have hp1' : |(n:ℝ)*volumeMass k j - d s v| ≤ e := by simpa using hp1
    have hq : |d (l/B n) (1-v-((k+l:ℕ):ℝ)/(2*(n:ℝ))) - d s (1-v)| ≤ e := by
      refine hd _ _ _ _ ⟨g2, g3⟩ ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) ?_
      rw [show 1-v-((k+l:ℕ):ℝ)/(2*(n:ℝ)) - (1-v) = -(((k+l:ℕ):ℝ)/(2*(n:ℝ))) by ring,
        abs_neg, abs_of_nonneg hkl0]
      linarith
    have hpe := product_error hp1' hp2 hq (d_nonneg _ _) (hdD s v (by linarith [hsI.1]))
      (d_nonneg _ _) (hdD s (1-v) (by linarith [hsI.1])) (hC s hsI v) he1
    have e1 : (n:ℝ) * (volumeMass k j * volumeMass l (remainingVolume n k l - j) * ψ (s, clip v))
        - 1/(n:ℝ) * dens ψ s v = 1/(n:ℝ) * ((n:ℝ)*volumeMass k j *
          ((n:ℝ)*volumeMass l (remainingVolume n k l - j)) * ψ (s, clip v) -
          ψ (s, clip v) * d s v * d s (1-v)) := by
      unfold dens; field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 1/(n:ℝ))]
    gcongr
    exact hpe.trans he2
  rw [core_parity]
  have hS := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
  have hS2 : ((n+1:ℕ):ℝ)*(1/(n:ℝ)*(eps/4)) ≤ eps/2 := by
    have : ((n+1:ℕ):ℝ)*(1/(n:ℝ)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hn0]; push_cast
      have : (2:ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    nlinarith
  have := abs_sub_le (∑ i ∈ Finset.range (n+1), (n:ℝ) * (volumeMass k (2*i+r : ℕ) *
    volumeMass l (remainingVolume n k l - (2*i+r : ℕ)) * ψ (s, clip (((2*i+r:ℕ):ℝ)/(2*n)))))
    (∑ i ∈ Finset.range (n+1), 1/(n:ℝ) * dens ψ s (((2*i+r:ℕ):ℝ)/(2*n)))
    (∫ v in (0:ℝ)..1, dens ψ s v)
  linarith
end CriticalFK.P85
