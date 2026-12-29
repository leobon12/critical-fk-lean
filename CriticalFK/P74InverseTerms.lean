import CriticalFK.P74Kernel

/-! Termwise estimates for U3.inverseMoment: Taylor expansion of the inverse
power, likelihood ratios, and the bounds for one bridge and one face case. -/
noncomputable section
open Real Filter Set
open scoped Topology Classical
namespace CriticalFK.P74
open CriticalFK.S03

/-- Second order expansion of an inverse power, uniform on [-3/4,1]. -/
lemma rpow_taylor (a : ℝ) (ha : 0 < a) : ∃ K : ℝ, 0 < K ∧
    ∀ t : ℝ, -(3/4) ≤ t → t ≤ 1 → |(1+t)^(-a) - 1 + a*t| ≤ K*t^2 := by
  refine ⟨16*a^2*exp (4*a) + 4*a, by positivity, fun t h1 h2 => ?_⟩
  have hp : 0 < 1+t := by linarith
  have hu : log (1+t) ≤ t := by linarith [log_le_sub_one_of_pos hp]
  have hl : t - 4*t^2 ≤ log (1+t) := by
    have h := one_sub_inv_le_log_of_pos hp
    have : 1 - (1+t)⁻¹ = t - t^2/(1+t) := by field_simp; ring
    have h3 : t^2/(1+t) ≤ 4*t^2 := by
      rw [div_le_iff₀ hp]; nlinarith [sq_nonneg t]
    linarith
  have hL : |log (1+t)| ≤ 4*|t| := by
    rw [abs_le]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; constructor <;> nlinarith
    · rw [abs_of_nonpos h]; constructor <;> nlinarith
  have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith, h2⟩
  set z := log (1+t) * (-a) with hz
  have hzabs : |z| ≤ 4*a*|t| := by
    rw [hz, abs_mul, abs_neg, abs_of_pos ha]; nlinarith
  have hz4 : |z| ≤ 4*a := hzabs.trans (by nlinarith)
  have hexp : |exp z - 1 - z| ≤ |z|^2 * exp |z| := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z:ℂ) 2
    have e : Complex.exp (z:ℂ) - ∑ m ∈ Finset.range 2, (z:ℂ)^m/(m.factorial:ℂ) =
        ((exp z - 1 - z : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ, sub_sub]
    rw [e, Complex.norm_real, Complex.norm_real] at h
    simpa only [Real.norm_eq_abs] using h
  have h5 : |z|^2 * exp |z| ≤ 16*a^2*exp (4*a) * t^2 := by
    have : |z|^2 ≤ 16*a^2*t^2 := by
      calc |z|^2 ≤ (4*a*|t|)^2 := pow_le_pow_left₀ (abs_nonneg _) hzabs 2
        _ = _ := by rw [mul_pow, sq_abs]; ring
    calc _ ≤ (16*a^2*t^2) * exp (4*a) :=
          mul_le_mul this (exp_le_exp.mpr hz4) (exp_pos _).le (by positivity)
      _ = _ := by ring
  have h6 : |z + a*t| ≤ 4*a*t^2 := by
    rw [show z + a*t = a*(t - log (1+t)) by rw [hz]; ring, abs_mul, abs_of_pos ha,
      abs_of_nonneg (by linarith)]
    nlinarith
  rw [rpow_def_of_pos hp]
  calc |exp z - 1 + a*t| = |(exp z - 1 - z) + (z + a*t)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- Likelihood ratios over the whole range of retained perimeters. -/
lemma ratio_bound (hs : U3_smooth) (hf : ∀ p, 0 < f p) : ∃ R : ℝ, 0 < R ∧
    ∀ m j : ℕ, 1 ≤ m → (m:ℝ)/4 ≤ j → (j:ℝ) ≤ 2*m →
      |f j/f m - 1| ≤ R*(|(j:ℝ)-m|/m) := by
  obtain ⟨C₃, h3, H3⟩ := hs.2.2.1 (1/4) 2 (by norm_num) (by norm_num)
  obtain ⟨C₄, h4, H4⟩ := hs.2.2.2
  refine ⟨C₄ + 2*(C₃+1), by positivity, fun m j hm h1 h2 => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hq : 0 ≤ |(j:ℝ)-m|/m := by positivity
  by_cases h : |(j:ℝ)-m| ≤ (m:ℝ)/2
  · have := H4 m j hm h
    rw [mul_div_assoc] at this
    nlinarith
  · have h5 : 1/2 ≤ |(j:ℝ)-m|/m := by
      rw [le_div_iff₀ hm0]; linarith [not_le.mp h]
    have h6 := H3 m j hm (by linarith) h2
    have h7 : 0 < f j/f m := div_pos (hf j) (hf m)
    have : |f j/f m - 1| ≤ C₃+1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith

/-- The relative change of the inverse power. -/
def incr (a : ℝ) (m : ℕ) (e : PeelCase) : ℝ :=
  ((retainedPerimeter m e : ℝ)/m)^(-a) - 1

/-- One bridge case: linear term plus a quadratic error, weighted by f i. -/
lemma bridge_term {a K R : ℝ} (ha : 0 < a) (hK : 0 < K) (hR : 0 < R)
    (HK : ∀ t : ℝ, -(3/4) ≤ t → t ≤ 1 → |(1+t)^(-a) - 1 + a*t| ≤ K*t^2)
    (hf : ∀ p, 0 < f p)
    (HR : ∀ m j : ℕ, 1 ≤ m → (m:ℝ)/4 ≤ j → (j:ℝ) ≤ 2*m →
      |f j/f m - 1| ≤ R*(|(j:ℝ)-m|/m))
    {m i : ℕ} (hm : 4 ≤ m) (hi : 2*i+2 ≤ m) :
    peelProbability m (.bridge i) * incr a m (.bridge i) ≤
      (1/4)*f i*(a*((i+2)/m) + (K+R*(a+K))*((i+2)/m:ℝ)^2) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hi' : 2*(i:ℝ)+2 ≤ m := by exact_mod_cast hi
  have hj : ((m-i-2 : ℕ):ℝ) = m - i - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  set x : ℝ := (i+2)/m with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 3/4 := by rw [hx, div_le_iff₀ hm0]; linarith
  have hxm : x*m = i+2 := by rw [hx]; field_simp
  have hr := HR m (m-i-2) (by omega) (by rw [hj]; linarith) (by rw [hj]; linarith)
  rw [hj, show (m:ℝ)-i-2-m = -(i+2) by ring, abs_neg,
    abs_of_pos (show (0:ℝ) < i+2 by positivity), ← hx] at hr
  have hφ := HK (-x) (by linarith) (by linarith)
  have hin : incr a m (.bridge i) = (1 + -x)^(-a) - 1 := by
    simp only [incr, retainedPerimeter, hj]
    congr 2; rw [hx]; field_simp; ring
  have hge : 0 ≤ incr a m (.bridge i) := by
    rw [hin, sub_nonneg]
    exact one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [← hin] at hφ
  set φ := incr a m (.bridge i)
  set ρ := f (m-i-2)/f m with hρ
  have hρ0 : 0 < ρ := div_pos (hf _) (hf _)
  have h1 := abs_le.mp hφ
  have h2 := abs_le.mp hr
  have hφ1 : φ ≤ (a+K)*x := by nlinarith
  have hc : cStar ^ (-2:ℤ) = 1/8 := by
    rw [zpow_neg]; norm_cast; rw [P75.cStar_sq]; norm_num
  have hP : peelProbability m (.bridge i) ≤ (1/4)*f i*ρ := by
    simp only [peelProbability, hi, ↓reduceIte, hc]
    rw [mul_div_assoc, ← hρ]
    have : 0 < f i * ρ := mul_pos (hf i) hρ0
    split_ifs <;> nlinarith
  have hmain : ρ*φ ≤ a*x + (K+R*(a+K))*x^2 := by
    have e1 : ρ*φ ≤ (1+R*x)*φ := mul_le_mul_of_nonneg_right (by linarith) hge
    have e2 : R*x*φ ≤ R*x*((a+K)*x) := mul_le_mul_of_nonneg_left hφ1 (by positivity)
    nlinarith
  calc _ ≤ (1/4)*f i*ρ*φ := mul_le_mul_of_nonneg_right hP hge
    _ = (1/4)*f i*(ρ*φ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by have := hf i; positivity)

lemma face_term {a K R : ℝ} (ha : 0 < a) (hK : 0 < K) (hR : 0 < R)
    (HK : ∀ t : ℝ, -(3/4) ≤ t → t ≤ 1 → |(1+t)^(-a) - 1 + a*t| ≤ K*t^2)
    (hf : ∀ p, 0 < f p)
    (HR : ∀ m j : ℕ, 1 ≤ m → (m:ℝ)/4 ≤ j → (j:ℝ) ≤ 2*m →
      |f j/f m - 1| ≤ R*(|(j:ℝ)-m|/m))
    {m i : ℕ} (hm : 4 ≤ m) (hi1 : 1 ≤ i) (hi : 2*i+2 ≤ m) :
    peelProbability m (.face (i-1)) * incr a m (.face (i-1)) ≤
      (1/4)*f i*(-(a*((i-2)/m)) + (K+R*(a+K))*((i+2)/m:ℝ)^2) +
        (1/8)*|gTilde i - 2*f i| * ((1+R)*(a+K)*((i+2)/m)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hi' : 2*(i:ℝ)+2 ≤ m := by exact_mod_cast hi
  have hi0 : (1:ℝ) ≤ i := by exact_mod_cast hi1
  have hjn : m+(i-1)-1 = m+i-2 := by omega
  have hj : ((m+i-2 : ℕ):ℝ) = m + i - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set x : ℝ := (i+2)/m with hx
  set y : ℝ := (i-2)/m with hy
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 3/4 := by rw [hx, div_le_iff₀ hm0]; linarith
  have hyx : |y| ≤ x := by
    rw [hy, hx, abs_div, abs_of_pos hm0]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm0.le
  have hy' := abs_le.mp hyx
  have hr := HR m (m+i-2) (by omega) (by rw [hj]; linarith) (by rw [hj]; linarith)
  rw [hj, show (m:ℝ)+i-2-m = i-2 by ring] at hr
  have habs : |(i:ℝ)-2|/m = |y| := by rw [hy, abs_div, abs_of_pos hm0]
  rw [habs] at hr
  have hφ := HK y (by linarith) (by linarith)
  have hin : incr a m (.face (i-1)) = (1 + y)^(-a) - 1 := by
    simp only [incr, retainedPerimeter, hjn, hj]
    congr 2; rw [hy]; field_simp; ring
  rw [← hin] at hφ
  set φ := incr a m (.face (i-1))
  set ρ := f (m+i-2)/f m with hρ
  have hc : cStar ^ (-2:ℤ) = 1/8 := by
    rw [zpow_neg]; norm_cast; rw [P75.cStar_sq]; norm_num
  have hP : peelProbability m (.face (i-1)) = (1/8)*gTilde i*ρ := by
    simp only [peelProbability, hc, hjn, show i-1+1 = i by omega]
    rw [mul_div_assoc]
  have hy2 : y^2 ≤ x^2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hyx 2
  have hφ2 : |φ + a*y| ≤ K*x^2 := hφ.trans (mul_le_mul_of_nonneg_left hy2 hK.le)
  have hφ1 : |φ| ≤ (a+K)*x := by
    calc |φ| = |(φ+a*y) + -(a*y)| := by ring_nf
      _ ≤ |φ+a*y| + |a*y| := by rw [← abs_neg (a*y)]; exact abs_add_le _ _
      _ ≤ K*x^2 + a*x := by
        rw [abs_mul, abs_of_pos ha]
        exact add_le_add hφ2 (mul_le_mul_of_nonneg_left hyx ha.le)
      _ ≤ _ := by
        have := mul_nonneg (mul_pos hK hx0).le (show 0 ≤ 1-x by linarith)
        nlinarith
  have hr1 : |ρ-1| ≤ R*x := hr.trans (mul_le_mul_of_nonneg_left hyx hR.le)
  have hρ1 : |ρ| ≤ 1+R := by
    have := abs_le.mp hr1
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have e1 : (ρ-1)*φ ≤ R*(a+K)*x^2 := by
    calc _ ≤ |ρ-1| * |φ| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (R*x)*((a+K)*x) := mul_le_mul hr1 hφ1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : (gTilde i - 2*f i)*(ρ*φ) ≤ |gTilde i - 2*f i| * ((1+R)*(a+K)*x) := by
    calc _ ≤ |gTilde i - 2*f i| * (|ρ| * |φ|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ |gTilde i - 2*f i| * ((1+R)*((a+K)*x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hρ1 hφ1 (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = _ := by ring
  have e3 : φ ≤ -(a*y) + K*x^2 := by linarith [(abs_le.mp hφ2).2]
  have e4 : 2*f i*(φ + (ρ-1)*φ) ≤ 2*f i*(-(a*y) + (K+R*(a+K))*x^2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by have := hf i; positivity)
  rw [hP]
  calc (1/8)*gTilde i*ρ*φ = (1/8)*(2*f i*(φ + (ρ-1)*φ) + (gTilde i - 2*f i)*(ρ*φ)) := by ring
    _ ≤ (1/8)*(2*f i*(-(a*y) + (K+R*(a+K))*x^2) +
        |gTilde i - 2*f i| * ((1+R)*(a+K)*x)) := by gcongr
    _ = _ := by ring

end CriticalFK.P74
