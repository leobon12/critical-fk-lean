import CriticalFK.P33LLT
import CriticalFK.P33PrefixLaw

/-! Lower bounds, and the limit and the bound of the prefix likelihoods. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

lemma pairDensity_pos {t : ℝ} (ht : 0 < t) (x : ℝ × ℝ) : 0 < S12.cauchyPairDensity t x :=
  mul_pos (F05.cauchyDensity_pos _ _ (by positivity)) (F05.cauchyDensity_pos _ _ (by positivity))

lemma cauchyDensity_le {s : ℝ} (hs : 0 < s) (x : ℝ) : F05.cauchyDensity s x ≤ 1 / s := by
  unfold F05.cauchyDensity
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [Real.two_le_pi, sq_nonneg x, sq_nonneg s, mul_nonneg Real.pi_pos.le (sq_nonneg x)]

lemma pairDensity_le {a t : ℝ} (ha : 0 < a) (h : a ≤ t) (x : ℝ × ℝ) :
    S12.cauchyPairDensity t x ≤ 1 / a ^ 2 := by
  have ht : 0 < t := ha.trans_le h
  have h1 : ∀ y, F05.cauchyDensity (Real.pi * t / 2) y ≤ 1 / a := fun y => by
    refine (cauchyDensity_le (by positivity) y).trans ?_
    apply one_div_le_one_div_of_le ha
    nlinarith [Real.two_le_pi]
  calc _ ≤ 1 / a * (1 / a) := mul_le_mul (h1 _) (h1 _) (F05.cauchyDensity_pos _ _ (by positivity)).le
        (by positivity)
    _ = _ := by field_simp

lemma pairDensity_lower {a A : ℝ} (ha : 0 < a) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a A, ∀ x ∈ K, c ≤ S12.cauchyPairDensity t x := by
  rcases ((Icc a A) ×ˢ K).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun t ht x hx => ?_⟩
    have : (t, x) ∈ (Icc a A) ×ˢ K := ⟨ht, hx⟩
    rw [he] at this; exact this.elim
  · have hc : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => S12.cauchyPairDensity p.1 p.2) ((Icc a A) ×ˢ K) := by
      unfold S12.cauchyPairDensity F05.cauchyDensity
      refine ContinuousOn.mul ?_ ?_ <;>
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
        have : 0 < p.1 := ha.trans_le hp.1.1
        positivity
    obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod hK).exists_isMinOn hne hc
    exact ⟨_, pairDensity_pos (ha.trans_le hp.1.1) p.2, fun t ht x hx => hmin (show (t, x) ∈ _ from ⟨ht, hx⟩)⟩

theorem joint_mass_ge (h : LogTail w) {a A : ℝ} (ha : 0 < a) (hA : a < A)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ c P₀ : ℝ, 0 < c ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a A →
      ∀ z : S12.IntegerEndpoint, S12.scaledEndpoint P z ∈ K → c / P ^ 2 ≤ endMass w n z := by
  obtain ⟨c, hc, H⟩ := pairDensity_lower (A := A) ha hK
  obtain ⟨P₀, H0⟩ := joint_local_limit h ha hA (half_pos hc)
  refine ⟨c / 2, P₀, half_pos hc, fun P hP h1 n hn z hz => ?_⟩
  have h2 := (abs_lt.1 (H0 P hP h1 n hn z)).1
  have h3 := H _ hn _ hz
  rw [div_le_iff₀ (by positivity)]; linarith

lemma duration_sub {P : ℝ} {m n : ℕ} (hmn : m ≤ n) :
    duration P (n - m) = duration P n - duration P m := by
  unfold duration; rw [Nat.cast_sub hmn, sub_div]

lemma prefix_duration {P a A δ : ℝ} (hP : 1 < P) (hδ : 0 < δ) {m n : ℕ}
    (hn : duration P n ∈ Icc a A) (hm : (m : ℝ) ≤ (1 - δ) * n) :
    m ≤ n ∧ min δ 1 * a ≤ duration P (n - m) ∧ duration P (n - m) ≤ A := by
  have hp := peelingTime_pos hP
  have h0 : (0 : ℝ) ≤ n := by positivity
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := hm.trans (by nlinarith)
    exact_mod_cast this
  have hd0 : 0 ≤ duration P n := by unfold duration; positivity
  have hm0 : 0 ≤ duration P m := by unfold duration; positivity
  refine ⟨hmn, ?_, ?_⟩
  · rw [duration_sub hmn]
    have h1 : duration P m ≤ (1 - δ) * duration P n := by
      unfold duration; rw [← mul_div_assoc]; gcongr
    calc _ ≤ min δ 1 * duration P n := by
          have := lt_min hδ one_pos
          gcongr; exact hn.1
      _ ≤ δ * duration P n := by gcongr; exact min_le_left _ _
      _ ≤ _ := by linarith
  · rw [duration_sub hmn]; linarith [hn.2]

lemma scaled_sub (P : ℝ) (z y : S12.IntegerEndpoint) :
    S12.scaledEndpoint P (z - y) = S12.scaledEndpoint P z - S12.scaledEndpoint P y := by
  unfold S12.scaledEndpoint
  ext <;> simp [sub_div]

theorem prefix_likelihood_le (h : LogTail w) {a A : ℝ} (ha : 0 < a) (hA : a < A)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C P₀ : ℝ, 0 < C ∧ ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a A →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * n → ∀ z : S12.IntegerEndpoint, S12.scaledEndpoint P z ∈ K →
      ∀ y : S12.IntegerEndpoint, prefixLikelihood w m n z y ≤ C := by
  have hδ' : 0 < min δ 1 * a := mul_pos (lt_min hδ one_pos) ha
  obtain ⟨C, hC, H⟩ := h.joint_mass_le_all hδ'
  obtain ⟨c, P₀, hc, H0⟩ := joint_mass_ge h ha hA hK
  refine ⟨C / c, P₀, by positivity, fun P hP h1 n hn m hm z hz y => ?_⟩
  obtain ⟨_, h2, _⟩ := prefix_duration h1 hδ hn hm
  have h3 := H P h1 _ h2 (z - y)
  have h4 := H0 P hP h1 n hn z hz
  have hP0 : 0 < P ^ 2 := by positivity
  unfold prefixLikelihood
  calc _ ≤ (C / P ^ 2) / (c / P ^ 2) := by gcongr
    _ = C / c := by field_simp

theorem prefix_likelihood_limit (h : LogTail w) {a A : ℝ} (ha : 0 < a) (hA : a < A)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, duration P n ∈ Icc a A →
      ∀ m : ℕ, (m : ℝ) ≤ (1 - δ) * n → ∀ z : S12.IntegerEndpoint, S12.scaledEndpoint P z ∈ K →
      ∀ y : S12.IntegerEndpoint,
        |prefixLikelihood w m n z y -
          S12.cauchyPairDensity (duration P n - duration P m)
              (S12.scaledEndpoint P z - S12.scaledEndpoint P y) /
            S12.cauchyPairDensity (duration P n) (S12.scaledEndpoint P z)| < ε := by
  have hδ' : 0 < min δ 1 * a := mul_pos (lt_min hδ one_pos) ha
  have hδa : min δ 1 * a < A := by nlinarith [min_le_right δ 1]
  obtain ⟨c, hc, H⟩ := pairDensity_lower (A := A) ha hK
  set M := 1 / (min δ 1 * a) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set e := min (c / 2) (ε * c / (4 * (1 + M / c))) with he
  have he0 : 0 < e := by positivity
  obtain ⟨P₁, H1⟩ := joint_local_limit h ha hA he0
  obtain ⟨P₂, H2⟩ := joint_local_limit h hδ' hδa he0
  refine ⟨max P₁ P₂, fun P hP h1 n hn m hm z hz y => ?_⟩
  obtain ⟨hmn, h2, h3⟩ := prefix_duration h1 hδ hn hm
  have hP0 : 0 < P ^ 2 := by positivity
  have a1 := H1 P (le_of_max_le_left hP) h1 n hn z
  have a2 := H2 P (le_of_max_le_right hP) h1 (n - m) ⟨h2, h3⟩ (z - y)
  rw [duration_sub hmn, scaled_sub] at a2
  have a3 := H _ hn _ hz
  have a4 := pairDensity_le hδ' (by rw [← duration_sub hmn]; exact h2 :
    min δ 1 * a ≤ duration P n - duration P m) (S12.scaledEndpoint P z - S12.scaledEndpoint P y)
  have a5 := pairDensity_pos (by rw [← duration_sub hmn]; exact hδ'.trans_le h2 :
    0 < duration P n - duration P m) (S12.scaledEndpoint P z - S12.scaledEndpoint P y)
  have hrat : prefixLikelihood w m n z y =
      (P ^ 2 * endMass w (n - m) (z - y)) / (P ^ 2 * endMass w n z) := by
    unfold prefixLikelihood; rw [mul_div_mul_left _ _ hP0.ne']
  rw [hrat]
  set N := P ^ 2 * endMass w (n - m) (z - y)
  set D := P ^ 2 * endMass w n z
  set N' := S12.cauchyPairDensity (duration P n - duration P m)
    (S12.scaledEndpoint P z - S12.scaledEndpoint P y)
  set D' := S12.cauchyPairDensity (duration P n) (S12.scaledEndpoint P z)
  have hD' : 0 < D' := hc.trans_le a3
  have hD : c / 2 ≤ D := by linarith [(abs_lt.1 a1).1, min_le_left (c / 2) (ε * c / (4 * (1 + M / c)))]
  have hD0 : 0 < D := by linarith
  have e1 : N / D - N' / D' = ((N - N') - N' / D' * (D - D')) / D := by field_simp; ring
  rw [e1, abs_div, abs_of_pos hD0, div_lt_iff₀ hD0]
  have hr : N' / D' ≤ M / c := by gcongr
  have hr0 : 0 ≤ N' / D' := by positivity
  have h6 : |(N - N') - N' / D' * (D - D')| ≤ e + M / c * e := by
    refine (abs_sub _ _).trans (add_le_add a2.le ?_)
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul hr a1.le (abs_nonneg _) (by positivity)
  have h7 : e + M / c * e ≤ ε * c / 4 := by
    have : e * (4 * (1 + M / c)) ≤ ε * c := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  calc _ ≤ ε * c / 4 := h6.trans h7
    _ < ε * (c / 2) := by nlinarith [mul_pos hε hc]
    _ ≤ ε * D := by gcongr

end CriticalFK.P33
