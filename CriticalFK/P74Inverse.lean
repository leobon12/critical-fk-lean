import CriticalFK.P74InverseTerms
import CriticalFK.S03StatementsAnalytic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds

/-! U3.inverseMoment: the one-step inverse moment and the stopped hitting bound. -/
noncomputable section
open Real Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P74
open CriticalFK.S03

lemma one_le_log {m : ℕ} (hm : 4 ≤ m) : 1 ≤ log m := by
  rw [le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < m))]
  have : (4:ℝ) ≤ m := by exact_mod_cast hm
  linarith [exp_one_lt_d9]

/-- The two weighted sums of f over the bridge range. -/
lemma f_sums {C : ℝ} (hC : 0 < C)
    (hf : ∀ p : ℕ, f p ≤ C*log (p+2)/(p+1:ℝ)^2) {m n : ℕ} (hm : 4 ≤ m) (hn : 2*n ≤ m) :
    (∑ i ∈ Finset.range n, f i * ((i+2)/m:ℝ)^2) ≤ 4*C*(log m/m) ∧
    (∑ i ∈ Finset.range n, f i) ≤ 2*C*log m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl := one_le_log hm
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
  constructor
  · have h : ∀ i ∈ Finset.range n, f i * ((i+2)/m:ℝ)^2 ≤ 4*C*log m/m^2 := by
      intro i hi
      have hi := Finset.mem_range.mp hi
      have him : (i:ℝ)+2 ≤ m := by exact_mod_cast (by omega : i+2 ≤ m)
      have hlog : log ((i:ℝ)+2) ≤ log m := log_le_log (by positivity) him
      have h1 : f i ≤ C*log m/(i+1:ℝ)^2 := (hf i).trans (by gcongr)
      have h2 : ((i:ℝ)+2)^2 ≤ 4*(i+1)^2 := by nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      calc _ ≤ C*log m/(i+1:ℝ)^2 * ((4*(i+1)^2)/m^2) := by
            rw [div_pow]; gcongr
        _ = _ := by field_simp
    calc _ ≤ ∑ i ∈ Finset.range n, 4*C*log m/m^2 := Finset.sum_le_sum h
      _ = n*(4*C*log m/m^2) := by simp
      _ ≤ m*(4*C*log m/m^2) := by gcongr
      _ = _ := by field_simp
  · have h : ∀ i ∈ Finset.range n, f i ≤ C*((i:ℝ)+1)⁻¹ := by
      intro i _
      have h1 : log ((i:ℝ)+2) ≤ i+1 := by
        linarith [log_le_sub_one_of_pos (show (0:ℝ) < i+2 by positivity)]
      calc f i ≤ C*log (i+2)/(i+1:ℝ)^2 := hf i
        _ ≤ C*(i+1)/(i+1:ℝ)^2 := by gcongr
        _ = _ := by field_simp
    have hh : ∑ i ∈ Finset.range n, ((i:ℝ)+1)⁻¹ ≤ 1 + log m := by
      have h2 := harmonic_le_one_add_log n
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
        Rat.cast_one, Nat.cast_add, Nat.cast_one] at h2
      refine h2.trans ?_
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp; linarith
      · gcongr
    calc _ ≤ ∑ i ∈ Finset.range n, C*((i:ℝ)+1)⁻¹ := Finset.sum_le_sum h
      _ = C*∑ i ∈ Finset.range n, ((i:ℝ)+1)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ C*(1+log m) := by gcongr
      _ ≤ _ := by nlinarith

/-- Weights vanish outside the bridge range and retained perimeters are comparable to m. -/
lemma retained_or_zero {m : ℕ} (hm : 4 ≤ m) (e : PeelCase) :
    peelProbability m e = 0 ∨ (m:ℝ)/4 ≤ retainedPerimeter m e := by
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  cases e with
  | bridge i =>
    by_cases h : 2*i+2 ≤ m
    · right
      have h' : 2*(i:ℝ)+2 ≤ m := by exact_mod_cast h
      simp only [retainedPerimeter]
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; linarith
    · left; simp [peelProbability, h]
  | face k =>
    right
    simp only [retainedPerimeter]
    have : ((m-1 : ℕ):ℝ) ≤ ((m+k-1 : ℕ):ℝ) := by exact_mod_cast (by omega : m-1 ≤ m+k-1)
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this; linarith

lemma moment_summable (hk : U3_peelingKernel) {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 4 ≤ m) :
    Summable (fun e : PeelCase => peelProbability m e*(retainedPerimeter m e:ℝ)^(-a)) := by
  have h0 := (hk.1 m (by omega)).1
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine Summable.of_nonneg_of_le
    (fun e => mul_nonneg (h0 e) (rpow_nonneg (Nat.cast_nonneg _) _)) (fun e => ?_)
    ((hk.1 m (by omega)).2.1.summable.mul_right (((m:ℝ)/4)^(-a)))
  rcases retained_or_zero hm e with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity) h (by linarith)) (h0 e)

lemma moment_term {a : ℝ} {m : ℕ} (hm : 4 ≤ m) (e : PeelCase) :
    peelProbability m e*(retainedPerimeter m e:ℝ)^(-a) =
      (m:ℝ)^(-a)*(peelProbability m e + peelProbability m e*incr a m e) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : (0:ℝ) < (m:ℝ)^(-a) := rpow_pos_of_pos hm0 _
  rw [incr, div_rpow (Nat.cast_nonneg _) hm0.le]
  field_simp
  ring

/-- Only the finitely many bridge cases and the matching faces contribute positively. -/
lemma incr_sum_le (hk : U3_peelingKernel) {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 4 ≤ m)
    (hs : Summable (fun e => peelProbability m e*incr a m e)) :
    (∑' e, peelProbability m e*incr a m e) ≤
      (∑ i ∈ Finset.range (m/2), peelProbability m (.bridge i)*incr a m (.bridge i)) +
      ∑ i ∈ Finset.range (m/2-1), peelProbability m (.face i)*incr a m (.face i) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [← caseEquiv.tsum_eq (fun e => peelProbability m e*incr a m e)]
  have hs' := caseEquiv.summable_iff.mpr hs
  have h := Summable.sum_le_tsum ((Finset.range (m/2)).disjSum (Finset.range (m/2-1)))
    (f := fun u => -(peelProbability m (caseEquiv u)*incr a m (caseEquiv u))) ?_ hs'.neg
  · rw [tsum_neg, Finset.sum_neg_distrib, Finset.sum_disjSum] at h
    exact neg_le_neg_iff.mp h
  · rintro (i | k) hi
    · have hi' : ¬ 2*i+2 ≤ m := by
        intro h; apply hi; simp only [Finset.inl_mem_disjSum, Finset.mem_range]; omega
      simp [caseEquiv, peelProbability, hi']
    · have hk1 : 1 ≤ k := by
        by_contra h; apply hi; simp only [Finset.inr_mem_disjSum, Finset.mem_range]; omega
      rw [neg_nonneg]
      refine mul_nonpos_of_nonneg_of_nonpos ((hk.1 m (by omega)).1 _) ?_
      change ((retainedPerimeter m (.face k) : ℝ)/m)^(-a) - 1 ≤ 0
      rw [sub_nonpos]
      apply rpow_le_one_of_one_le_of_nonpos _ (by linarith)
      rw [one_le_div hm0]
      exact_mod_cast (show m ≤ m+k-1 by omega)

theorem one_step (hk : U3_peelingKernel) (hs : U3_smooth) (hc : U3_criticalDisk)
    {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 4 ≤ m →
      (∑' e : PeelCase, peelProbability m e*(retainedPerimeter m e:ℝ)^(-a)) ≤
        (m:ℝ)^(-a)*(1+C*log m/m) := by
  have hf : ∀ p, 0 < f p := fun p => (hc.1 p).2.2
  obtain ⟨K, hK, HK⟩ := rpow_taylor a ha
  obtain ⟨R, hR, HR⟩ := ratio_bound hs hf
  obtain ⟨_, C, _, hC, hfC⟩ := hc.2.2.1
  set E : ℝ := ∑' i : ℕ, (i:ℝ)*|gTilde i-2*f i| with hE
  have hE0 : 0 ≤ E := tsum_nonneg fun i => by positivity
  set J : ℝ := K+R*(a+K) with hJ
  set Q : ℝ := (1+R)*(a+K) with hQ
  have hJ0 : 0 < J := by positivity
  have hQ0 : 0 < Q := by positivity
  refine ⟨2*J*C*2 + 2*a*C*2 + Q*E, by positivity, fun m hm => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl := one_le_log hm
  have hMs := moment_summable hk ha hm
  have hP := (hk.1 m (by omega)).2.1
  have hpow : (0:ℝ) < (m:ℝ)^(-a) := rpow_pos_of_pos hm0 _
  have hIs : Summable (fun e => peelProbability m e*incr a m e) := by
    have h := (hMs.mul_left ((m:ℝ)^(-a))⁻¹).sub hP.summable
    refine h.congr fun e => ?_
    rw [moment_term hm e]; field_simp; ring
  have hsum : (∑' e : PeelCase, peelProbability m e*(retainedPerimeter m e:ℝ)^(-a)) =
      (m:ℝ)^(-a)*(1 + ∑' e, peelProbability m e*incr a m e) := by
    simp_rw [moment_term hm]
    rw [tsum_mul_left, hP.summable.tsum_add hIs, hP.tsum_eq]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hpow.le
  refine (incr_sum_le hk ha hm hIs).trans ?_
  obtain ⟨hS1, hS2⟩ := f_sums hC (fun p => (hfC p).2) hm (show 2*(m/2) ≤ m by omega)
  -- each bridge is paired with the face of the same index
  have hface : (∑ i ∈ Finset.range (m/2-1), peelProbability m (.face i)*incr a m (.face i)) =
      ∑ i ∈ Finset.range (m/2),
        if i = 0 then 0 else peelProbability m (.face (i-1))*incr a m (.face (i-1)) := by
    obtain ⟨n, hn⟩ : ∃ n, m/2 = n+1 := ⟨m/2-1, by omega⟩
    rw [hn, Finset.sum_range_succ']; simp
  rw [hface, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ Finset.range (m/2),
      peelProbability m (.bridge i)*incr a m (.bridge i) +
        (if i = 0 then 0 else peelProbability m (.face (i-1))*incr a m (.face (i-1))) ≤
      J*(f i*((i+2)/m:ℝ)^2) + (a/m)*f i + (Q/m)*((i:ℝ)*|gTilde i-2*f i|) := by
    intro i hi
    have hi2 : 2*i+2 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hb := bridge_term ha hK hR HK hf HR hm hi2
    have hfi := hf i
    have hx2 : 0 ≤ f i*((i+2)/m:ℝ)^2 := by positivity
    by_cases h0 : i = 0
    · subst h0
      simp only [↓reduceIte, add_zero]
      refine hb.trans ?_
      have e1 : (1/4)*f 0*(a*(((0:ℕ):ℝ)+2)/m) ≤ (a/m)*f 0 := by
        have : 0 < a/m*f 0 := by positivity
        have e : (1/4)*f 0*(a*(((0:ℕ):ℝ)+2)/m) = (1/2)*(a/m*f 0) := by push_cast; ring
        rw [e]; linarith
      have : 0 ≤ J*(f 0*((((0:ℕ):ℝ)+2)/m)^2) := by positivity
      have e2 : (Q/m)*(((0:ℕ):ℝ)*|gTilde 0-2*f 0|) = 0 := by push_cast; ring
      rw [e2, mul_add, ← mul_div_assoc a, add_zero]
      nlinarith
    · rw [ite_eq_right h0]
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr h0
      have hi1' : (1:ℝ) ≤ i := by exact_mod_cast hi1
      have hfc := face_term ha hK hR HK hf HR hm hi1 hi2
      have hD : (1/8)*|gTilde i-2*f i| * (Q*((i+2)/m)) ≤ (Q/m)*((i:ℝ)*|gTilde i-2*f i|) := by
        have : 0 ≤ (Q/m)*|gTilde i-2*f i| := by positivity
        calc _ = ((Q/m)*|gTilde i-2*f i|) * ((i+2)/8) := by ring
          _ ≤ ((Q/m)*|gTilde i-2*f i|) * i := mul_le_mul_of_nonneg_left (by linarith) this
          _ = _ := by ring
      have hcancel : (1/4)*f i*(a*((i+2)/m) + J*((i+2)/m:ℝ)^2) +
          (1/4)*f i*(-(a*((i-2)/m)) + J*((i+2)/m:ℝ)^2) =
          (a/m)*f i + (1/2)*(J*(f i*((i+2)/m:ℝ)^2)) := by ring
      have := mul_nonneg hJ0.le hx2
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hS3 : ∑ i ∈ Finset.range (m/2), (i:ℝ)*|gTilde i-2*f i| ≤ E :=
    hs.2.1.sum_le_tsum _ fun i _ => by positivity
  calc _ ≤ J*(4*C*(log m/m)) + (a/m)*(2*C*log m) + (Q/m)*(E*log m) := by
        gcongr
        exact hS3.trans (le_mul_of_one_le_right hE0 hl)
    _ ≤ _ := by
        have : 0 ≤ a*C*(log m/m) := by positivity
        have e : (2*J*C*2 + 2*a*C*2 + Q*E)*log m/m =
          J*(4*C*(log m/m)) + (a/m)*(2*C*log m) + (Q/m)*(E*log m) + 2*(a*C*(log m/m)) := by
          ring
        rw [e]; linarith

/-- Iteration of the one-step bound up to the stopping time. -/
theorem hitting_le (hk : U3_peelingKernel) {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (H : ∀ m : ℕ, 4 ≤ m →
      (∑' e : PeelCase, peelProbability m e*(retainedPerimeter m e:ℝ)^(-a)) ≤
        (m:ℝ)^(-a)*(1+C*log m/m)) {s : ℝ} (hs : 4 ≤ s) (T : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      hittingMass s T m ≤ ENNReal.ofReal ((1+C*log s/s)^T*(s/m)^a) := by
  have hs0 : 0 < s := by linarith
  have hls : 0 ≤ log s := log_nonneg (by linarith)
  have hG : 1 ≤ 1+C*log s/s := le_add_of_nonneg_right (by positivity)
  have hsmall : ∀ (T m : ℕ), 1 ≤ m → (m:ℝ) < s →
      1 ≤ ENNReal.ofReal ((1+C*log s/s)^T*(s/m)^a) := by
    intro T m hm h
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hG)
      (one_le_rpow ((one_le_div hm0).mpr h.le) ha.le))
  induction T with
  | zero =>
    intro m hm
    simp only [hittingMass]
    split_ifs with h
    · exact hsmall 0 m hm h
    · exact zero_le
  | succ T ih =>
    intro m hm
    simp only [hittingMass]
    split_ifs with h
    · exact hsmall (T+1) m hm h
    have hsm : s ≤ m := not_lt.mp h
    have hm4 : 4 ≤ m := by exact_mod_cast hs.trans hsm
    have hm0 : (0:ℝ) < m := by linarith
    set G := 1+C*log s/s
    have hP0 := (hk.1 m hm).1
    rw [kernel_tsum m]
    have hterm : ∀ e, ENNReal.ofReal (peelProbability m e) *
        hittingMass s T (retainedPerimeter m e) ≤
        ENNReal.ofReal (G^T*s^a*(peelProbability m e*(retainedPerimeter m e:ℝ)^(-a))) := by
      intro e
      rcases retained_or_zero hm4 e with h0 | h0
      · simp [h0]
      · have hr0 : (0:ℝ) < retainedPerimeter m e := by linarith
        have hr1 : 1 ≤ retainedPerimeter m e := by exact_mod_cast hr0
        refine (mul_le_mul_right (ih _ hr1) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (hP0 e), div_rpow hs0.le hr0.le, rpow_neg hr0.le]
        congr 1; ring
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    have hGT : 0 ≤ G^T*s^a := by positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun e => mul_nonneg hGT (mul_nonneg (hP0 e) (rpow_nonneg (Nat.cast_nonneg _) _)))
      ((moment_summable hk ha hm4).mul_left _), tsum_mul_left]
    apply ENNReal.ofReal_le_ofReal
    have he : exp 1 ≤ s := by linarith [exp_one_lt_d9]
    have hmono : log m/m ≤ log s/s :=
      log_div_self_antitoneOn he (he.trans hsm) hsm
    have hpow : (0:ℝ) ≤ (m:ℝ)^(-a) := rpow_nonneg hm0.le _
    calc _ ≤ G^T*s^a*((m:ℝ)^(-a)*(1+C*log m/m)) := mul_le_mul_of_nonneg_left (H m hm4) hGT
      _ ≤ G^T*s^a*((m:ℝ)^(-a)*G) := by
          have : C*log m/m ≤ C*log s/s := by
            rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmono hC.le
          gcongr
          exact add_le_add le_rfl this
      _ = _ := by rw [div_rpow hs0.le hm0.le, rpow_neg hm0.le, pow_succ]; ring

/-- U3.inverseMoment. -/
theorem U3_inverseMoment_of (hk : CriticalFK.S03.U3_peelingKernel)
    (hs : CriticalFK.S03.U3_smooth) (hc : CriticalFK.S03.U3_criticalDisk) :
    CriticalFK.S03.U3_inverseMoment := by
  intro a ha
  obtain ⟨C, hC, H⟩ := one_step hk hs hc ha
  refine ⟨C+exp C, 4, by positivity, le_rfl, fun m hm => ⟨moment_summable hk ha hm, ?_⟩, ?_⟩
  · refine (H m hm).trans ?_
    have := one_le_log hm
    have : (0:ℝ) ≤ (m:ℝ)^(-a) := rpow_nonneg (Nat.cast_nonneg _) _
    have := exp_pos C
    gcongr
    linarith
  · intro p T s hs4 hsp hT
    have hs4 : (4:ℝ) ≤ s := by exact_mod_cast hs4
    have hs0 : 0 < s := by linarith
    have hls : 0 < log s := log_pos (by linarith)
    have hp : 1 ≤ p := by
      have : (0:ℝ) < p := by linarith
      exact_mod_cast this
    refine (hitting_le hk ha hC H hs4 T p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (1+C*log s/s)^T ≤ exp C := by
      have h2 : 1+C*log s/s ≤ exp (C*log s/s) := by linarith [add_one_le_exp (C*log s/s)]
      calc _ ≤ exp (C*log s/s)^T := pow_le_pow_left₀ (by positivity) h2 T
        _ = exp (T*(C*log s/s)) := by rw [← exp_nat_mul]
        _ ≤ exp C := by
          apply exp_le_exp.mpr
          calc _ ≤ (s/log s)*(C*log s/s) := by gcongr
            _ = C := by field_simp
    have h3 : 0 ≤ (s/p)^a := rpow_nonneg (by positivity) _
    exact mul_le_mul_of_nonneg_right (by linarith) h3

end CriticalFK.P74
#print axioms CriticalFK.P74.U3_inverseMoment_of
