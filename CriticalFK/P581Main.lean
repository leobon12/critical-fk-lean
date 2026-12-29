import CriticalFK.P581Dichotomy

/-! P581: the witnesses of the main path alone: a singular core, a positive half, and a near link when
the label of a positive half returns to an end of the list (Lemma 11.1 (i), (ii), pp. 197--198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

theorem inner_zero : S20.windowInner 0 = 1 := by unfold S20.windowInner; norm_num

/-- An infinite central oscillation gives a large increment within one unit. -/
theorem near_singular {w : S20.TangentRecord} (h : w.oscillation 0 = ∞) (M : ℝ) :
    P580.Near w fun X t r P => ∃ (k : ℤ) (a : Fin 2), |(k:ℝ)| ≤ ⌈r⌉₊ ∧
      M * P < |((X (t+k) a - X t a : ℤ) : ℝ)| := by
  refine ⟨1, one_pos, ?_⟩
  have h0 : ENNReal.ofReal M < w.oscillation 0 := by rw [h]; exact ENNReal.ofReal_lt_top
  filter_upwards [(P580.continuous_osc 0).continuousAt.eventually_const_lt h0] with y hy X t r P hr hP hXy
  subst hXy
  simp only [S20.observeTangent, inner_zero, one_mul] at hy
  have h1 := (ENNReal.ofReal_lt_ofReal_iff'.1 hy).1
  rw [lt_div_iff₀ hP] at h1
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup (Finset.Icc (-⌈r⌉) ⌈r⌉)
    ⟨0, Finset.mem_Icc.2 ⟨by have := Int.ceil_nonneg (by linarith : 0 ≤ r); omega,
      Int.ceil_nonneg (by linarith)⟩⟩ (fun k => (Finset.univ : Finset (Fin 2)).sup fun a => (X (t+k) a - X t a).natAbs)
  obtain ⟨a,-,ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
    (fun a => (X (t+k) a - X t a).natAbs)
  rw [he, ha, P580.natAbs_real] at h1
  refine ⟨k,a,?_,h1⟩
  have h2 := abs_le.2 (Finset.mem_Icc.1 hk)
  have h3 : ((⌈r⌉₊ : ℕ) : ℤ) = ⌈r⌉ := Int.natCast_ceil_eq_ceil (by linarith)
  rw [← h3] at h2
  exact_mod_cast h2

theorem bit_sign (b : S21.Bit) : b.sign = S20.directionSign b.forward := by
  unfold S21.Bit.sign S20.directionSign; rfl

/-- A positive half passes the positive test on every shell in the range. -/
theorem positive_bit {X : S20.IntegerPath} {t : ℤ} {b : S21.Bit} {lo inner outer top A : ℝ}
    (h : ∀ m : ℕ, lo ≤ m → (m:ℝ) ≤ top → 0 < P580.incr X t b m) (h0 : 0 ≤ lo) (h1 : lo ≤ inner)
    (h2 : outer ≤ top) (hA : 0 ≤ A) : S21.PositiveBit X t b inner outer A := by
  intro u hu hu'
  have hu0 : 0 ≤ u := by exact_mod_cast h0.trans (h1.trans hu)
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hu0
  have := h m (by push_cast at hu; linarith) (by push_cast at hu'; linarith)
  unfold P580.incr at this
  rw [bit_sign]
  have h3 : (0:ℝ) < (X (t + S20.directionSign b.forward * (m:ℤ)) b.coordinate : ℝ) - X t b.coordinate := by
    exact_mod_cast this
  linarith

section Link
variable (z : FiniteBalancedSample)

theorem label_value {v : ℕ} (hv : v ≤ z.word.length) (i : Fin 2) :
    S21.endpointHeight (labelPath z) v i = (balancedTrace z.code).label v i := by
  have hp : (balancedTrace z.code).perimeter = z.1 := (P587.code_facts z.disk.1 z.disk.2).2.1
  have h := P580.main_path z (u := v) (by exact_mod_cast hv)
  unfold S21.endpointHeight labelPath SegmentTrace.label SegmentTrace.height SegmentTrace.floor
  rw [← h, hp]
  by_cases hi : i = 0
  · simp [hi]
  · have hi' : i = 1 := by omega
    subst hi'
    simp only [one_ne_zero, ite_false, ite_true]
    ring

theorem label_zero {v : ℕ} (hv : v ≤ z.word.length) :
    labelPath z v 0 = (balancedTrace z.code).height v := by
  simpa [S21.endpointHeight, SegmentTrace.label] using label_value z hv 0

theorem label_one {v : ℕ} (hv : v ≤ z.word.length) :
    labelPath z v 1 = -(balancedTrace z.code).floor v := by
  have := label_value z hv 1
  simp only [S21.endpointHeight, SegmentTrace.label, one_ne_zero, ite_false] at this
  omega

theorem end_width {u : ℕ} (hu : u ≤ z.word.length) :
    (balancedTrace z.code).floor u ≤ (balancedTrace z.code).height u + 1 := by
  have hv : F14.ValidWord (balancedTrace z.code).perimeter ((balancedTrace z.code).steps.map Prod.fst) := by
    rw [P574.trace_word]; exact P587.run_valid _ _ _ (P587.code_facts z.disk.1 z.disk.2).1
  have := P580.width _ hv (u := u) (by rw [P580.main_length]; exact hu)
  omega

/-- The label of a positive half which returns to an end of the list at time `u`. -/
theorem link {t u R₀ : ℕ} {P M : ℝ} (b : S21.Bit) (ht : t < z.word.length) (hu : u ≤ z.word.length)
    (hR : if b.forward then t + R₀ ≤ u else u + R₀ ≤ t)
    (hin : ∀ v : ℕ, (if b.forward then t + R₀ ≤ v ∧ v ≤ u else u ≤ v ∧ v + R₀ ≤ t) →
      (balancedTrace z.code).Inside ((balancedTrace z.code).label t b.coordinate) v ∨ v = u)
    (hc : min |(((balancedTrace z.code).height u - (balancedTrace z.code).label t b.coordinate : ℤ) : ℝ)|
      |(((balancedTrace z.code).label t b.coordinate - (balancedTrace z.code).floor u : ℤ) : ℝ)| < 1/2*P)
    (hown : ∀ m : ℕ, m ≤ R₀ → -P ≤ (P580.incr (labelPath z) t b m : ℝ))
    (hoth : ∀ m : ℕ, m ≤ R₀ → ∀ i, |((labelPath z (t + S20.directionSign b.forward * m) i -
      labelPath z t i : ℤ) : ℝ)| ≤ M*P)
    (hP : 2 ≤ P) (hw : (2*M+4)*P ≤ z.1) :
    ∃ j, ∀ A ≥ P, ∀ S < |(u:ℝ) - t|, S21.NearLink (labelPath z) t u b.coordinate j S A := by
  set T := balancedTrace z.code
  set H := T.label t b.coordinate with hH
  have hwt : (z.1:ℝ) ≤ 2 * ((T.height t - T.floor t : ℤ) + 1) := by
    exact_mod_cast P580.main_width z (u := t) (by rw [P580.main_length]; exact ht)
  have hwu : (T.floor u : ℝ) ≤ T.height u + 1 := by exact_mod_cast end_width z hu
  -- the walls
  have walls : ∀ v : ℕ, (if b.forward then t ≤ v ∧ v ≤ u else u ≤ v ∧ v ≤ t) →
      (H:ℝ) - P ≤ T.height v ∧ (T.floor v : ℝ) ≤ H + P := by
    intro v hv
    have hvl : v ≤ z.word.length := by split_ifs at hv <;> omega
    by_cases hfar : if b.forward then t + R₀ ≤ v else v + R₀ ≤ t
    · rcases hin v (by split_ifs at hv hfar ⊢ <;> exact ⟨by omega, by omega⟩) with hi | rfl
      · obtain ⟨h1,h2⟩ := hi
        have h1' : (T.floor v : ℝ) < H := by exact_mod_cast h1
        have h2' : (H : ℝ) < T.height v := by exact_mod_cast h2
        constructor <;> linarith
      · rcases min_lt_iff.1 hc with h1 | h1 <;> have h2 := abs_lt.1 h1 <;> push_cast at h2 <;>
          constructor <;> linarith [h2.1, h2.2]
    · obtain ⟨m,hm,hvm⟩ : ∃ m ≤ R₀, (v:ℤ) = t + S20.directionSign b.forward * m := by
        cases hf : b.forward <;> simp only [hf, ite_true, ite_false, Bool.false_eq_true] at hv hfar <;>
          simp only [S20.directionSign, ite_true, ite_false, Bool.false_eq_true]
        · exact ⟨t-v, by omega, by omega⟩
        · exact ⟨v-t, by omega, by omega⟩
      have h1 := hown m hm
      have h2 := hoth m hm
      unfold P580.incr at h1
      rw [← hvm] at h1 h2
      have h3 := h2 0
      have h4 := h2 1
      rw [label_zero z hvl, label_zero z ht.le] at h3
      rw [label_one z hvl, label_one z ht.le] at h4
      have h5 := abs_le.1 h3
      have h6 := abs_le.1 h4
      push_cast at h5 h6 hwt
      have hM : 0 ≤ M*P := (abs_nonneg _).trans h3
      by_cases hi : b.coordinate = 0
      · rw [hi, label_zero z hvl, label_zero z ht.le] at h1
        have hH' : H = T.height t := by rw [hH, hi]; simp [SegmentTrace.label]
        push_cast at h1
        rw [hH']
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
      · have hi' : b.coordinate = 1 := by omega
        rw [hi', label_one z hvl, label_one z ht.le] at h1
        have hH' : H = T.floor t := by rw [hH, hi']; simp [SegmentTrace.label]
        push_cast at h1
        rw [hH']
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  have hclose : ∃ j, |(H:ℝ) - T.label u j| ≤ P := by
    rcases min_lt_iff.1 hc with h1 | h1
    · refine ⟨0, ?_⟩
      push_cast at h1
      rw [abs_sub_comm]
      simp only [SegmentTrace.label, ite_true]
      linarith
    · refine ⟨1, ?_⟩
      push_cast at h1
      simp only [SegmentTrace.label, one_ne_zero, ite_false]
      linarith
  obtain ⟨j,hj⟩ := hclose
  refine ⟨j, fun A hA S hS => ⟨by simpa using hS, ?_, ?_⟩⟩
  · rw [label_value z ht.le, label_value z hu]
    exact hj.trans hA
  · rw [label_value z ht.le]
    intro v hv hv'
    have hv0 : 0 ≤ v := le_trans (le_min (by omega) (by omega)) hv
    obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le hv0
    have hb : if b.forward then t ≤ v ∧ v ≤ u else u ≤ v ∧ v ≤ t := by
      rcases min_le_iff.1 hv with h1 | h1 <;> rcases le_max_iff.1 hv' with h2 | h2 <;>
        split_ifs at hR ⊢ <;> omega
    have hvl : v ≤ z.word.length := by split_ifs at hb <;> omega
    obtain ⟨h1,h2⟩ := walls v hb
    rw [label_zero z hvl, label_one z hvl]
    push_cast
    constructor <;> linarith

end Link

end CriticalFK.P581
