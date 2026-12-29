import CriticalFK.P1434Words
import CriticalFK.P162Tails
import CriticalFK.P442Factors
import CriticalFK.P388Params

/-! P1434: rings with both perimeters at least `ε p` have raw mass at least `Λ / budget p`, with
`Λ` as large as we like when `ε` is small. So a stopped word has two of them in every block of
`h` times its budget, except on words of small mass. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1434
open F14 S19 S08

/-- Rings with outer and inner number of bases between `m` and `8m`. -/
def Big (m : ℝ) : Set Step :=
  {a | ∃ s runs, a = .face s runs ∧ m ≤ runs.length ∧ m ≤ (runs.sum : ℝ) ∧
    (runs.length : ℝ) ≤ 8*m ∧ (runs.sum : ℝ) ≤ 8*m}

/-- Atoms with a prescribed nonnegative increment are big rings or badly balanced rings. -/
theorem range_split {ε p : ℝ} {N : ℕ} (hN : 2*(ε*p) ≤ N) (hNp : (2*N+2 : ℝ) ≤ 7*ε*p) :
    ∑ n ∈ Finset.Ico N (2*N), P509.mv (.left, (n:ℤ)) ≤
      (∑' a : Step, if a ∈ Big (ε*p) then rawAtom a else 0) +
      ∑' a : Step, if a ∈ P580.BadStep (2*N+1) (7*ε) ε p then rawAtom a else 0 := by
  simp_rw [← P509.marks_sum]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h : ∃ n ∈ Finset.Ico N (2*N), forgetStep a = (.left, (n:ℤ))
  swap
  · push Not at h
    rw [Finset.sum_eq_zero fun n hn => ite_eq_right (h n hn)]
    exact zero_le
  obtain ⟨n, hn, ha⟩ := h
  have h1 : (∑ i ∈ Finset.Ico N (2*N), if forgetStep a = (.left, (i:ℤ)) then rawAtom a else 0) =
      rawAtom a := by
    rw [Finset.sum_eq_single n]
    · rw [ite_eq_left ha]
    · intro i _ hi
      refine ite_eq_right fun h => hi ?_
      rw [ha] at h
      have := (Prod.mk.inj h).2
      omega
    · exact fun h => absurd hn h
  rw [h1]
  have hinc : a.increment = n := (Prod.mk.inj ha).2
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
  rcases a with ⟨s, j⟩ | ⟨s, runs⟩
  · simp only [Step.increment] at hinc; omega
  have hlen : runs.length = n + 2 := by simp only [Step.increment] at hinc; omega
  have hl1 : 2*(ε*p) ≤ (runs.length : ℝ) := hN.trans (by exact_mod_cast (show N ≤ runs.length by omega))
  have hl2 : runs.length ≤ 2*N+1 := by omega
  have hl3 : (runs.length : ℝ) ≤ 2*N+1 := by exact_mod_cast hl2
  have hm0 : 0 ≤ ε*p := by have : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
  by_cases hs : ε*p ≤ (runs.sum : ℝ) ∧ (runs.sum : ℝ) ≤ 8*(ε*p)
  · rw [ite_eq_left (show Step.face s runs ∈ Big (ε*p) from
      ⟨s, runs, rfl, by linarith, hs.1, by linarith, hs.2⟩)]
    exact le_self_add
  · refine le_trans ?_ le_add_self
    rw [ite_eq_left]
    refine ⟨s, runs, rfl, hl2, 0, runs.length, Nat.zero_le _, le_rfl, ?_, ?_⟩
    · have : (runs.length : ℝ) ≤ 2*N+1 := by exact_mod_cast hl2
      simp only [Nat.sub_zero]; linarith
    · simp only [List.take_length, List.take_zero, List.sum_nil, Nat.cast_zero, sub_zero, Nat.sub_zero]
      by_cases h2 : ε*p ≤ (runs.sum : ℝ)
      · have h3 : 8*(ε*p) < (runs.sum : ℝ) := by
          by_contra h4; exact hs ⟨h2, not_lt.1 h4⟩
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · push Not at h2
        rw [abs_sub_comm]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem big_mass {Λ : ℝ} (hΛ : 0 < Λ) : ∃ ε > 0, ∀ᶠ p : ℕ in atTop,
    ENNReal.ofReal (Λ / segmentBudget p) ≤ ∑' a : Step, if a ∈ Big (ε*p) then rawAtom a else 0 := by
  have hd := P75.U3_criticalDisk_of P73.E3_3_of
  have hs := P442.smooth_of P73.E3_3_of
  set ε := min 1 (1/(480*Λ)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hεΛ : Λ * (480*ε) ≤ 1 := by
    have : ε ≤ 1/(480*Λ) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨ε, hε0, ?_⟩
  set κ := (1/42)*ε/2 with hκ
  have hκ0 : 0 < κ := by positivity
  -- lower bound of one increment
  have ht := P162.positive_side_tail hd hs
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ht.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))).and
    (eventually_ge_atTop 2))
  -- the badly balanced rings
  have hexp : Tendsto (fun p : ℕ => (p:ℝ)^4 * Real.exp (-κ * p)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 κ hκ0).comp tendsto_natCast_atTop_atTop
    refine h.congr fun p => ?_
    simp only [Function.comp_apply]
    norm_cast
  have hc : (0:ℝ) < 1/(960*512*ε) := by positivity
  have hlog : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hexp.eventually (ge_mem_nhds hc), hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/ε), eventually_ge_atTop n₀,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/(4*ε^2)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((n₀:ℝ)/(2*ε))] with p h1 h2 h3 _ h5 h6
  have hp0 : (0:ℝ) < p := lt_of_lt_of_le (by positivity) h3
  have h3' : 4 ≤ ε*p := by rw [div_le_iff₀ hε0] at h3; linarith
  set N := ⌈2*(ε*p)⌉₊ with hNdef
  have hN1 : 2*(ε*p) ≤ N := Nat.le_ceil _
  have hN2 : (N:ℝ) < 2*(ε*p) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNn : n₀ ≤ N := by
    rw [div_le_iff₀ (by positivity)] at h6
    exact_mod_cast (show (n₀:ℝ) ≤ N by linarith)
  have hN0 : (0:ℝ) < N := by linarith
  have hlN : Real.log p / 2 ≤ Real.log N := by
    rw [div_le_iff₀ (by positivity)] at h5
    have : (p:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    have h := Real.log_le_log hp0 this
    rw [Real.log_pow] at h
    push_cast at h; linarith
  -- lower bound of the sum
  have hpi : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hlow : ENNReal.ofReal (Real.log p / (480*ε*p)) ≤
      ∑ n ∈ Finset.Ico N (2*N), P509.mv (.left, (n:ℤ)) := by
    have hterm : ∀ n ∈ Finset.Ico N (2*N), Real.log N / (80*(N:ℝ)^2) ≤
        sideWeight S03.cStar S03.f S03.gTilde n := by
      intro n hn
      obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 hn
      obtain ⟨a3, a4⟩ := hn₀ n (hNn.trans a1)
      have a1' : (N:ℝ) ≤ n := by exact_mod_cast a1
      have a2' : (n:ℝ) ≤ 2*N := by exact_mod_cast a2.le
      have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hn0 : (0:ℝ) < n := by linarith
      have hln : 0 < Real.log n := Real.log_pos hn1
      have hlN' : Real.log N ≤ Real.log n := Real.log_le_log hN0 a1'
      have hd0 : 0 < Real.log n / (Real.pi^2*(n:ℝ)^2) := by positivity
      have a5 := ((lt_div_iff₀ hd0).1 a3).le
      refine le_trans ?_ a5
      rw [div_le_iff₀ (by positivity)]
      have e : 1/2 * (Real.log n / (Real.pi^2*(n:ℝ)^2)) * (80*(N:ℝ)^2) =
          Real.log n * (40*(N:ℝ)^2 / (Real.pi^2*(n:ℝ)^2)) := by field_simp; ring
      rw [e]
      have : 1 ≤ 40*(N:ℝ)^2 / (Real.pi^2*(n:ℝ)^2) := by
        rw [one_le_div (by positivity)]
        have : (n:ℝ)^2 ≤ 4*(N:ℝ)^2 := by nlinarith
        nlinarith [sq_nonneg (n:ℝ)]
      nlinarith
    have h0 : 0 ≤ Real.log N / (80*(N:ℝ)^2) := by
      have : 0 ≤ Real.log N := by linarith
      positivity
    calc _ ≤ ENNReal.ofReal (∑ n ∈ Finset.Ico N (2*N), Real.log N / (80*(N:ℝ)^2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2*N - N = N by omega]
          have e : (N:ℝ) * (Real.log N / (80*(N:ℝ)^2)) = Real.log N / (80*N) := by field_simp
          rw [e]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h7 : (N:ℝ) ≤ 3*(ε*p) := by linarith
          have h8 : Real.log p * (80*N) ≤ Real.log p * (80*(3*(ε*p))) := by gcongr
          have h9 : Real.log p / 2 * (480*ε*p) ≤ Real.log N * (480*ε*p) := by gcongr
          linarith
      _ = ∑ n ∈ Finset.Ico N (2*N), ENNReal.ofReal (Real.log N / (80*(N:ℝ)^2)) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ => h0
      _ ≤ _ := Finset.sum_le_sum fun n hn => ENNReal.ofReal_le_ofReal (hterm n hn)
  have hbad : ∑' a : Step, (if a ∈ P580.BadStep (2*N+1) (7*ε) ε p then rawAtom a else 0) ≤
      ENNReal.ofReal (Real.log p / (480*ε*p) / 2) := by
    refine (P580.bad_step_sum (2*N+1) hp0.le (t := 1/42) (by norm_num) (by norm_num) (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    change P580.badWeight (2*N+1) κ p ≤ _
    unfold P580.badWeight
    rw [P162.cStar_inv_sq]
    have hL : (((2*N+1 : ℕ):ℝ)+1) ≤ 8*p := by
      push_cast
      have : ε ≤ 1 := min_le_left _ _
      nlinarith
    calc _ ≤ 2 * ((8*p) * (1/8 * (4 * (8*(p:ℝ))^2 * Real.exp (-κ*p)))) := by gcongr
      _ = 512 * ((p:ℝ)^4 * Real.exp (-κ*p)) / p := by field_simp; ring
      _ ≤ 512 * (1/(960*512*ε)) / p := by gcongr
      _ = 1 / (480*ε*p) / 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hsplit := hlow.trans (range_split hN1 (by linarith))
  have hx : 0 ≤ Real.log p / (480*ε*p) / 2 := by positivity
  have h7 : ENNReal.ofReal (Real.log p / (480*ε*p) / 2) + ENNReal.ofReal (Real.log p / (480*ε*p) / 2) ≤
      (∑' a : Step, if a ∈ Big (ε*p) then rawAtom a else 0) + ENNReal.ofReal (Real.log p / (480*ε*p) / 2) := by
    rw [← ENNReal.ofReal_add hx hx, add_halves]
    exact hsplit.trans (add_le_add le_rfl hbad)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h7)
  have hl0 : 0 < Real.log p := by linarith
  have hb := P388.budget_ge hl0
  have hb0 : (0:ℝ) < segmentBudget p := by exact_mod_cast segmentBudget_pos p
  calc Λ / segmentBudget p ≤ Λ / (2*(p/Real.log p)) := by gcongr
    _ = Λ * (480*ε) * (Real.log p / (480*ε*p) / 2) := by field_simp
    _ ≤ 1 * _ := by gcongr
    _ = _ := one_mul _

/-- Words with a run of at least `h` times the budget which has no two big rings. -/
def Thin (ε h : ℝ) (p : ℕ) : Set Word :=
  {w | ∃ i l : ℕ, i + l ≤ w.length ∧ h * segmentBudget p ≤ l ∧ ¬ TwoIn (Big (ε*p)) i l w}

theorem thin_words {h θ : ℝ} (hh : 0 < h) (hθ : 0 < θ) : ∃ ε > 0, ∀ᶠ p : ℕ in atTop,
    (∑' w : Word, if w ∈ Thin ε h p then wordMass p w else 0) ≤ ENNReal.ofReal θ := by
  obtain ⟨C, hC, p₀, hdom⟩ := P386.StoppedDomination_of
  set k := ⌈6/h⌉₊ with hk
  have hk1 : 6/h ≤ k := Nat.le_ceil _
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  -- choice of the rate
  have hlim : Tendsto (fun Λ : ℝ => C * (k * Real.exp (-(h/6) * Λ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Λ : ℝ => Real.exp (-(h/6) * Λ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h1.const_mul (k:ℝ)).const_mul C
  obtain ⟨Λ, hΛθ, hΛ⟩ := ((hlim.eventually (ge_mem_nhds hθ)).and (eventually_gt_atTop 0)).exists
  obtain ⟨ε, hε, hbig⟩ := big_mass hΛ
  refine ⟨ε, hε, ?_⟩
  have hbudget : Tendsto (fun p : ℕ => (segmentBudget p : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [logClock_eventually_large (max A 0) (le_max_right _ _), eventually_ge_atTop 3] with p h1 h2
    have h3 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
    have h4 := P388.budget_ge h3
    have h5 : max A 0 ≤ (p:ℝ) / Real.log p := h1
    have := le_max_left A 0
    have := le_max_right A 0
    linarith
  filter_upwards [hbig, eventually_ge_atTop p₀, hbudget.eventually_ge_atTop (6/h),
    hbudget.eventually_ge_atTop Λ] with p h1 h2 h3 h4
  have hb0 : (0:ℝ) < segmentBudget p := by exact_mod_cast segmentBudget_pos p
  have h3' : 6 ≤ h * segmentBudget p := by rw [div_le_iff₀ hh] at h3; linarith
  set m := ⌊h * segmentBudget p / 3⌋₊ with hm
  have hm1 : (m:ℝ) ≤ h * segmentBudget p / 3 := Nat.floor_le (by positivity)
  have hm2 : h * segmentBudget p / 6 ≤ m := by
    have := Nat.lt_floor_add_one (h * segmentBudget p / 3)
    linarith
  have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hkm : segmentBudget p ≤ k * m := by
    have : (segmentBudget p : ℝ) ≤ k * m := by
      calc (segmentBudget p : ℝ) = 6/h * (h * segmentBudget p / 6) := by field_simp
        _ ≤ k * m := by gcongr
    exact_mod_cast this
  set B := Big (ε*p)
  set r := ENNReal.ofReal (1 - Λ / segmentBudget p) with hr
  have hΛb : Λ / segmentBudget p ≤ 1 := (div_le_one hb0).2 h4
  have hdry : ∑' x : Step, (if x ∉ B then rawAtom x else 0) ≤ r := by
    have e : (∑' x : Step, (if x ∉ B then rawAtom x else 0)) +
        ∑' x : Step, (if x ∈ B then rawAtom x else 0) ≤ 1 := by
      rw [← ENNReal.tsum_add]
      refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) P580.raw_total
      by_cases hx : x ∈ B <;> simp [hx]
    have e2 : (∑' x : Step, (if x ∉ B then rawAtom x else 0)) + ENNReal.ofReal (Λ / segmentBudget p) ≤
        r + ENNReal.ofReal (Λ / segmentBudget p) := by
      rw [hr, ← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel, ENNReal.ofReal_one]
      exact (add_le_add le_rfl h1).trans e
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 e2
  have hsum : ∀ w : Word, (if w ∈ Thin ε h p then wordMass p w else 0) ≤ ENNReal.ofReal C *
      (if IsSegmentFrom p (segmentBudget p) p w ∧ ∃ i < k, Dry B (i*m) m w then
        (w.map rawAtom).prod else 0) := by
    intro w
    split_ifs with hw hg hg
    · refine (hdom p h2 w).trans (mul_le_mul_right ?_ _)
      unfold rawStoppedAtom
      split_ifs
      · exact le_rfl
      · exact zero_le
    · refine (hdom p h2 w).trans ?_
      unfold rawStoppedAtom
      rw [ite_eq_right, mul_zero]
      intro hs
      obtain ⟨i, l, hil, hl, ht⟩ := hw
      refine ht ?_
      have h5 : 3*m ≤ l := by exact_mod_cast (show ((3*m : ℕ):ℝ) ≤ l by push_cast; linarith)
      obtain ⟨u, v, a1, a2, a3, a4⟩ := two_of_grid hm0 ((segment_length_le hs).trans hkm)
        (fun hd => hg ⟨hs.2.2, hd⟩) (i := i) (by omega)
      exact ⟨u, v, a1, a2, by omega, a4⟩
    · exact zero_le
    · exact zero_le
  refine (ENNReal.tsum_le_tsum hsum).trans ?_
  rw [ENNReal.tsum_mul_left]
  have hpow : r ^ m ≤ ENNReal.ofReal (Real.exp (-(h/6) * Λ)) := by
    rw [hr, ← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - Λ / segmentBudget p)^m ≤ (Real.exp (-(Λ / segmentBudget p)))^m := by
          gcongr
          linarith [Real.add_one_le_exp (-(Λ / segmentBudget p))]
      _ = Real.exp (-(m * (Λ / segmentBudget p))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : h/6 * Λ ≤ m * (Λ / segmentBudget p) := by
          calc h/6*Λ = (h * segmentBudget p / 6) * (Λ / segmentBudget p) := by field_simp
            _ ≤ _ := by gcongr
        linarith
  calc _ ≤ ENNReal.ofReal C * (k * ENNReal.ofReal (Real.exp (-(h/6) * Λ))) := by
        gcongr; exact (grid_mass p B hdry _ _ m k).trans (mul_le_mul_right hpow _)
    _ = ENNReal.ofReal (C * (k * Real.exp (-(h/6) * Λ))) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hk0.le, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hΛθ

end CriticalFK.P1434
