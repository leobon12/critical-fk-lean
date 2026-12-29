import CriticalFK.P1298Fibre
import CriticalFK.P442Exact
import CriticalFK.P1402Bias

/-! The run totals of a retained chunk differ from its size by o(P). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

theorem geometric_product (r : List ℕ) :
    (r.map S13.geometricRunMass).prod = (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.sum_cons]
    change (1 / 2 : ℝ≥0∞) ^ (a + 1) * _ = _
    rw [← pow_add]; congr 1; omega

/-- Variance of a fixed number of geometric runs. -/
theorem chunk_variance (n : ℕ) :
    ∑' r : List ℕ, S13.chunkMass n r * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) = 2 * n := by
  let w : List ℕ → ℝ≥0∞ := fun r => (1 / 2 : ℝ≥0∞) ^ (n + r.sum)
  have e0 : ∑' r : List ℕ, S13.chunkMass n r * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) =
      P161.lenSum n fun r => w r * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) := by
    refine tsum_congr fun r => ?_
    by_cases h : r.length = n
    · simp only [S13.chunkMass, h, ite_true, geometric_product, w]
    · simp only [S13.chunkMass, h, ite_false, zero_mul]
  have e1 : ∀ r : List ℕ, w r * (r.sum : ℝ≥0∞) ^ 2 + (n : ℝ≥0∞) ^ 2 * w r =
      w r * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) + (2 * n) * (w r * (r.sum : ℝ≥0∞)) := by
    intro r
    have h : (r.sum : ℝ≥0∞) ^ 2 + (n : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) + 2 * n * r.sum := by
      rw [← ENNReal.ofReal_natCast r.sum, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    calc _ = w r * ((r.sum : ℝ≥0∞) ^ 2 + (n : ℝ≥0∞) ^ 2) := by ring
      _ = _ := by rw [h]; ring
  have e2 := congrArg (P161.lenSum n) (funext e1)
  rw [P442.lenSum_add, P442.lenSum_add, P161.lenSum_mul_left, P161.lenSum_mul_left,
    P442.second_moment, P442.first_moment, P161.lenSum_one, mul_one] at e2
  rw [e0]
  have h3 : (2 * (n : ℝ≥0∞) * n) ≠ ⊤ := by finiteness
  refine (ENNReal.add_left_inj h3).1 ?_
  rw [← e2]; ring

/-- Two-sided size of the count normalizer, in the form needed for the variance. -/
theorem count_mean (P : ℝ) (hP : 1 < P) :
    ∑' n : ℕ, S13.positiveCountMass P n * (2 * n) ≤
      ENNReal.ofReal (8 * Real.exp 5 * P) * ∑' n : ℕ, S13.positiveCountMass P n := by
  have hP0 : 0 < P := by linarith
  have hup : ∑' n : ℕ, S13.positiveCountMass P n * (2 * n) ≤
      ENNReal.ofReal (4 * Real.exp 4 * P * P) := by
    have hq0 : 0 ≤ Real.exp (-P⁻¹) := (Real.exp_pos _).le
    have hq1 : Real.exp (-P⁻¹) < 1 := Real.exp_lt_one_iff.2 (by simpa using hP0)
    have hs := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (2 * P * Real.exp 4)
    have hle : ∀ n : ℕ, S13.positiveCountMass P n * (2 * n) ≤
        ENNReal.ofReal (2 * P * Real.exp 4 * Real.exp (-P⁻¹) ^ n) := by
      intro n
      have h1 : S13.positiveCountMass P n ≤
          ENNReal.ofReal (Real.exp (-((n : ℝ) / P - 1) ^ 2 / 2)) := by
        unfold S13.positiveCountMass; split_ifs <;> simp
      refine (mul_le_mul_left h1 _).trans ?_
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_nat_mul]
      set x : ℝ := (n : ℝ) / P
      have hx : (n : ℝ) = x * P := by simp only [x]; field_simp
      have h2 : (n : ℝ) * -P⁻¹ = -x := by simp only [x]; ring
      have h3 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have h4 : Real.exp (-(x - 1) ^ 2 / 2) * Real.exp x ≤ Real.exp 4 * Real.exp (-x) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - 3)])
      rw [h2, hx]
      calc Real.exp (-(x - 1) ^ 2 / 2) * (2 * (x * P))
          = 2 * P * (Real.exp (-(x - 1) ^ 2 / 2) * x) := by ring
        _ ≤ 2 * P * (Real.exp (-(x - 1) ^ 2 / 2) * Real.exp x) := by gcongr
        _ ≤ 2 * P * (Real.exp 4 * Real.exp (-x)) := by gcongr
        _ = _ := by ring
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable, hs.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (1 - Real.exp (-P⁻¹))⁻¹ ≤ 2 * P := by
      have h6 : Real.exp (-P⁻¹) ≤ (1 + P⁻¹)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp P⁻¹])
      have h7 : (2 * P)⁻¹ ≤ 1 - (1 + P⁻¹)⁻¹ := by
        have : 1 - (1 + P⁻¹)⁻¹ = (P + 1)⁻¹ := by field_simp; ring
        rw [this]; exact inv_anti₀ (by positivity) (by linarith)
      rw [← inv_inv (2 * P)]
      exact inv_anti₀ (by positivity) (by linarith)
    calc _ ≤ 2 * P * Real.exp 4 * (2 * P) := by gcongr
      _ = _ := by ring
  have hlow : ENNReal.ofReal (P / 2 * Real.exp (-1)) ≤ ∑' n : ℕ, S13.positiveCountMass P n := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊P⌋₊,
        ENNReal.ofReal (Real.exp (-1)) ≤ S13.positiveCountMass P n := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
      have h3 : (n : ℝ) / P ≤ 1 := (div_le_one hP0).2 ((Nat.le_floor_iff hP0.le).1 h2)
      have h4 : 0 ≤ (n : ℝ) / P := by positivity
      rw [S13.positiveCountMass, ite_eq_right (by omega)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.Icc 1 ⌊P⌋₊))
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (1 : ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hP.le)
    have h6 := Nat.lt_floor_add_one P
    have h7 : P / 2 ≤ ⌊P⌋₊ := by linarith
    gcongr
  refine hup.trans (le_trans ?_ (mul_le_mul_right hlow _))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : Real.exp 5 * Real.exp (-1) = Real.exp 4 := by rw [← Real.exp_add]; norm_num
  rw [← this]; ring

/-- One retained chunk: second moment against the whole raw first-stage mass. -/
theorem raw_second_moment (s t : ℕ) (P : ℝ) (hP : 1 < P) (i : Fin t) :
    ∑' a : S13.RawReferenceStage StepDecoration s t,
        S13.rawReferenceMass stepDecorationMass P a *
          ENNReal.ofReal (((a.2.2 i).sum - a.2.1 i : ℝ) ^ 2) ≤
      ENNReal.ofReal (8 * Real.exp 5 * P) *
        ∑' a : S13.RawReferenceStage StepDecoration s t,
          S13.rawReferenceMass stepDecorationMass P a := by
  let fw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) : ℝ≥0∞ :=
    ∏ i, S13.positiveCountMass (F05.peelingTime P) (a.1 i) *
      ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
        stepDecorationMass (a.2 i k).1 (a.2 i k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  let v (j : Fin t) (n : ℕ) (r : List ℕ) : ℝ≥0∞ :=
    if j = i then ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) else 1
  set T : ℝ≥0∞ := ∑' n, S13.positiveCountMass P n
  have h1 : (∑' a, cw a * ENNReal.ofReal (((a.2 i).sum - a.1 i : ℝ) ^ 2)) ≤
      ENNReal.ofReal (8 * Real.exp 5 * P) * ∑' a, cw a := by
    have e1 : ∀ a : Σ _ : Fin t → ℕ, Fin t → List ℕ,
        cw a * ENNReal.ofReal (((a.2 i).sum - a.1 i : ℝ) ^ 2) =
          ∏ j, S13.positiveCountMass P (a.1 j) *
            (S13.chunkMass (a.1 j) (a.2 j) * v j (a.1 j) (a.2 j)) := by
      intro a
      simp_rw [← mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i
        (fun j => ENNReal.ofReal (((a.2 j).sum - a.1 j : ℝ) ^ 2)),
        ite_eq_left (Finset.mem_univ i)]
    let m (j : Fin t) (n : ℕ) : ℝ≥0∞ := if j = i then 2 * n else 1
    have e2 : ∀ j n, ∑' r, S13.chunkMass n r * v j n r = m j n := by
      intro j n
      by_cases h : j = i
      · simp only [v, m, h, ite_true]; exact chunk_variance n
      · simp only [v, m, h, ite_false, mul_one]; exact P309.D7_14_raw_of.1 n
    have e3 : (∑' a, cw a * ENNReal.ofReal (((a.2 i).sum - a.1 i : ℝ) ^ 2)) =
        ∏ j, ∑' n, S13.positiveCountMass P n * m j n := by
      rw [tsum_congr e1, ENNReal.tsum_sigma']
      refine (tsum_congr fun lengths => ?_).trans (P309.tsum_fin_prod t fun j n =>
        S13.positiveCountMass P n * m j n)
      refine (P309.tsum_fin_prod t fun j r => S13.positiveCountMass P (lengths j) *
        (S13.chunkMass (lengths j) r * v j (lengths j) r)).trans ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ENNReal.tsum_mul_left, e2]
    have e4 : (∑' a, cw a) = ∏ _ : Fin t, T := P562.chunks_sum t P
    rw [e3, e4, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun _ => T) (Finset.mem_univ i), ← mul_assoc]
    refine mul_le_mul' ?_ (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
    · simp only [m, ite_true]; exact count_mean P hP
    · simp only [m, Finset.ne_of_mem_erase hj, ite_false, mul_one]; rfl
  change (∑' a : S13.RawReferenceStage StepDecoration s t, fw a.1 * cw a.2 *
      ENNReal.ofReal (((a.2.2 i).sum - a.2.1 i : ℝ) ^ 2)) ≤
    _ * ∑' a : S13.RawReferenceStage StepDecoration s t, fw a.1 * cw a.2
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [mul_assoc (fw _), ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  calc _ ≤ (∑' a, fw a) * (ENNReal.ofReal (8 * Real.exp 5 * P) * ∑' a, cw a) :=
        mul_le_mul_right h1 _
    _ = _ := by ring

/-- Second moment of the size-biased first run. -/
theorem head_moment : ∑' a : ℕ, S13.geometricRunMass a *
    (((a : ℝ≥0∞) + 1) / 2 * ENNReal.ofReal (((a : ℝ) - 1) ^ 2)) ≤ 24 := by
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 3 (r := 1 / 2)
    (by norm_num)).mul_left (3 / 2)
  have e : (3 / 2 : ℝ) * (1 / (1 - 1 / 2) ^ (3 + 1)) = 24 := by norm_num
  rw [e] at h1
  have hE := ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) h1.summable
  rw [h1.tsum_eq] at hE
  rw [show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by norm_num, hE]
  refine ENNReal.tsum_le_tsum fun a => ?_
  have e1 : S13.geometricRunMass a * (((a : ℝ≥0∞) + 1) / 2 * ENNReal.ofReal (((a : ℝ) - 1) ^ 2)) =
      ENNReal.ofReal ((1 / 2) ^ (a + 1) * (((a : ℝ) + 1) / 2 * ((a : ℝ) - 1) ^ 2)) := by
    have e2 : S13.geometricRunMass a = ENNReal.ofReal ((1 / 2) ^ (a + 1)) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by norm_num)]
      simp [S03.geometricMass]
    have e3 : ((a : ℝ≥0∞) + 1) / 2 = ENNReal.ofReal (((a : ℝ) + 1) / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_natCast]
      simp
    rw [e2, e3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (((a + 3).choose 3 : ℕ) : ℝ) = ((a : ℝ) + 3) * (a + 2) * (a + 1) / 6 := by
    have h := Nat.add_one_mul_choose_eq (a + 2) 2
    have h' := Nat.add_one_mul_choose_eq (a + 1) 1
    have q : ((a + 3 : ℕ) : ℝ) * ((a + 2).choose 2 : ℕ) = ((a + 3).choose 3 : ℕ) * 3 := by
      exact_mod_cast h
    have q' : ((a + 2 : ℕ) : ℝ) * ((a + 1).choose 1 : ℕ) = ((a + 2).choose 2 : ℕ) * 2 := by
      exact_mod_cast h'
    rw [Nat.choose_one_right] at q'
    push_cast at q q'
    linear_combination (-1 / 3) * q - (a + 3) / 6 * q'
  rw [h3, pow_succ]
  have hp : (0 : ℝ) ≤ (1 / 2) ^ a := by positivity
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h4 : ((a : ℝ) + 1) * ((a : ℝ) - 1) ^ 2 ≤ (a + 3) * (a + 2) * (a + 1) := by nlinarith
  calc _ = (1 / 2 : ℝ) ^ a * (((a : ℝ) + 1) * ((a : ℝ) - 1) ^ 2) / 4 := by ring
    _ ≤ (1 / 2 : ℝ) ^ a * (((a : ℝ) + 3) * (a + 2) * (a + 1)) / 4 := by gcongr
    _ = _ := by ring

/-- Second moment of the discrepancy of one chunk, with or without the size bias. -/
theorem biased_variance (h : Prop) {n : ℕ} (hn : n ≠ 0) :
    ∑' r : List ℕ, S13.chunkMass n r *
      (P1402.runFactor h r * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2)) ≤ 24 * (2 * n) := by
  by_cases hh : h
  swap
  · simp only [P1402.runFactor, hh, ite_false, one_mul]
    rw [chunk_variance]
    calc (2 * n : ℝ≥0∞) = 1 * (2 * n) := (one_mul _).symm
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 := P1402.head_sum (fun a => ((a : ℝ≥0∞) + 1) / 2 * ENNReal.ofReal (((a : ℝ) - 1) ^ 2))
    (fun _ => 1) m 0
  have h2 := P1402.head_sum (fun a => ((a : ℝ≥0∞) + 1) / 2)
    (fun r => ENNReal.ofReal (((r.sum : ℝ) - m) ^ 2)) m 0
  simp only [mul_one, P309.D7_14_raw_of.1 m] at h1
  rw [P1402.first_run_sum, one_mul, chunk_variance] at h2
  have key : ∀ r : List ℕ, S13.chunkMass (m + 1) r *
      (P1402.runFactor h r * ENNReal.ofReal (((r.sum : ℝ) - (m + 1 : ℕ)) ^ 2)) ≤
      2 * (S13.chunkMass (m + 1) r * (((r.headD 0 : ℝ≥0∞) + 1) / 2 *
        ENNReal.ofReal (((r.headD 0 : ℝ) - 1) ^ 2))) +
      2 * (S13.chunkMass (m + 1) r * (((r.headD 0 : ℝ≥0∞) + 1) / 2 *
        ENNReal.ofReal (((r.tail.sum : ℝ) - m) ^ 2))) := by
    intro r
    have hs : (r.sum : ℝ) = (r.headD 0 : ℝ) + r.tail.sum := by cases r <;> simp
    have q : ENNReal.ofReal (((r.sum : ℝ) - (m + 1 : ℕ)) ^ 2) ≤
        2 * ENNReal.ofReal (((r.headD 0 : ℝ) - 1) ^ 2) +
          2 * ENNReal.ofReal (((r.tail.sum : ℝ) - m) ^ 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hs, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg (((r.headD 0 : ℝ) - 1) - ((r.tail.sum : ℝ) - m))]
    simp only [P1402.runFactor, hh, ite_true]
    calc _ ≤ S13.chunkMass (m + 1) r * (((r.headD 0 : ℝ≥0∞) + 1) / 2 * (2 * ENNReal.ofReal
          (((r.headD 0 : ℝ) - 1) ^ 2) + 2 * ENNReal.ofReal (((r.tail.sum : ℝ) - m) ^ 2))) := by gcongr
      _ = _ := by ring
  refine (ENNReal.tsum_le_tsum key).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, h1, h2]
  calc _ ≤ 2 * 24 + 2 * (2 * (m : ℝ≥0∞)) := by gcongr; exact head_moment
    _ ≤ 24 * 2 + (24 * 2) * m := by
        rw [mul_comm 2 (24 : ℝ≥0∞), ← mul_assoc]
        gcongr
        norm_num
    _ = _ := by push_cast; ring

/-- One retained chunk: second moment against the whole mass of the first stage. -/
theorem block_second_moment {k : ℕ} (l : ReferenceLayout k) (P : ℝ) (hP : 1 < P)
    (i : Fin l.chunks.length) :
    ∑' a, P1402.blockMass l P a * ENNReal.ofReal (((a.2.2 i).sum - a.2.1 i : ℝ) ^ 2) ≤
      ENNReal.ofReal (192 * Real.exp 5 * P) * ∑' a, P1402.blockMass l P a := by
  let v (j : Fin l.chunks.length) (n : ℕ) (r : List ℕ) : ℝ≥0∞ :=
    if j = i then ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) else 1
  let v' (j : Fin l.chunks.length) (n : ℕ) (r : List ℕ) : ℝ≥0∞ :=
    if j = i then 24 * ENNReal.ofReal (((r.sum : ℝ) - n) ^ 2) else 1
  have h1 := P1402.raw_mono (s := l.sweeps.length) P
    (fun j n r => P1402.runFactor (l.chunks[j] ∈ l.heads) r * v j n r) v' (fun j n hn => by
      by_cases hj : j = i
      · simp only [v, v', hj, ite_true]
        refine (biased_variance _ hn).trans (le_of_eq ?_)
        simp_rw [mul_left_comm _ (24 : ℝ≥0∞)]
        rw [ENNReal.tsum_mul_left, chunk_variance]
      · simp only [v, v', hj, ite_false, mul_one, P309.D7_14_raw_of.1 n,
          P1402.runFactor_mean _ hn, le_refl]) (fun _ _ => 1)
  have e1 : ∀ a : ReferenceRaw l.sweeps.length l.chunks.length,
      S13.rawReferenceMass stepDecorationMass P a *
        (∏ j, P1402.runFactor (l.chunks[j] ∈ l.heads) (a.2.2 j) * v j (a.2.1 j) (a.2.2 j)) * 1 =
      P1402.blockMass l P a * ENNReal.ofReal (((a.2.2 i).sum - a.2.1 i : ℝ) ^ 2) := by
    intro a
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i
      (fun j => ENNReal.ofReal (((a.2.2 j).sum - a.2.1 j : ℝ) ^ 2)), ite_eq_left (Finset.mem_univ i),
      P1402.blockMass, P1402.headBias_eq, mul_one, mul_assoc]
  have e2 : ∀ a : ReferenceRaw l.sweeps.length l.chunks.length,
      S13.rawReferenceMass stepDecorationMass P a * (∏ j, v' j (a.2.1 j) (a.2.2 j)) * 1 =
      24 * (S13.rawReferenceMass stepDecorationMass P a *
        ENNReal.ofReal (((a.2.2 i).sum - a.2.1 i : ℝ) ^ 2)) := by
    intro a
    rw [Finset.prod_ite_eq' Finset.univ i
      (fun j => 24 * ENNReal.ofReal (((a.2.2 j).sum - a.2.1 j : ℝ) ^ 2)),
      ite_eq_left (Finset.mem_univ i)]
    ring
  simp only [e1, e2] at h1
  have hT := P1402.biased_sum l P fun _ _ => 1
  simp only [mul_one] at hT
  rw [hT]
  refine h1.trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (raw_second_moment _ _ P hP i) _).trans (le_of_eq ?_)
  rw [← mul_assoc, show (24 : ℝ≥0∞) = ENNReal.ofReal 24 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 2; ring

end CriticalFK.P1298
