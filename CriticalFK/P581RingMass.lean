import CriticalFK.P581Ring

/-! P581: the marked raw mass of ring steps with a long short block. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P581
open I01 F14 S08 S19 P161

/-- Upper bound of the ring normalizer. -/
theorem total_upper : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
    ringTotal S03.f k ≤ ENNReal.ofReal (C * ((k:ℝ)+1) ^ (-(7/4) : ℝ)) := by
  have hr : S03.E3_3 := P73.E3_3_of
  obtain ⟨_, C, _, hC, H⟩ := (P75.U3_criticalDisk_of hr).2.2.1
  obtain ⟨N, hN⟩ := P442.normalizer_limit hr (ε := 1) one_pos
  refine ⟨16*C, by positivity, N, fun k hk => ?_⟩
  have hf := f_pos hr k
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (ringTotal S03.f k).toReal ≤ 2 * S03.f k := by
    have h := (abs_lt.mp (hN k hk)).2
    change (ringTotal S03.f k).toReal / S03.f k - 1 < 1 at h
    rw [← div_le_iff₀ hf]; linarith
  have h2 : Real.log ((k:ℝ)+2) ≤ 8 * ((k:ℝ)+1) ^ (1/4 : ℝ) := by
    have h3 := Real.log_le_rpow_div (x := (k:ℝ)+2) (by linarith) (ε := 1/4) (by norm_num)
    have h4 : ((k:ℝ)+2) ^ (1/4 : ℝ) ≤ 2 * ((k:ℝ)+1) ^ (1/4 : ℝ) := by
      calc ((k:ℝ)+2) ^ (1/4 : ℝ) ≤ (2 * ((k:ℝ)+1)) ^ (1/4 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 2 ^ (1/4 : ℝ) * ((k:ℝ)+1) ^ (1/4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 * ((k:ℝ)+1) ^ (1/4 : ℝ) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
            (Real.rpow_one 2)
    calc _ ≤ ((k:ℝ)+2) ^ (1/4 : ℝ) / (1/4) := h3
      _ ≤ _ := by linarith
  rw [← ENNReal.ofReal_toReal (ringTotal_ne_top hr k)]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  have h5 := (H k).2
  have h6 : ((k:ℝ)+1) ^ (-(7/4) : ℝ) = ((k:ℝ)+1) ^ (1/4 : ℝ) / ((k:ℝ)+1) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by linarith)]; norm_num
  rw [h6]
  calc 2 * S03.f k ≤ 2 * (C * Real.log ((k:ℝ)+2) / ((k:ℝ)+1)^2) := by linarith
    _ ≤ 2 * (C * (8 * ((k:ℝ)+1) ^ (1/4 : ℝ)) / ((k:ℝ)+1)^2) := by gcongr
    _ = _ := by ring

/-- Rings of a fixed length. -/
theorem short_mass {l : ℕ} (hl : 0 < l) (k : ℕ) :
    ∑' r, (if ShortRuns l r then ringMass S03.f k r else 0) ≤
      ENNReal.ofReal (4 * ((k:ℝ)+1)^3 * Real.exp (-(1/192) * l)) := by
  have hr : S03.E3_3 := P73.E3_3_of
  have h1 : ∀ r, (if ShortRuns l r then ringMass S03.f k r else 0) ≤
      ∑ m ∈ Finset.Icc l k, (P394.badChunks 1 (1/4) m).indicator (ringMass S03.f k) r := by
    intro r
    split_ifs with h
    swap
    · exact zero_le
    by_cases hk : r.length = k
    swap
    · simp [ringMass, hk]
    obtain ⟨a,b,hab,hb,hs⟩ := h
    have hm : b - a ∈ Finset.Icc l k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hbad : r ∈ P394.badChunks 1 (1/4) ((b-a : ℕ):ℝ) := by
      refine ⟨a,b,by omega,hb,by rw [one_mul],?_⟩
      have h2 : (2:ℝ) * (r.take b).sum < 2 * (r.take a).sum + ((b-a : ℕ):ℝ) := by exact_mod_cast hs
      have h3 : (0:ℝ) ≤ ((b-a : ℕ):ℝ) := Nat.cast_nonneg _
      have h4 := neg_abs_le (((r.take b).sum : ℝ) - (r.take a).sum - ((b-a : ℕ):ℝ))
      have h5 : (0:ℝ) < ((b-a : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < b-a)
      change _ < _
      linarith
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hm)
    rw [indicator_of_mem hbad]
  calc _ ≤ ∑' r, ∑ m ∈ Finset.Icc l k, (P394.badChunks 1 (1/4) m).indicator (ringMass S03.f k) r :=
        ENNReal.tsum_le_tsum h1
    _ = ∑ m ∈ Finset.Icc l k, ∑' r, (P394.badChunks 1 (1/4) m).indicator (ringMass S03.f k) r :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ m ∈ Finset.Icc l k, ENNReal.ofReal (4 * ((k:ℝ)+1)^2 * Real.exp (-(1/192) * l)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : (l:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
        refine (P394.tilted_numerator hr (D := 1) (ε := 1/4) (P := m) (t := 1/24) (Nat.cast_nonneg _)
          (by norm_num) (by norm_num) (by norm_num) k).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ ≤ (k+1 : ℕ) * ENNReal.ofReal (4 * ((k:ℝ)+1)^2 * Real.exp (-(1/192) * l)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_left ?_ _
        have : (Finset.Icc l k).card ≤ k+1 := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
    _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast; ring

/-- The marked raw mass in terms of rings of all lengths. -/
theorem mass_rings (l : ℕ) : stepMass (ShortStep l) ≤ 2 * ENNReal.ofReal (S03.cStar⁻¹ ^ 2) *
    ∑' k : ℕ, ∑' r, (if ShortRuns l r then ringMass S03.f k r else 0) := by
  let e : Side × List ℕ → Step := fun x => .face x.1 x.2
  have he : Function.Injective e := by
    rintro ⟨a,r⟩ ⟨a',r'⟩ h
    simp only [e, Step.face.injEq] at h
    exact Prod.ext h.1 h.2
  have hs : Function.support (fun a : Step => if ShortStep l a then rawAtom a else 0) ⊆ range e := by
    intro a ha
    cases a with
    | bridge side j => simp [ShortStep] at ha
    | face side r => exact ⟨(side,r),rfl⟩
  have h1 : ∀ r : List ℕ, ∀ side, (if ShortStep l (.face side r) then rawAtom (.face side r) else 0) ≤
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2) *
        ∑' k : ℕ, (if ShortRuns l r then ringMass S03.f k r else 0) := by
    intro r side
    by_cases h : ShortRuns l r
    swap
    · rw [ite_eq_right (show ¬ ShortStep l (.face side r) from h)]; exact zero_le
    rw [ite_eq_left (show ShortStep l (.face side r) from h)]
    simp only [h, ite_true]
    rw [tsum_eq_single r.length (fun k hk => by simp [ringMass, Ne.symm hk])]
    simp only [rawAtom, markedWeight, ringMass, ite_true]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    · simp
  have hside : ∀ F : Side → ℝ≥0∞, ∑' a, F a = F .left + F .right := by
    intro F
    let i : Bool ≃ Side := ⟨fun b => if b then .left else .right, fun a => match a with
      | .left => true | .right => false, by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩
    rw [← i.tsum_eq, tsum_fintype]
    simp [i]
  unfold stepMass
  rw [← he.tsum_eq hs, ENNReal.tsum_prod', hside, mul_assoc, two_mul, ENNReal.tsum_comm (α := ℕ)]
  rw [← ENNReal.tsum_mul_left]
  exact add_le_add (ENNReal.tsum_le_tsum fun r => h1 r _) (ENNReal.tsum_le_tsum fun r => h1 r _)

/-- Polynomial tail in the ring size, exponential decay in the block length. -/
theorem mass_bound : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ K ≥ N, ∀ l > 0, stepMass (ShortStep l) ≤
    ENNReal.ofReal (C * ((K:ℝ)+1)^4 * Real.exp (-(1/192) * l) + C * ((K:ℝ)+1) ^ (-(1/2) : ℝ)) := by
  obtain ⟨C₁,hC₁,N,hN⟩ := total_upper
  have hsum : Summable fun k : ℕ => ((k:ℝ)+1) ^ (-(5/4) : ℝ) := by
    have h := (Real.summable_nat_rpow (p := -(5/4))).2 (by norm_num)
    have h' := (summable_nat_add_iff 1).2 h
    simpa using h'
  set S := ∑' k : ℕ, ((k:ℝ)+1) ^ (-(5/4) : ℝ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  set c := S03.cStar⁻¹ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨8*c + 2*c*(C₁*S) + 1, by positivity, N, fun K hK l hl => ?_⟩
  have hK1 : (0:ℝ) < (K:ℝ)+1 := by positivity
  have h1 : ∑' k : ℕ, ∑' r, (if ShortRuns l r then ringMass S03.f k r else 0) ≤
      ENNReal.ofReal (4 * ((K:ℝ)+1)^4 * Real.exp (-(1/192) * l)) +
        ENNReal.ofReal (C₁ * S * ((K:ℝ)+1) ^ (-(1/2) : ℝ)) := by
    have h2 : ∀ k : ℕ, ∑' r, (if ShortRuns l r then ringMass S03.f k r else 0) ≤
        (if k ∈ Finset.range K then ENNReal.ofReal (4 * ((K:ℝ)+1)^3 * Real.exp (-(1/192) * l)) else 0) +
          ENNReal.ofReal (C₁ * ((K:ℝ)+1) ^ (-(1/2) : ℝ) * ((k:ℝ)+1) ^ (-(5/4) : ℝ)) := by
      intro k
      by_cases hk : k < K
      · rw [ite_eq_left (Finset.mem_range.2 hk)]
        refine ((short_mass hl k).trans (ENNReal.ofReal_le_ofReal ?_)).trans le_self_add
        have : (k:ℝ) ≤ K := by exact_mod_cast hk.le
        gcongr
      · rw [ite_eq_right (by simpa using hk), zero_add]
        have hk' : (K:ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
        calc _ ≤ ringTotal S03.f k := ENNReal.tsum_le_tsum fun r => by split_ifs <;> simp
          _ ≤ _ := hN k (hK.trans (not_lt.1 hk))
          _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hC₁.le
            have hk0 : (0:ℝ) < (k:ℝ)+1 := by positivity
            calc ((k:ℝ)+1) ^ (-(7/4) : ℝ) = ((k:ℝ)+1) ^ (-(1/2) : ℝ) * ((k:ℝ)+1) ^ (-(5/4) : ℝ) := by
                  rw [← Real.rpow_add hk0]; norm_num
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hK1 (by linarith) (by norm_num)) (by positivity)
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_add]
    refine add_le_add ?_ ?_
    · rw [tsum_eq_sum (s := Finset.range K) (fun k hk => ite_eq_right hk), Finset.sum_ite_mem,
        Finset.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (K:ℝ) * (4 * ((K:ℝ)+1)^3 * Real.exp (-(1/192) * l)) ≤
          ((K:ℝ)+1) * (4 * ((K:ℝ)+1)^3 * Real.exp (-(1/192) * l)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ _ := this
        _ = _ := by ring
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left _), tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
  refine (mass_rings l).trans ((mul_le_mul_right h1 _).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : 0 ≤ ((K:ℝ)+1)^4 * Real.exp (-(1/192) * l) := by positivity
  have e2 : 0 ≤ ((K:ℝ)+1) ^ (-(1/2) : ℝ) := by positivity
  have e3 : 0 ≤ c*(C₁*S) := by positivity
  nlinarith [mul_nonneg hc0 e2, mul_nonneg e3 e1]

end CriticalFK.P581
