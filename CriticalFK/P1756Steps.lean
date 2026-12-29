import CriticalFK.P966Walk
import CriticalFK.P1298Disc

/-! P1756: a face step whose two sides differ by more than D has mass at most C D^(-3/2) under the law of one
decorated step. Given the inner side m the outer side is a sum of m+1 geometric runs (stars and bars), so
Chebyshev and f(m) ≤ C log(m+2)/(m+1)² suffice. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1756
open I01 S08 P966

/-- Faces whose sides differ by more than D. -/
def Bad (D : ℝ) : Set F14.Step := {st | ∃ s runs, st = .face s runs ∧ D < |(runs.sum : ℝ) - runs.length|}

theorem set_law (A : Set F14.Step) :
    decoLaw {z | z.2.1 ∈ A} ≤ ∑' st, A.indicator (fun st => ENNReal.ofReal (markedWeight st)) st := by
  rw [decoLaw, atomic_apply, ENNReal.tsum_prod']
  have h0 : ∀ a : RawMove, ∑' d : StepDecoration, {z : DecoStep | z.2.1 ∈ A}.indicator decoMass (a, d) =
      ∑' st : F14.Step, ∑' D : Filling, {z : DecoStep | z.2.1 ∈ A}.indicator decoMass (a, (st, D)) := fun a =>
    ENNReal.tsum_prod' (f := fun d : StepDecoration => {z : DecoStep | z.2.1 ∈ A}.indicator decoMass (a, d))
  rw [tsum_congr h0, ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun st => ?_
  by_cases h : st ∈ A
  · rw [indicator_of_mem h]
    refine le_trans (le_of_eq ?_) (step_mass st)
    exact tsum_congr fun a => tsum_congr fun D => indicator_of_mem (show (a, (st, D)) ∈ {z : DecoStep | z.2.1 ∈ A} from h) _
  · rw [indicator_of_notMem h]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun a => ENNReal.tsum_eq_zero.2 fun D => ?_)
    exact indicator_of_notMem (show (a, (st, D)) ∉ {z : DecoStep | z.2.1 ∈ A} from h) _

/-- Exchange of the two sides of a ring: given the sum m, the number of runs minus one is a sum of
m + 1 geometric runs. -/
theorem side_exchange (G : ℕ → ℕ → ℝ≥0∞) :
    ∑' r : List ℕ, (if 0 < r.length then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) * G r.length r.sum else 0) =
      ∑' m : ℕ, ∑' s : List ℕ, S13.chunkMass (m + 1) s * G (s.sum + 1) m := by
  have h1 : ∀ r : List ℕ, (if 0 < r.length then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) * G r.length r.sum else 0) =
      ∑' k : ℕ, if r.length = k + 1 then (1 / 2 : ℝ≥0∞) ^ (k + 1 + r.sum) * G (k + 1) r.sum else 0 := by
    intro r
    cases r with
    | nil => simp
    | cons a r =>
      rw [tsum_eq_single r.length fun k hk => ite_eq_right (by simp only [List.length_cons]; omega)]
      simp
  rw [tsum_congr h1, ENNReal.tsum_comm]
  have h2 : ∀ k : ℕ, (∑' r : List ℕ, if r.length = k + 1 then
      (1 / 2 : ℝ≥0∞) ^ (k + 1 + r.sum) * G (k + 1) r.sum else 0) =
      ∑' m : ℕ, (Nat.choose (k + 1 + m - 1) m : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ (k + 1 + m) * G (k + 1) m) :=
    fun k => P161.lenSum_sum (k + 1) fun m => (1 / 2 : ℝ≥0∞) ^ (k + 1 + m) * G (k + 1) m
  have h3 : ∀ m : ℕ, (∑' s : List ℕ, S13.chunkMass (m + 1) s * G (s.sum + 1) m) =
      ∑' k : ℕ, (Nat.choose (m + 1 + k - 1) k : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ (m + 1 + k) * G (k + 1) m) := by
    intro m
    refine Eq.trans ?_ (P161.lenSum_sum (m + 1) fun k => (1 / 2 : ℝ≥0∞) ^ (m + 1 + k) * G (k + 1) m)
    refine tsum_congr fun s => ?_
    by_cases h : s.length = m + 1
    · simp only [S13.chunkMass, h, ite_true, P1298.geometric_product]
    · simp only [S13.chunkMass, h, ite_false, zero_mul]
  rw [tsum_congr h2, ENNReal.tsum_comm, tsum_congr h3]
  refine tsum_congr fun m => tsum_congr fun k => ?_
  have e1 : k + 1 + m - 1 = m + k := by omega
  have e2 : m + 1 + k - 1 = m + k := by omega
  have e3 : k + 1 + m = m + 1 + k := by omega
  rw [e1, e2, e3, Nat.choose_symm_add]

/-- Chebyshev for the outer side given the inner side. -/
theorem given_inner {D : ℝ} (hD : 4 ≤ D) (m : ℕ) :
    ∑' s : List ℕ, S13.chunkMass (m + 1) s * (if D < |(m : ℝ) - (s.sum + 1 : ℕ)| then 1 else 0) ≤
      ENNReal.ofReal ((8 * (m + 1) / D ^ 2) ^ (3 / 4 : ℝ)) := by
  set x : ℝ := 8 * (m + 1) / D ^ 2
  have hD0 : 0 < D := by linarith
  have hx : 0 ≤ x := by positivity
  have h1 : ∑' s : List ℕ, S13.chunkMass (m + 1) s * (if D < |(m : ℝ) - (s.sum + 1 : ℕ)| then 1 else 0) ≤ 1 := by
    refine (ENNReal.tsum_le_tsum fun s => ?_).trans (P309.D7_14_raw_of.1 (m + 1)).le
    split_ifs <;> simp
  have h2 : ∑' s : List ℕ, S13.chunkMass (m + 1) s * (if D < |(m : ℝ) - (s.sum + 1 : ℕ)| then 1 else 0) ≤
      ENNReal.ofReal x := by
    calc _ ≤ ∑' s : List ℕ, ENNReal.ofReal (4 / D ^ 2) *
          (S13.chunkMass (m + 1) s * ENNReal.ofReal (((s.sum : ℝ) - (m + 1 : ℕ)) ^ 2)) := by
          refine ENNReal.tsum_le_tsum fun s => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_right ?_ _
          split_ifs with h
          · rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_eq_mul_div, one_le_div (by positivity)]
            simp only [Nat.cast_add, Nat.cast_one] at h ⊢
            have h3 : D / 2 ≤ |(s.sum : ℝ) - (m + 1)| := by
              rcases lt_abs.1 h with h | h
              · exact le_trans (by linarith) (neg_le_abs _)
              · exact le_trans (by linarith) (le_abs_self _)
            have h4 := pow_le_pow_left₀ (by positivity) h3 2
            rw [sq_abs] at h4
            linarith
          · exact zero_le
      _ = ENNReal.ofReal x := by
          rw [ENNReal.tsum_mul_left, P1298.chunk_variance, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [x]; push_cast; ring
  rcases le_total x 1 with h | h
  · exact h2.trans (ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_le_one hx h (by norm_num)))
  · refine h1.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h (by norm_num))

theorem moment_summable : Summable fun m : ℕ => S03.f m * (8 * ((m : ℝ) + 1)) ^ (3 / 4 : ℝ) := by
  obtain ⟨C₁, C, -, hC, hb⟩ := P494.disk_bounds.2.2.1
  have hs : Summable fun m : ℕ => (C * 16 * 8 ^ (3 / 4 : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-(9 / 8) : ℝ) :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num : (-(9 / 8) : ℝ) < -1))).mul_left _
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (P494.disk_bounds.1 m).2.2.le (by positivity)) (fun m => ?_) hs
  have hy : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog : Real.log ((m : ℝ) + 2) ≤ 16 * ((m : ℝ) + 1) ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := (m : ℝ) + 2) (by positivity) (show (0 : ℝ) < 1 / 8 by norm_num)
    have h2 : ((m : ℝ) + 2) ^ (1 / 8 : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hy.le] at h2
    have h3 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have h4 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / 8 : ℝ) := by positivity
    have h5 : ((m : ℝ) + 2) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * ((m : ℝ) + 2) ^ (1 / 8 : ℝ) := by ring
    nlinarith
  have hf : S03.f m ≤ C * (16 * ((m : ℝ) + 1) ^ (1 / 8 : ℝ)) / ((m : ℝ) + 1) ^ 2 := by
    refine (hb m).2.trans ?_
    gcongr
  have e : ((m : ℝ) + 1) ^ (-(9 / 8) : ℝ) =
      ((m : ℝ) + 1) ^ (1 / 8 : ℝ) * ((m : ℝ) + 1) ^ (3 / 4 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    rw [← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_add hy, ← Real.rpow_sub hy]
    norm_num
  push_cast
  rw [e, Real.mul_rpow (by norm_num) hy.le]
  calc _ ≤ C * (16 * ((m : ℝ) + 1) ^ (1 / 8 : ℝ)) / ((m : ℝ) + 1) ^ 2 *
        (8 ^ (3 / 4 : ℝ) * ((m : ℝ) + 1) ^ (3 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **One step with unequal sides is rare.** -/
theorem bad_mass : ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 4 ≤ D →
    decoLaw {z | z.2.1 ∈ Bad D} ≤ ENNReal.ofReal (C / (D ^ 2) ^ (3 / 4 : ℝ)) := by
  let g : ℕ → ℝ := fun m => S03.f m * (8 * ((m : ℝ) + 1)) ^ (3 / 4 : ℝ)
  have hg0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (P494.disk_bounds.1 m).2.2.le (by positivity)
  have hS : 0 ≤ ∑' m, g m := tsum_nonneg hg0
  have hc : 0 ≤ S03.cStar⁻¹ ^ 2 := by positivity
  refine ⟨2 * (S03.cStar⁻¹ ^ 2 * ∑' m, g m) + 1, by positivity, fun D hD => (set_law _).trans ?_⟩
  have hD0 : 0 < D := by linarith
  have hinj : Function.Injective fun q : F14.Side × List ℕ => F14.Step.face q.1 q.2 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; cases h; rfl
  have hs : Function.support ((Bad D).indicator fun st => ENNReal.ofReal (markedWeight st)) ⊆
      range fun q : F14.Side × List ℕ => F14.Step.face q.1 q.2 := fun st hst => by
    obtain ⟨s, r, rfl, -⟩ := (show st ∈ Bad D from by_contra fun h => hst (indicator_of_notMem h _))
    exact ⟨(s, r), rfl⟩
  rw [← hinj.tsum_eq hs]
  let G : ℕ → ℕ → ℝ≥0∞ := fun n m => (if D < |(m : ℝ) - n| then 1 else 0) * ENNReal.ofReal (S03.f m)
  have h1 : ∀ q : F14.Side × List ℕ, (Bad D).indicator (fun st => ENNReal.ofReal (markedWeight st)) (.face q.1 q.2) ≤
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2) *
        (if 0 < q.2.length then (1 / 2 : ℝ≥0∞) ^ (q.2.length + q.2.sum) * G q.2.length q.2.sum else 0) := by
    rintro ⟨s, r⟩
    by_cases h : F14.Step.face s r ∈ Bad D
    · rw [indicator_of_mem h]
      obtain ⟨s', r', he, h3⟩ := h
      cases he
      unfold markedWeight
      dsimp only
      split_ifs with h4
      · have e : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
        simp only [G, ite_eq_left h3, one_mul]
        rw [e, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      · simp
    · rw [indicator_of_notMem h]; exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  have h3 : ∑' q : F14.Side × List ℕ,
      (if 0 < q.2.length then (1 / 2 : ℝ≥0∞) ^ (q.2.length + q.2.sum) * G q.2.length q.2.sum else 0) =
      2 * ∑' r : List ℕ, (if 0 < r.length then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) * G r.length r.sum else 0) :=
    (ENNReal.tsum_prod' (f := fun q : F14.Side × List ℕ =>
      if 0 < q.2.length then (1 / 2 : ℝ≥0∞) ^ (q.2.length + q.2.sum) * G q.2.length q.2.sum else 0)).trans
      (side_sum (∑' r : List ℕ, (if 0 < r.length then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) * G r.length r.sum else 0)))
  rw [ENNReal.tsum_mul_left, h3, side_exchange]
  have h2 : ∑' m : ℕ, ∑' s : List ℕ, S13.chunkMass (m + 1) s * G (s.sum + 1) m ≤
      ENNReal.ofReal ((∑' m, g m) / (D ^ 2) ^ (3 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← tsum_mul_right,
      ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hg0 m) (by positivity)) (moment_summable.mul_right _)]
    refine ENNReal.tsum_le_tsum fun m => ?_
    have e : ∀ s : List ℕ, S13.chunkMass (m + 1) s * G (s.sum + 1) m =
        S13.chunkMass (m + 1) s * (if D < |(m : ℝ) - (s.sum + 1 : ℕ)| then 1 else 0) * ENNReal.ofReal (S03.f m) :=
      fun s => (mul_assoc _ _ _).symm
    rw [tsum_congr e, ENNReal.tsum_mul_right]
    refine (mul_le_mul_left (given_inner hD m) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow (by positivity) (by positivity)]
    congr 1; simp only [g]; ring
  calc _ ≤ ENNReal.ofReal (S03.cStar⁻¹ ^ 2) * (2 * ENNReal.ofReal ((∑' m, g m) / (D ^ 2) ^ (3 / 4 : ℝ))) := by gcongr
    _ ≤ _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show S03.cStar⁻¹ ^ 2 * (2 * ((∑' m, g m) / (D ^ 2) ^ (3 / 4 : ℝ))) =
        2 * (S03.cStar⁻¹ ^ 2 * ∑' m, g m) / (D ^ 2) ^ (3 / 4 : ℝ) by ring]
      gcongr
      linarith

/-- A sweep of the first stage with a bad step. -/
theorem sweep_bad : ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 4 ≤ D → ∀ (s t : ℕ) (P R : ℝ), 1 < P → 2 ≤ F05.peelingTime P → 0 ≤ R →
    ∀ i : Fin s, stageLaw s t P {a | ∃ q, (a.1.2 i q).2.1 ∈ Bad D} ≤
      ENNReal.ofReal ((R * F05.peelingTime P) * (C / (D ^ 2) ^ (3 / 4 : ℝ))) +
        ENNReal.ofReal (tailC * Real.exp (-R / 2)) := by
  obtain ⟨C, hC, hb⟩ := bad_mass
  refine ⟨C, hC, fun D hD s t P R hP hT hR i => ?_⟩
  have hD0 : 0 < D := by linarith
  have hT0 : 0 < F05.peelingTime P := by linarith
  let E : Set (List DecoStep) := {l | ∃ z ∈ l, z.2.1 ∈ Bad D}
  let N : ℕ := ⌊R * F05.peelingTime P⌋₊
  let B : Set (ℕ → DecoStep) := ⋃ k ∈ Finset.range N, {x | x k ∈ {z : DecoStep | z.2.1 ∈ Bad D}}
  have hE : {a : ReferenceRaw s t | ∃ q, (a.1.2 i q).2.1 ∈ Bad D} = {a | List.ofFn (a.1.2 i) ∈ E} := by
    ext a
    simp only [E, mem_ofPred_eq, List.mem_ofFn]
    exact ⟨fun ⟨q, h⟩ => ⟨_, ⟨q, rfl⟩, h⟩, fun ⟨_, ⟨q, rfl⟩, h⟩ => ⟨q, h⟩⟩
  rw [hE]
  have hB : P574.iid decoLaw ℕ B ≤ ENNReal.ofReal ((R * F05.peelingTime P) * (C / (D ^ 2) ^ (3 / 4 : ℝ))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ k ∈ Finset.range N, P574.iid decoLaw ℕ {x | x k ∈ {z : DecoStep | z.2.1 ∈ Bad D}} ≤
        ENNReal.ofReal (C / (D ^ 2) ^ (3 / 4 : ℝ)) := by
      intro k _
      refine le_trans (le_of_eq ?_) (hb D hD)
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => decoLaw) k).measure_preimage
        (Set.to_countable _).measurableSet.nullMeasurableSet
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact Nat.floor_le (by positivity)
  refine stage_sweep hP i ((list_tail decoLaw hT R (B := B) fun n hn x hx h => ?_).trans
    (mul_le_mul_left (add_le_add hB le_rfl) _))
  obtain ⟨z, hz, h⟩ := h
  simp only [start, List.mem_map, List.mem_range] at hz
  obtain ⟨k, hk, rfl⟩ := hz
  exact hx (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (hk.trans_le (Nat.le_floor hn)))) h)

end CriticalFK.P1756
