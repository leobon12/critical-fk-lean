import CriticalFK.P1302Uniform
import CriticalFK.P1431Fibre

/-! P1496: on average over the blocks, completions with one long nuisance sweep carry little mass.
The tail of the duration weight is small, and its endpoint factor sums to one. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1496
open I01 P1302

variable {c : FiniteChartCode}

/-- Endpoint mass from durations above R units. -/
def tailMass (R P : ℝ) (z : S12.IntegerEndpoint) : ℝ≥0∞ :=
  ∑' n : ℕ, if R * F05.peelingTime P < n then
    S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n {z} else 0

theorem count_tail {T R : ℝ} (hT : 1 ≤ T) :
    ∑' n : ℕ, (if R * T < n then S13.positiveCountMass T n else 0) ≤
      ENNReal.ofReal (2 * Real.exp (4 - R) * T) := by
  have hT0 : 0 < T := by linarith
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (4 - R)) *
        ENNReal.ofReal (Real.exp (-((n : ℝ) / T))) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs with h
        · unfold S13.positiveCountMass
          split_ifs
          · exact zero_le
          · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h1 : R ≤ (n : ℝ) / T := ((lt_div_iff₀ hT0).2 h).le
            nlinarith [sq_nonneg ((n : ℝ) / T - 3)]
        · exact zero_le
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        refine (mul_le_mul' le_rfl (P1431.exp_sum T hT)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; ring

theorem tail_sum {R P : ℝ} (hP : 1 < P) :
    ∑' z, tailMass R P z ≤ ENNReal.ofReal (2 * Real.exp (4 - R) * F05.peelingTime P) := by
  unfold tailMass
  rw [ENNReal.tsum_comm]
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (count_tail (one_le_peelingTime hP))
  split_ifs
  · rw [ENNReal.tsum_mul_left, endpoint_sum, mul_one]
  · simp

/-- Unscaled mass of the completions whose sweep number i lasts more than R units. -/
def tailTotal (c : FiniteChartCode) (R P : ℝ) (a : BlockAtoms c)
    (i : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
  ∑' n : NuisanceStage c,
    if R * F05.peelingTime P < ((n.2.2 i).length : ℝ) then nuisanceMass c P a n else 0

/-- Factor of the sweep number j when sweep number i is long. -/
def sweepPart (c : FiniteChartCode) (R P : ℝ) (Y : F07.IntVec c.firsts)
    (i j : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
  if j = i then tailMass R P (sweepEnd c Y i) else sweepTotal c P Y j

theorem long_words (R P : ℝ) (Y : F07.IntVec c.firsts) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) :
    (∑' w : List S08.RawMove, if R * F05.peelingTime P < (w.length : ℝ) then
      P1297.sweepWordMass c P Y i w else 0) = tailMass R P (sweepEnd c Y i) := by
  have h : ∀ w : List S08.RawMove, (if R * F05.peelingTime P < (w.length : ℝ) then
      P1297.sweepWordMass c P Y i w else 0) =
      ∑' n : ℕ, if R * F05.peelingTime P < (n : ℝ) then
        (if w.length = n then P1297.sweepWordMass c P Y i w else 0) else 0 := fun w => by
    rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
    simp
  rw [tsum_congr h, ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  split_ifs
  · rw [P1297.sweepWordMass_length_sum raw_law, P1297.sweepScalarMass, ite_eq_right hi]
    rfl
  · simp

theorem tail_eq (R P : ℝ) (a : BlockAtoms c) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val) :
    tailTotal c R P a i = ∑' e, ∑' Y, chunkWeight c P e *
      (S13.fiberMass (completionFiber c a e) P 1 0 Y * ∏ j, sweepPart c R P Y i j) := by
  rw [tailTotal, ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun Y => ?_
  let g : Fin c.key.schema.sweeps → List S08.RawMove → ℝ≥0∞ := fun j w =>
    if j = i ∧ ¬ R * F05.peelingTime P < (w.length : ℝ) then 0 else P1297.sweepWordMass c P Y j w
  have h : ∀ w : Fin c.key.schema.sweeps → List S08.RawMove,
      (if R * F05.peelingTime P < ((w i).length : ℝ) then nuisanceMass c P a (e,Y,w) else 0) =
      chunkWeight c P e * S13.fiberMass (completionFiber c a e) P 1 0 Y * ∏ j, g j (w j) := by
    intro w
    split_ifs with hw
    · have : ∏ j, g j (w j) = ∏ j, P1297.sweepWordMass c P Y j (w j) := by
        refine Finset.prod_congr rfl fun j _ => ite_eq_right ?_
        rintro ⟨rfl, h2⟩
        exact h2 hw
      rw [this]; rfl
    · have : ∏ j, g j (w j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_left ⟨rfl, hw⟩)
      rw [this, mul_zero]
  change (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
    if R * F05.peelingTime P < ((w i).length : ℝ) then nuisanceMass c P a (e,Y,w) else 0) = _
  rw [tsum_congr h, ENNReal.tsum_mul_left, P309.tsum_fin_prod, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold sweepPart
  split_ifs with hj
  · subst hj
    rw [← long_words R P Y j hi]
    refine tsum_congr fun w => ?_
    by_cases hw : R * F05.peelingTime P < (w.length : ℝ) <;> simp [g, hw]
  · rw [← word_total]
    exact tsum_congr fun w => ite_eq_right fun h => hj h.1

/-- Mean of the tail under the independent block references. -/
theorem tail_mean (hc : c.Separable) {C R P : ℝ} (hP : 1 < P) (i : Fin c.key.schema.sweeps)
    (hi : ¬ c.sweepRetained i.val)
    (hC : ∀ (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts),
      (Measure.pi fun b => referenceBlockLaw c b P) {a | Y ∈ completionFiber c a e} ≤
        ENNReal.ofReal C * ∏ b, (ENNReal.ofReal (blockScale c b P) *
          ∏ i : Fin (compiledLayout c b).sweeps.length,
            greenMass P (sweepEnd c Y (compiledLayout c b).sweeps[i]))) :
    ∫⁻ a, tailTotal c R P a i ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c *
        (ENNReal.ofReal C * (∏ b, ENNReal.ofReal (blockScale c b P)) *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - 2 * c.key.schema.sweeps) *
          (ENNReal.ofReal (2 * Real.exp (4 - R) * F05.peelingTime P) *
            ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1)))) := by
  obtain ⟨x, P₀, m, hx⟩ := P552.compilable_realized c hc.1
  set Q := Measure.pi fun b => referenceBlockLaw c b P
  set B := ENNReal.ofReal C * (∏ b, ENNReal.ofReal (blockScale c b P)) *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - 2 * c.key.schema.sweeps) *
          (ENNReal.ofReal (2 * Real.exp (4 - R) * F05.peelingTime P) *
            ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1))) with hB
  let h : Fin c.key.schema.sweeps → S12.IntegerEndpoint → ℝ≥0∞ := fun j =>
    if j = i then tailMass R P else greenMass P
  have hprod : ∀ Y, (∏ j, sweepPart c R P Y i j) *
      ∏ b, ∏ k : Fin (compiledLayout c b).sweeps.length,
        greenMass P (sweepEnd c Y (compiledLayout c b).sweeps[k]) =
      ∏ j, h j (sweepEnd c Y j) := by
    intro Y
    rw [retained_prod hc hx fun n => greenMass P (sweepEnd c Y n), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [sweepPart, h, hi]
    · simp only [sweepPart, h, hj, ite_false, sweepTotal]
      split_ifs <;> simp
  have hsum : ∏ j, ∑' z, h j z ≤ ENNReal.ofReal (2 * Real.exp (4 - R) * F05.peelingTime P) *
      ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul' (by simp only [h, ite_true]; exact tail_sum hP) ?_
    calc _ ≤ ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (10 * F05.peelingTime P) :=
          Finset.prod_le_prod fun j hj => by
            simp only [h, ite_eq_right (Finset.ne_of_mem_erase hj)]; exact green_sum hP
      _ = _ := by simp [Finset.card_erase_of_mem]
  have hone : ∀ e, (∑' Y, S13.gaussianWeight P 1 0 Y * (∏ j, sweepPart c R P Y i j) *
        Q {a | Y ∈ completionFiber c a e}) ≤ B := by
    intro e
    calc _ ≤ ∑' Y, (ENNReal.ofReal C * ∏ b, ENNReal.ofReal (blockScale c b P)) *
          (S13.gaussianWeight P 1 0 Y * ∏ j, h j (sweepEnd c Y j)) := by
          refine ENNReal.tsum_le_tsum fun Y => ?_
          refine (mul_le_mul' le_rfl (hC e Y)).trans (le_of_eq ?_)
          rw [Finset.prod_mul_distrib, ← hprod]
          ring
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, hB]
          gcongr
          exact (ends_total hx hP.le h).2.trans (by gcongr)
  have hmeas : ∀ f : BlockAtoms c → ℝ≥0∞, Measurable f := fun f => measurable_of_countable f
  simp_rw [tail_eq R P _ i hi]
  rw [lintegral_tsum fun e => (hmeas _).aemeasurable]
  calc _ ≤ ∑' e, chunkWeight c P e * B := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [lintegral_tsum fun Y => (hmeas _).aemeasurable]
        refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl (chunkWeight c P e)) (hone e))
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun Y => ?_
        set Φ := ∏ j, sweepPart c R P Y i j
        have hind : ∀ a, chunkWeight c P e *
            (S13.fiberMass (completionFiber c a e) P 1 0 Y * Φ) =
            {a | Y ∈ completionFiber c a e}.indicator
              (fun _ => chunkWeight c P e * (S13.gaussianWeight P 1 0 Y * Φ)) a := by
          intro a
          by_cases ha : Y ∈ completionFiber c a e
          · rw [Set.indicator_of_mem (show a ∈ {a | Y ∈ completionFiber c a e} from ha),
              S13.fiberMass, ite_eq_left ha]
          · rw [Set.indicator_of_notMem (show a ∉ {a | Y ∈ completionFiber c a e} from ha),
              S13.fiberMass, ite_eq_right ha, zero_mul, mul_zero]
        simp_rw [hind]
        rw [lintegral_indicator_const (to_countable _).measurableSet]
        ring
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; gcongr; exact chunk_total c hP.le

/-- The scale of P1298 times the scale of P1302 is at most one. -/
theorem scales_le (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) :
    P1298.completionScale c P * ENNReal.ofReal (nuisanceScale c P) ≤ 1 := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  have hq := Real.sqrt_pos.2 hP0
  have hr : c.firsts ≤ P1298.completionRank c + ∑ b, blockRank c b := P1431.rank_le c
  have h1 : Fintype.card {j : Fin c.key.schema.chunks // ¬ c.chunkRetained j} = freeChunks c := by
    rw [Fintype.card_subtype, freeChunks]
  have h2 : Fintype.card {i : Fin c.key.schema.sweeps // ¬ c.sweepRetained i.val} =
      freeSweeps c := by
    rw [Fintype.card_subtype, freeSweeps]
  rw [P1298.completionScale, h1, h2, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one,
    nuisanceScale, zpow_natCast, zpow_natCast, sub_eq_add_neg, zpow_add₀ hP0.ne', zpow_neg]
  have h3 : P ^ ((c.firsts : ℤ) - ∑ b, (blockRank c b : ℤ)) ≤ P ^ P1298.completionRank c := by
    rw [← zpow_natCast]
    refine zpow_le_zpow_right₀ hP.le ?_
    have : (c.firsts : ℤ) ≤ P1298.completionRank c + ∑ b, (blockRank c b : ℤ) := by exact_mod_cast hr
    linarith
  have h4 : P ^ (2 * (freeSweeps c : ℤ)) = (P ^ 2) ^ freeSweeps c := by
    rw [zpow_mul, zpow_natCast]; norm_cast
  rw [h4]
  set A := P ^ ((c.firsts : ℤ) - ∑ b, (blockRank c b : ℤ))
  set B := P ^ P1298.completionRank c with hB
  have hB0 : 0 < B := by positivity
  have hT' := (pow_pos hT (freeSweeps c)).ne'
  have hq' := (pow_pos hq (freeChunks c)).ne'
  have hP' := (pow_pos (pow_pos hP0 2) (freeSweeps c)).ne'
  calc _ = A / B := by rw [div_pow]; field_simp
    _ ≤ 1 := (div_le_one hB0).2 h3

end CriticalFK.P1496
