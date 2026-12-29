import CriticalFK.P966Words
import CriticalFK.P1302Lattice

/-! P884: the first stage. Only the finitely many counts see the size; their laws have exponential
tails, and on a bounded range of the counts the masses at two comparable sizes are comparable. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P884
open I01 P966

/-- All counts are at most K times their scale. -/
def counts (s t : ℕ) (K P : ℝ) : Set (ReferenceRaw s t) :=
  {a | (∀ i, (a.1.1 i : ℝ) ≤ K * F05.peelingTime P) ∧ ∀ j, (a.2.1 j : ℝ) ≤ K * P}

theorem long_list {S : Type} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (ρ : Measure S) [IsProbabilityMeasure ρ] {τ : ℝ} (hτ : 2 ≤ τ) (R : ℝ) :
    ∑' l, {l : List S | R * τ < l.length}.indicator (listMass ρ τ) l ≤
      ENNReal.ofReal (tailC * Real.exp (-R / 2)) * countTotal τ := by
  have h := list_tail ρ hτ R (E := {l : List S | R * τ < l.length}) (B := ∅) (by
    intro n hn x _ hx
    have : R * τ < n := by simpa [start] using hx
    linarith)
  simpa using h

theorem counts_law (s t : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ P : ℝ, 2 ≤ P →
    2 ≤ F05.peelingTime P → stageLaw s t P (counts s t K P)ᶜ ≤ ENNReal.ofReal δ := by
  have hlim : Tendsto (fun K : ℝ => (s + t : ℝ) * (tailC * Real.exp (-K / 2))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)))).const_mul tailC).const_mul
        (s + t : ℝ)
    simpa [Function.comp_def, neg_div] using h
  obtain ⟨K, hK, hK0⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  refine ⟨K, hK0, fun P hP hT => ?_⟩
  set q := ENNReal.ofReal (tailC * Real.exp (-K / 2)) with hq
  have h1 : (counts s t K P)ᶜ ⊆
      (⋃ i : Fin s, {a | List.ofFn (a.1.2 i) ∈ {l : List DecoStep | K * F05.peelingTime P < l.length}}) ∪
      ⋃ j : Fin t, {a | a.2.2 j ∈ {l : List ℕ | K * P < l.length} ∨ (a.2.2 j).length ≠ a.2.1 j} := by
    intro a ha
    by_contra hn
    refine ha ⟨fun i => ?_, fun j => ?_⟩
    · by_contra h
      refine hn (Or.inl (mem_iUnion.2 ⟨i, ?_⟩))
      change K * F05.peelingTime P < (List.ofFn (a.1.2 i)).length
      rw [List.length_ofFn]; exact not_le.1 h
    · by_contra h
      refine hn (Or.inr (mem_iUnion.2 ⟨j, ?_⟩))
      by_cases hl : (a.2.2 j).length = a.2.1 j
      · left
        change K * P < (a.2.2 j).length
        rw [hl]; exact not_le.1 h
      · exact Or.inr hl
  have hP1 : 1 < P := by linarith
  calc _ ≤ ∑ _i : Fin s, q + ∑ _j : Fin t, q := by
        refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
        · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
            stage_sweep hP1 i (long_list decoLaw hT K))
        · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ =>
            stage_chunk hP1 j (long_list geoLaw hP K))
    _ = ENNReal.ofReal ((s + t : ℝ) * (tailC * Real.exp (-K / 2))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
        simp [hq, add_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hK.le

theorem count_compare {S T K M : ℝ} (hS : 0 < S) (hK : 0 < K) (hTS : T ≤ M * S)
    {n : ℕ} (hn : (n : ℝ) ≤ K * T) : S13.positiveCountMass T n ≤
      ENNReal.ofReal (Real.exp ((K * M + 1) ^ 2 / 2)) * S13.positiveCountMass S n := by
  unfold S13.positiveCountMass
  split_ifs
  · exact zero_le
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : (n : ℝ) / S ≤ K * M := by
      rw [div_le_iff₀ hS]; nlinarith
    have h2 : 0 ≤ (n : ℝ) / S := by positivity
    nlinarith [sq_nonneg ((n : ℝ) / T - 1)]

theorem total_compare {S T M : ℝ} (hS : 1 ≤ S) (hT : 2 ≤ T) (hM : 0 < M) (hST : S ≤ M * T) :
    countTotal S ≤ ENNReal.ofReal (20 * M * Real.exp (1 / 2)) * countTotal T := by
  calc _ ≤ ENNReal.ofReal (10 * S) := P1302.count_sum_le hS
    _ ≤ ENNReal.ofReal (20 * M * Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp (-1 / 2) * (T / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
        calc 10 * S ≤ 10 * (M * T) := by linarith
          _ = _ := by linear_combination (-(10 * M * T)) * this
    _ ≤ _ := mul_le_mul_right (total_lower hT) _

theorem stage_atom {s t : ℕ} {P : ℝ} (hP : 1 < P) (a : ReferenceRaw s t) :
    let Z := (∏ _i : Fin s, countTotal (F05.peelingTime P)) * ∏ _j : Fin t, countTotal P
    stageLaw s t P {a} = Z⁻¹ * S13.rawReferenceMass stepDecorationMass P a ∧ Z ≠ 0 ∧ Z ≠ ⊤ := by
  intro Z
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have h0 : Z ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => total_pos hT)
    (Finset.prod_ne_zero_iff.2 fun _ _ => total_pos hP0)
  have h1 : Z ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => total_top hT)
    (ENNReal.prod_ne_top fun _ _ => total_top hP0)
  have hu : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ
      = Z := by rw [P309.atomicLaw_univ, stage_total]
  refine ⟨?_, h0, h1⟩
  rw [stageLaw, S13.normalizeOr, hu, ite_eq_right (not_or.2 ⟨h0, h1⟩), Measure.smul_apply,
    atomic_single, smul_eq_mul]

/-- Dividing two comparable masses by comparable totals. -/
theorem divide_compare {w w' Z Z' c c' : ℝ≥0∞} (h0 : Z ≠ 0) (h1 : Z ≠ ∞) (h0' : Z' ≠ 0) (h1' : Z' ≠ ∞)
    (hw : w' ≤ c * w) (hZ : Z ≤ c' * Z') : Z'⁻¹ * w' ≤ c * c' * (Z⁻¹ * w) := by
  have h2 : Z'⁻¹ ≤ c' * Z⁻¹ := by
    calc Z'⁻¹ = Z'⁻¹ * (Z * Z⁻¹) := by rw [ENNReal.mul_inv_cancel h0 h1, mul_one]
      _ ≤ Z'⁻¹ * (c' * Z' * Z⁻¹) := by gcongr
      _ = c' * Z⁻¹ * (Z' * Z'⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel h0' h1', mul_one]
  calc _ ≤ c' * Z⁻¹ * (c * w) := mul_le_mul' h2 hw
    _ = _ := by ring

/-- **On bounded counts the first stages at comparable sizes are comparable.** -/
theorem stage_compare (s t : ℕ) {K M : ℝ} (hK : 0 < K) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧
    ∀ P P' : ℝ, 2 ≤ P → 2 ≤ P' → 2 ≤ F05.peelingTime P → 2 ≤ F05.peelingTime P' →
      P ≤ M * P' → P' ≤ M * P → F05.peelingTime P ≤ M * F05.peelingTime P' →
      F05.peelingTime P' ≤ M * F05.peelingTime P → ∀ a ∈ counts s t K P',
      stageLaw s t P' {a} ≤ ENNReal.ofReal C * stageLaw s t P {a} := by
  set A := Real.exp ((K * M + 1) ^ 2 / 2)
  set B := 20 * M * Real.exp (1 / 2)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := by positivity
  refine ⟨A ^ s * A ^ t * (B ^ s * B ^ t), by positivity, ?_⟩
  intro P P' hP hP' hT hT' h1 h2 h3 h4 a ha
  obtain ⟨e, z0, z1⟩ := stage_atom (show 1 < P by linarith) a
  obtain ⟨e', z0', z1'⟩ := stage_atom (show 1 < P' by linarith) a
  rw [e, e', ENNReal.ofReal_mul (by positivity)]
  refine divide_compare z0 z1 z0' z1' ?_ ?_
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hA.le, ENNReal.ofReal_pow hA.le]
    unfold S13.rawReferenceMass
    rw [mul_mul_mul_comm]
    refine mul_le_mul' ?_ ?_
    · calc _ ≤ ∏ i : Fin s, (ENNReal.ofReal A * (S13.positiveCountMass (F05.peelingTime P) (a.1.1 i) *
            ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.1.2 i k).1) *
              stepDecorationMass (a.1.2 i k).1 (a.1.2 i k).2)) := by
            refine Finset.prod_le_prod fun i _ => ?_
            rw [← mul_assoc]
            exact mul_le_mul_left (count_compare (by linarith) hK h4 (ha.1 i)) _
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    · calc _ ≤ ∏ j : Fin t, (ENNReal.ofReal A * (S13.positiveCountMass P (a.2.1 j) *
            S13.chunkMass (a.2.1 j) (a.2.2 j))) := by
            refine Finset.prod_le_prod fun j _ => ?_
            rw [← mul_assoc]
            exact mul_le_mul_left (count_compare (by linarith) hK h2 (ha.2 j)) _
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hB.le, ENNReal.ofReal_pow hB.le,
      mul_mul_mul_comm]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' (total_compare (by linarith) hT' hM h3) _)
      (pow_le_pow_left' (total_compare (by linarith) hP' hM h1) _)

end CriticalFK.P884
