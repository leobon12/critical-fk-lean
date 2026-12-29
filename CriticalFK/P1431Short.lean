import CriticalFK.P1431Sums

/-! A retained duration of a reference block is below δ·T_P with probability at most C·δ. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1431
open I01 P1298

/-- Decorated words weighted by functions of their lengths. -/
theorem decorated_sum (s : ℕ) (g : Fin s → ℕ → ℝ≥0∞) :
    (∑' a : Σ lengths : Fin s → ℕ,
        ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration,
      ∏ i, g i (a.1 i) *
        ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 i k).1) *
          stepDecorationMass (a.2 i k).1 (a.2 i k).2) = ∏ i, ∑' n, g i n := by
  rw [ENNReal.tsum_sigma']
  calc
    _ = ∑' lengths : Fin s → ℕ, ∏ i, g i (lengths i) := by
      apply tsum_congr
      intro lengths
      rw [P562.tsum_fin_dependent_prod
        (fun i (w : Fin (lengths i) → S08.RawMove × StepDecoration) => g i (lengths i) *
          ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (w k).1) *
            stepDecorationMass (w k).1 (w k).2)]
      apply Finset.prod_congr rfl
      intro i _
      rw [ENNReal.tsum_mul_left,
        P309.tsum_fin_prod (lengths i) (fun _ (z : S08.RawMove × StepDecoration) =>
          ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z.1) *
            stepDecorationMass z.1 z.2)]
      simp only [P562.decorated_step_sum raw_law, Finset.prod_const_one, mul_one]
    _ = _ := P309.tsum_fin_prod _ _

theorem raw_short (s t : ℕ) (P : ℝ) (hP : 1 < P) (i : Fin s) (δ : ℝ) (hδ : 0 < δ) :
    ∑' a : S13.RawReferenceStage StepDecoration s t,
        (if (a.1.1 i : ℝ) < δ * F05.peelingTime P then
          S13.rawReferenceMass stepDecorationMass P a else 0) ≤
      ENNReal.ofReal (2 * Real.exp 1 * δ) *
        ∑' a : S13.RawReferenceStage StepDecoration s t,
          S13.rawReferenceMass stepDecorationMass P a := by
  set T := F05.peelingTime P with hTdef
  have hT : 1 < T := one_lt_peeling hP
  let dw (a : Σ lengths : Fin s → ℕ,
      ∀ i, Fin (lengths i) → S08.RawMove × StepDecoration) (j : Fin s) : ℝ≥0∞ :=
    ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.2 j k).1) *
        stepDecorationMass (a.2 j k).1 (a.2 j k).2
  let cw (a : Σ _ : Fin t → ℕ, Fin t → List ℕ) : ℝ≥0∞ :=
    ∏ j, S13.positiveCountMass P (a.1 j) * S13.chunkMass (a.1 j) (a.2 j)
  let g (j : Fin s) (n : ℕ) : ℝ≥0∞ :=
    if j = i then (if (n : ℝ) < δ * T then S13.positiveCountMass T n else 0)
      else S13.positiveCountMass T n
  have e1 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      (if (a.1.1 i : ℝ) < δ * T then S13.rawReferenceMass stepDecorationMass P a else 0) =
        (∏ j, g j (a.1.1 j) * dw a.1 j) * cw a.2 := by
    intro a
    split_ifs with h
    · refine congrArg (· * cw a.2) (Finset.prod_congr rfl fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp only [g, h, ite_true]; rfl
      · simp only [g, hj, ite_false]; rfl
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, h]), zero_mul]
  have e2 : ∀ a : S13.RawReferenceStage StepDecoration s t,
      S13.rawReferenceMass stepDecorationMass P a =
        (∏ j, S13.positiveCountMass T (a.1.1 j) * dw a.1 j) * cw a.2 := fun a => rfl
  rw [tsum_congr e1, tsum_congr e2, ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [show (∑' a, ∏ j, g j (a.1 j) * dw a j) = _ from decorated_sum s g,
    show (∑' a, ∏ j, S13.positiveCountMass T (a.1 j) * dw a j) = _ from
      decorated_sum s fun _ n => S13.positiveCountMass T n, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun _ => ∑' n, S13.positiveCountMass T n) (Finset.mem_univ i),
    ← mul_assoc]
  refine mul_le_mul' ?_ (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
  · simp only [g, ite_true]
    refine (count_short T (δ * T) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_right (count_lower T hT) _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(δ * T)) * this
  · simp only [g, Finset.ne_of_mem_erase hj, ite_false]

theorem first_short (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (hP : 1 < P)
    (i : Fin (compiledLayout c b).sweeps.length) (δ : ℝ) (hδ : 0 < δ) :
    referenceBlockLaw c b P {z | (z.1.1.1.1 i : ℝ) < δ * F05.peelingTime P} ≤
      ENNReal.ofReal (2 * Real.exp 1 * δ) := by
  let mass := S13.rawReferenceMass (sweeps := (compiledLayout c b).sweeps.length)
    (chunks := (compiledLayout c b).chunks.length) stepDecorationMass P
  let M := S13.atomicLaw (P1402.blockMass (compiledLayout c b) P)
  let S : Set (ReferenceRaw (compiledLayout c b).sweeps.length
    (compiledLayout c b).chunks.length) := {a | (a.1.1 i : ℝ) < δ * F05.peelingTime P}
  have htop : M univ ≠ ∞ := (P562.block_total_lt_top raw_law _ P hP).ne
  have hsum : M univ = ∑' a, mass a := (P1402.block_total _ P).trans (P309.atomicLaw_univ _)
  have hbig : M S ≤ ENNReal.ofReal (2 * Real.exp 1 * δ) * M univ := by
    rw [hsum]
    refine le_trans (le_of_eq ?_) (raw_short _ _ P hP i δ hδ)
    refine (P1402.block_sees _ P S fun a a' h _ ha => ?_).trans ?_
    · change (a'.1.1 i : ℝ) < _
      rw [← h]; exact ha
    change S13.atomicLaw mass _ = _
    rw [S13.atomicLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun a => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases ha : (a.1.1 i : ℝ) < δ * F05.peelingTime P
    · rw [indicator_of_mem (show a ∈ S from ha), ite_eq_left ha, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (show a ∉ S from ha), ite_eq_right ha, mul_zero]
  have h0 : M univ ≠ 0 := block_mass_ne_zero c b P hP
  refine (le_of_eq (reference_first (chartReferenceRecipe c b) P S)).trans ?_
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul]
  calc _ ≤ (M univ)⁻¹ * (ENNReal.ofReal (2 * Real.exp 1 * δ) * M univ) := mul_le_mul_right hbig _
    _ = ENNReal.ofReal (2 * Real.exp 1 * δ) * ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- All retained durations are at least δ·T_P. -/
def longBlocks (c : FiniteChartCode) (δ P : ℝ) : Set (BlockAtoms c) :=
  {a | ∀ b i, δ * F05.peelingTime P ≤ ((a b).1.1.1.1 i : ℝ)}

def sweepTotal (c : FiniteChartCode) : ℝ :=
  ∑ b : Fin c.blocks, ((compiledLayout c b).sweeps.length : ℝ)

theorem short_blocks (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun b => referenceBlockLaw c b P) (longBlocks c δ P)ᶜ ≤
      ENNReal.ofReal (sweepTotal c * (2 * Real.exp 1 * δ)) := by
  have := fun b => blockLaw_probability c b P
  let E (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) : Set (BlockAtoms c) :=
    {a | ((a b).1.1.1.1 i : ℝ) < δ * F05.peelingTime P}
  have hsub : (longBlocks c δ P)ᶜ ⊆ ⋃ b, ⋃ i, E b i := by
    intro a ha
    simp only [longBlocks, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at ha
    obtain ⟨b, i, h⟩ := ha
    exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨i, h⟩⟩
  have hE : ∀ b i, (Measure.pi fun b => referenceBlockLaw c b P) (E b i) ≤
      ENNReal.ofReal (2 * Real.exp 1 * δ) := by
    intro b i
    have h := (measurePreserving_eval (fun b => referenceBlockLaw c b P) b).measure_preimage
      (s := {z | (z.1.1.1.1 i : ℝ) < δ * F05.peelingTime P})
      (Set.to_countable _).measurableSet.nullMeasurableSet
    exact (le_of_eq h).trans (first_short c b P hP i δ hδ)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun b _ => (measure_iUnion_le _).trans
    ((le_of_eq (tsum_fintype _)).trans (Finset.sum_le_sum fun i _ => hE b i))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  rw [← Finset.sum_mul, ENNReal.ofReal_mul h1, sweepTotal,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp only [ENNReal.ofReal_natCast]
  exact le_rfl

end CriticalFK.P1431
