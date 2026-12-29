import CriticalFK.P1956Word
import CriticalFK.P1431Total

/-! P1956: the free sum over all nuisance variables, all free sweeps long, with a property of each word whose layers are known. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1956
open I01 P1298 P1431

/-- Nuisance stages whose free words are long and have the property Q, which may read the first integers. -/
def goodStage (c : FiniteChartCode) (δ P : ℝ) (Q : F07.IntVec c.firsts → ℕ → List S08.RawMove → Prop) : Set (NuisanceStage c) :=
  {n | ∀ i : FreeSweep c, δ * F05.peelingTime P ≤ ((n.2.2 i.1).length : ℝ) ∧ Q n.2.1 i.1.val (n.2.2 i.1)}

/-- All Gaussian coordinates. -/
theorem gauss_all (D : ℕ) (P : ℝ) (hP : 1 ≤ P) :
    ∑' Y : Fin D → ℤ, S13.gaussianWeight P 1 0 Y ≤ ENNReal.ofReal (4 * Real.exp 1 * P) ^ D := by
  have e : ∀ Y : Fin D → ℤ, S13.gaussianWeight P 1 0 Y = ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / P) ^ 2 / 2)) := by
    intro Y
    rw [P309.gaussianWeight_prod]
    exact Finset.prod_congr rfl fun k _ => by simp
  rw [tsum_congr e, P309.tsum_fin_prod D fun _ (y : ℤ) => ENNReal.ofReal (Real.exp (-((y : ℝ) / P) ^ 2 / 2)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left' (gauss_sum P hP) D

theorem free_event (c : FiniteChartCode) (δ P : ℝ) (hP : 1 < P) (Q : F07.IntVec c.firsts → ℕ → List S08.RawMove → Prop) (M : ℕ → ℝ≥0∞)
    (h : ∀ Y i z, layer P δ (Q Y i) z ≤ M i) :
    ∑' n : NuisanceStage c, (if n ∈ goodStage c δ P Q then freeMass c P n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (4 * Real.exp 1 * P) ^ c.firsts * ∏ i : FreeSweep c, M i.1.val) := by
  set T := F05.peelingTime P
  let ch (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P))))
  let f (Y : F07.IntVec c.firsts) (i : Fin c.key.schema.sweeps) (w : List S08.RawMove) : ℝ≥0∞ :=
    if ¬ c.sweepRetained i.val → δ * T ≤ (w.length : ℝ) ∧ Q Y i.val w then P1297.sweepWordMass c P Y i w else 0
  have e1 : ∀ n : NuisanceStage c, (if n ∈ goodStage c δ P Q then freeMass c P n else 0) =
      ch n.1 * (S13.gaussianWeight P 1 0 n.2.1 * ∏ i, f n.2.1 i (n.2.2 i)) := by
    intro n
    have e2 : ∏ i, f n.2.1 i (n.2.2 i) = if n ∈ goodStage c δ P Q then ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i) else 0 := by
      simp only [f]
      rw [Finset.prod_ite_zero]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      exact ⟨fun h i => h i.1 (Finset.mem_univ _) i.2, fun h i _ hi => h ⟨i, hi⟩⟩
    rw [e2, freeMass]
    split_ifs
    · exact mul_assoc _ _ _
    · simp
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove, ∏ i, f Y i (w i)) ≤
      ∏ i : FreeSweep c, M i.1.val := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => f Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps => ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans (Finset.prod_le_prod fun i _ => ?_)
    · have h2 := not_not.1 i.2
      simp only [f, P1297.sweepWordMass, h2, ite_true, not_true, false_implies, tsum_ite_eq, le_refl]
    · refine le_trans (le_of_eq ?_) (h Y i.1.val (firstValue c Y (.sweepLeft i.1), firstValue c Y (.sweepRight i.1)))
      rw [← layer_list]
      refine tsum_congr fun w => ?_
      simp only [f, P1297.sweepWordMass, i.2, not_false_eq_true, true_implies, ite_false]
      by_cases a1 : δ * T ≤ (w.length : ℝ) ∧ Q Y i.1.val w <;>
        by_cases a2 : wordEndpoint w = (firstValue c Y (.sweepLeft i.1), firstValue c Y (.sweepRight i.1)) <;> simp [a1, a2, T]
  rw [tsum_congr e1, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' (chunk_free_sum c P hP) ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (gauss_all _ P hP.le) _

end CriticalFK.P1956
