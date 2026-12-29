import CriticalFK.P562RawMass
import CriticalFK.S12DefsBridges

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace CriticalFK.P1297
open I01

def rawWordWeight (w : List S08.RawMove) : ℝ≥0∞ :=
  (w.map fun z => ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod

theorem rawMove_probability (h : S08.E5_1) :
    IsProbabilityMeasure (S08.rawMoveLaw S03.cStar S03.f S03.gTilde) := by
  constructor
  simpa [S08.rawMoveLaw, Measure.sum_apply, Measure.smul_apply] using h.2.2.1

theorem rawMove_singleton (a : S08.RawMove) :
    S08.rawMoveLaw S03.cStar S03.f S03.gTilde {a} =
      ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde a) := by
  rw [S08.rawMoveLaw, Measure.sum_apply _ (measurableSet_singleton a), tsum_eq_single a]
  · simp
  · intro c hc
    simp [hc]

theorem wordEndpoint_ofFn {n : ℕ} (w : Fin n → S08.RawMove) :
    wordEndpoint (List.ofFn w) = S12.integerEndpoint w := by
  apply Prod.ext
  · simp only [wordEndpoint, List.map_ofFn, List.sum_ofFn, S12.integerEndpoint,
      Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases h : (w i).1 <;> simp [h]
  · simp only [wordEndpoint, List.map_ofFn, List.sum_ofFn, S12.integerEndpoint,
      Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases h : (w i).1 <;> simp [h]

theorem rawWord_singleton (h : S08.E5_1) {n : ℕ} (w : Fin n → S08.RawMove) :
    S08.rawWordLaw S03.cStar S03.f S03.gTilde n {w} = rawWordWeight (List.ofFn w) := by
  have := rawMove_probability h
  rw [S08.rawWordLaw, Measure.pi_singleton, rawWordWeight, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => rawMove_singleton (w i)

/-- Summing exact word weights over a fixed length and endpoint gives the
endpoint probability, including length zero. -/
theorem rawWords_endpoint_sum (h : S08.E5_1) (n : ℕ) (z : S12.IntegerEndpoint) :
    (∑' w : List S08.RawMove,
      if w.length = n ∧ wordEndpoint w = z then rawWordWeight w else 0) =
        S12.endpointLaw n {z} := by
  have hsupp : Function.support (fun w : List S08.RawMove =>
      if w.length = n ∧ wordEndpoint w = z then rawWordWeight w else 0) ⊆
      range (List.ofFn : (Fin n → S08.RawMove) → List S08.RawMove) := by
    intro w hw
    have hl : w.length = n := by
      by_contra hn
      exact hw (by simp [hn])
    subst n
    exact ⟨w.get, List.ofFn_get w⟩
  rw [← List.ofFn_injective.tsum_eq hsupp]
  simp only [List.length_ofFn, true_and, wordEndpoint_ofFn]
  simp_rw [← rawWord_singleton h]
  rw [S12.endpointLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  rw [show (S12.integerEndpoint ⁻¹' {z} : Set (Fin n → S08.RawMove)) =
    {w | S12.integerEndpoint w = z} by ext w; simp]
  simpa [Set.indicator_apply] using
    Measure.tsum_indicator_apply_singleton
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde n)
      {w | S12.integerEndpoint w = z} MeasurableSet.of_discrete

def sweepScalarMass (c : FiniteChartCode) (P : ℝ)
    (Y : F07.IntVec c.firsts) (i : Fin c.key.schema.sweeps) (n : ℕ) : ℝ≥0∞ :=
  if c.sweepRetained i.val then (if n = 0 then 1 else 0) else
    S13.positiveCountMass (F05.peelingTime P) n *
      S12.endpointLaw n {(firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))}

def sweepWordMass (c : FiniteChartCode) (P : ℝ)
    (Y : F07.IntVec c.firsts) (i : Fin c.key.schema.sweeps) (w : List S08.RawMove) : ℝ≥0∞ :=
  if c.sweepRetained i.val then (if w = [] then 1 else 0) else
    if wordEndpoint w = (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i)) then
      S13.positiveCountMass (F05.peelingTime P) w.length * rawWordWeight w else 0

/-- The finite duration marginal is tilted by the endpoint likelihood;
normalizing the duration Gaussian alone would change the sampler. -/
theorem sweepWordMass_length_sum (h : S08.E5_1) (c : FiniteChartCode) (P : ℝ)
    (Y : F07.IntVec c.firsts) (i : Fin c.key.schema.sweeps) (n : ℕ) :
    (∑' w, if w.length = n then sweepWordMass c P Y i w else 0) =
      sweepScalarMass c P Y i n := by
  by_cases hi : c.sweepRetained i.val
  · simp only [sweepWordMass, sweepScalarMass, hi, ite_true]
    rw [tsum_eq_single []]
    · simp [eq_comm]
    · intro w hw
      simp [hw]
  · simp only [sweepWordMass, sweepScalarMass, hi, ite_false]
    calc
      _ = ∑' w, S13.positiveCountMass (F05.peelingTime P) n *
          (if w.length = n ∧ wordEndpoint w =
            (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))
            then rawWordWeight w else 0) := by
        apply tsum_congr
        intro w
        split_ifs <;> simp_all
      _ = _ := by rw [ENNReal.tsum_mul_left, rawWords_endpoint_sum h]

def scalarNuisanceMass (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts)
    (lengths : Fin c.key.schema.sweeps → ℕ) : ℝ≥0∞ :=
  (∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))) *
  S13.fiberMass (completionFiber c a e) P 1 0 Y *
  ∏ i, sweepScalarMass c P Y i (lengths i)

/-- Exact unnormalized scalar marginal of the nuisance stage. -/
theorem nuisanceMass_lengths_sum (h : S08.E5_1) (c : FiniteChartCode) (P : ℝ)
    (a : BlockAtoms c) (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts)
    (lengths : Fin c.key.schema.sweeps → ℕ) :
    (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      if (fun i => (w i).length) = lengths then nuisanceMass c P a (e, Y, w) else 0) =
      scalarNuisanceMass c P a e Y lengths := by
  have he (w : Fin c.key.schema.sweeps → List S08.RawMove) :
      (if (fun i => (w i).length) = lengths then nuisanceMass c P a (e, Y, w) else 0) =
      ((∏ j, if c.chunkRetained j then (if e j = 0 then 1 else 0) else
        ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P)))) *
        S13.fiberMass (completionFiber c a e) P 1 0 Y) *
        ∏ i, if (w i).length = lengths i then sweepWordMass c P Y i (w i) else 0 := by
    by_cases hw : (fun i => (w i).length) = lengths
    · have hh (i) : (w i).length = lengths i := congrFun hw i
      simp [hh, nuisanceMass, sweepWordMass, rawWordWeight]
    · have hh : ∃ i, (w i).length ≠ lengths i := by
        by_contra hn
        apply hw
        funext i
        exact not_not.mp (not_exists.mp hn i)
      obtain ⟨i, hi⟩ := hh
      rw [ite_eq_right hw]
      have hz : (∏ i, if (w i).length = lengths i then sweepWordMass c P Y i (w i) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      rw [hz, mul_zero]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, P562.tsum_fin_dependent_prod
    (fun i (w : List S08.RawMove) =>
      if w.length = lengths i then sweepWordMass c P Y i w else 0)]
  simp_rw [sweepWordMass_length_sum h]
  rfl

end CriticalFK.P1297
