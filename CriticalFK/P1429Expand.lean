import CriticalFK.P1429Layer
import CriticalFK.P1429Algebra

/-! The scaled completion mass is a double sum over the free discrepancies and the first-scale
integers; for given integers the sweeps are independent layers. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1429
open I01 P1298

abbrev Sweeps (c : FiniteChartCode) := Fin c.key.schema.sweeps → ℝ × S12.SidePath
abbrev Coord (c : FiniteChartCode) := (Free c → ℝ) × (Fin c.firsts → ℝ)

def ends (c : FiniteChartCode) (Y : Fin c.firsts → ℤ) (i : Fin c.key.schema.sweeps) : ℤ × ℤ :=
  (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))

def atomMass (c : FiniteChartCode) (m : ℕ) (P : ℝ) (Y : Fin c.firsts → ℤ)
    (i : Fin c.key.schema.sweeps) (w : List S08.RawMove) : ℝ≥0∞ :=
  if c.sweepRetained i.val then (if w = [] then 1 else 0) else layerMass m P (ends c Y i) w

def wordPoint (P : ℝ) (w : List S08.RawMove) : ℝ × S12.SidePath :=
  ((w.length : ℝ) / F05.peelingTime P, stepWordPath P w)

def layer (c : FiniteChartCode) (m : ℕ) (P : ℝ) (Y : Fin c.firsts → ℤ)
    (i : Fin c.key.schema.sweeps) : Measure (ℝ × S12.SidePath) :=
  Measure.sum fun w => atomMass c m P Y i w • Measure.dirac (wordPoint P w)

/-- The empty word. -/
def nilPoint : ℝ × S12.SidePath := (0, stepWordPath 0 [])

theorem layer_retained (c : FiniteChartCode) (m : ℕ) (P : ℝ) (Y : Fin c.firsts → ℤ)
    (i : Fin c.key.schema.sweeps) (hi : c.sweepRetained i.val) :
    layer c m P Y i = Measure.dirac nilPoint := by
  ext s hs
  rw [layer, Measure.sum_apply _ hs, tsum_eq_single []]
  · have : wordPoint P [] = nilPoint := by
      simp only [wordPoint, nilPoint, stepWordPath_nil P 0, List.length_nil, Nat.cast_zero,
        zero_div]
    simp [atomMass, hi, this]
  · intro w hw
    simp [atomMass, hi, hw]

theorem layer_free (c : FiniteChartCode) (m : ℕ) (P : ℝ) (Y : Fin c.firsts → ℤ)
    (i : Fin c.key.schema.sweeps) (hi : ¬ c.sweepRetained i.val) :
    layer c m P Y i = sweepLayer m P (ends c Y i) := by
  simp only [layer, atomMass, hi, ite_false]; rfl

/-- The record of free discrepancies, integers and sweeps. -/
def join (c : FiniteChartCode) (z : Coord c × Sweeps c) : NuisanceRecord c :=
  (fun j => if h : c.chunkRetained j then 0 else z.1.1 ⟨j,h⟩, z.1.2, z.2)

theorem join_continuous (c : FiniteChartCode) : Continuous (join c) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_)
    (continuous_fst.snd.prodMk continuous_snd)
  by_cases h : c.chunkRetained j
  · simp only [h, dite_true]; exact continuous_const
  · simp only [h, dite_false]; exact (continuous_apply _).comp continuous_fst.fst

def coord (c : FiniteChartCode) (P : ℝ) (e : Free c → ℤ) (Y : Fin c.firsts → ℤ) : Coord c :=
  (fun i => (e i : ℝ) / Real.sqrt P, fun i => (Y i : ℝ) / P)

theorem join_record (c : FiniteChartCode) (P : ℝ) (e : Free c → ℤ) (Y : Fin c.firsts → ℤ)
    (w : Fin c.key.schema.sweeps → List S08.RawMove) :
    join c (coord c P e Y, fun i => wordPoint P (w i)) =
      nuisanceRecord c P (extend c e, Y, w) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : c.chunkRetained j
  · simp [join, nuisanceRecord, h, extend]
  · simp [join, nuisanceRecord, h, extend, coord]

def scaleReal (c : FiniteChartCode) (P : ℝ) : ℝ :=
  (P ^ completionRank c)⁻¹ * (Real.sqrt P ^ Fintype.card (Free c))⁻¹

def weight (c : FiniteChartCode) (P : ℝ) (e : Free c → ℤ) (Y : Fin c.firsts → ℤ) : ℝ :=
  Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P)) * Real.exp (-(∑ i, ((Y i : ℝ) / P) ^ 2) / 2)

def fibreWeight (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (e : Free c → ℤ)
    (Y : Fin c.firsts → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (scaleReal c P) *
    if rowMap c Y + freeMap c e = base c a then ENNReal.ofReal (weight c P e Y) else 0

theorem scale_split (c : FiniteChartCode) {P : ℝ} (hP : 1 < P) : completionScale c P =
    ENNReal.ofReal (scaleReal c P) * ∏ i : Fin c.key.schema.sweeps,
      if c.sweepRetained i.val then 1 else ENNReal.ofReal (P ^ 2 / F05.peelingTime P) := by
  have h0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  have h1 : (∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then (1:ℝ≥0∞) else
      ENNReal.ofReal (P ^ 2 / F05.peelingTime P)) =
      ENNReal.ofReal (P ^ 2 / F05.peelingTime P) ^
        Fintype.card {i : Fin c.key.schema.sweeps // ¬ c.sweepRetained i.val} := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      Fintype.card_subtype]
  rw [h1, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by
    unfold scaleReal; positivity)]
  rfl

theorem chunk_weight (c : FiniteChartCode) (P : ℝ) (e : Free c → ℤ) :
    (∏ j, if c.chunkRetained j then (if extend c e j = 0 then (1:ℝ≥0∞) else 0) else
      ENNReal.ofReal (Real.exp (-(extend c e j : ℝ) ^ 2 / (2 * P)))) =
      ENNReal.ofReal (Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P))) := by
  have h1 : ∀ j, (if c.chunkRetained j then (if extend c e j = 0 then (1:ℝ≥0∞) else 0) else
      ENNReal.ofReal (Real.exp (-(extend c e j : ℝ) ^ 2 / (2 * P)))) =
      ENNReal.ofReal (Real.exp (-(extend c e j : ℝ) ^ 2 / (2 * P))) := by
    intro j
    by_cases h : c.chunkRetained j
    · simp [h, extend_retained c e j h]
    · simp [h]
  simp only [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => c.chunkRetained j)
    (fun j => (extend c e j : ℝ) ^ 2)]
  rw [Finset.sum_eq_zero fun j _ => by rw [extend_retained c e j.1 j.2]; simp, zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [extend_free]

/-- The scaled mass with its cutoff, factor by factor. -/
theorem mass_split (c : FiniteChartCode) (m : ℕ) {P : ℝ} (hP : 1 < P) (a : BlockAtoms c)
    (e : Free c → ℤ) (Y : Fin c.firsts → ℤ) (w : Fin c.key.schema.sweeps → List S08.RawMove) :
    completionScale c P * (nuisanceMass c P a (extend c e, Y, w) *
      ENNReal.ofReal (recordCut c m (nuisanceRecord c P (extend c e, Y, w)))) =
      fibreWeight c P a e Y * ∏ i, atomMass c m P Y i (w i) := by
  have h1 : ENNReal.ofReal (recordCut c m (nuisanceRecord c P (extend c e, Y, w))) =
      ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else
        ENNReal.ofReal (timeCut m (((w i).length : ℝ) / F05.peelingTime P)) := by
    rw [recordCut, ENNReal.ofReal_prod_of_nonneg fun i _ => by
      split_ifs
      · exact zero_le_one
      · exact (timeCut_mem _ _).1]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp [nuisanceRecord]
  have h2 : S13.fiberMass (completionFiber c a (extend c e)) P 1 0 Y =
      if rowMap c Y + freeMap c e = base c a then
        ENNReal.ofReal (Real.exp (-(∑ i, ((Y i : ℝ) / P) ^ 2) / 2)) else 0 := by
    simp only [S13.fiberMass, fibre_iff, S13.gaussianWeight, Pi.zero_apply, sub_zero, one_pow,
      mul_one]
  rw [h1, scale_split c hP, nuisanceMass, chunk_weight, h2, fibreWeight, weight]
  have h3 : ∀ i : Fin c.key.schema.sweeps, atomMass c m P Y i (w i) =
      (if c.sweepRetained i.val then 1 else ENNReal.ofReal (P ^ 2 / F05.peelingTime P)) *
      (if c.sweepRetained i.val then (if w i = [] then 1 else 0) else
        if wordEndpoint (w i) = (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i))
        then S13.positiveCountMass (F05.peelingTime P) (w i).length *
          ((w i).map fun z =>
            ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod else 0) *
      (if c.sweepRetained i.val then 1 else
        ENNReal.ofReal (timeCut m (((w i).length : ℝ) / F05.peelingTime P))) := by
    intro i
    by_cases hi : c.sweepRetained i.val
    · simp [atomMass, hi]
    · simp only [atomMass, hi, ite_false]
      by_cases hw : wordEndpoint (w i) = ends c Y i
      · have hw' : wordEndpoint (w i) =
          (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i)) := hw
        rw [show layerMass m P (ends c Y i) (w i) = _ from ite_eq_left hw, ite_eq_left hw',
          P1297.rawWordWeight]
        ring
      · have hw' : ¬ wordEndpoint (w i) =
          (firstValue c Y (.sweepLeft i), firstValue c Y (.sweepRight i)) := hw
        rw [show layerMass m P (ends c Y i) (w i) = _ from ite_eq_right hw, ite_eq_right hw']
        simp
  simp only [h3, Finset.prod_mul_distrib]
  by_cases h : rowMap c Y + freeMap c e = base c a
  · simp only [h, ite_true]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  · simp only [h, ite_false]; simp

end CriticalFK.P1429
