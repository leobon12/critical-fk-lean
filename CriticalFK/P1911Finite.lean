import CriticalFK.P534Marks
import CriticalFK.P534Freed
import CriticalFK.P1828Colour
import CriticalFK.P84Area

/-! P1911: **the exact inequality for finite maps.** Every flag d of a map has its Palm weight w_d. `load` is the sum of w_d / (area of the red side of d)
over the flags whose loop has both side areas at least δ and has the point p on its red side. `answer` is the mean of 1 / load over the red side of the
marked loop. Then the mean of `answer` times a function of the map without its central loop, under the exact Palm law, is at most the
mean of this function under the law of the map (`answer_le`). No limit and no error term. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1911
open I01 P1704

section one
variable {n : ℕ+} (M : ST1.Decorated n)

abbrev loopAt (d : ST1.Flag n) : ST1.Interface M.1.val M.2 := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk d

/-- What is left of the sphere without the loop and its blue side. -/
def redSide (L : ST1.Interface M.1.val M.2) : Set (ST1.FlagSphere M.1.val) := (S03.blueSide M L ∪ ST1.interfaceTrace M.1.val M.2 L)ᶜ

theorem redSide_measurable (L : ST1.Interface M.1.val M.2) : MeasurableSet (redSide M L) :=
  ((P84.blueSide_open M L).measurableSet.union (P84.trace_closed M L).measurableSet).compl

def redArea (L : ST1.Interface M.1.val M.2) : ℝ≥0∞ := ST1.area M.1.val (redSide M L)

/-- Both sides have area at least δ. -/
def Big (δ : ℝ≥0∞) (L : ST1.Interface M.1.val M.2) : Prop := δ ≤ ST1.area M.1.val (S03.blueSide M L) ∧ δ ≤ redArea M L

/-- The share of the flag d at the point p, for the weights w. -/
def share (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (d : ST1.Flag n) (p : ST1.FlagSphere M.1.val) : ℝ≥0∞ :=
  if Big M δ (loopAt M d) then (redSide M (loopAt M d)).indicator (fun _ => w d / redArea M (loopAt M d)) p else 0

def load (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (p : ST1.FlagSphere M.1.val) : ℝ≥0∞ := ∑ d, share M w δ d p

/-- The mean of 1/load over the red side of the loop of d. -/
def answer (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (d : ST1.Flag n) : ℝ≥0∞ :=
  if Big M δ (loopAt M d) then (redArea M (loopAt M d))⁻¹ * ∫⁻ p in redSide M (loopAt M d), (load M w δ p)⁻¹ ∂ST1.area M.1.val else 0

variable {M}

theorem share_measurable (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (d : ST1.Flag n) : Measurable (share M w δ d) := by
  unfold share
  split_ifs
  · exact measurable_const.indicator (redSide_measurable M _)
  · exact measurable_const

theorem load_measurable (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) : Measurable (load M w δ) :=
  Finset.measurable_fun_sum _ fun d _ => share_measurable w δ d

theorem inv_measurable (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) : Measurable fun p => (load M w δ p)⁻¹ := (load_measurable w δ).inv

theorem part_measurable' (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) (d : ST1.Flag n) : Measurable fun p => share M w δ d p * (load M w δ p)⁻¹ :=
  (share_measurable w δ d).mul (inv_measurable w δ)

/-- **The weights of the flags, corrected by the answers, sum to at most one.** -/
theorem sum_answer (w : ST1.Flag n → ℝ≥0∞) (δ : ℝ≥0∞) : ∑ d, w d * answer M w δ d ≤ 1 := by
  have e : ∀ d, w d * answer M w δ d = ∫⁻ p, share M w δ d p * (load M w δ p)⁻¹ ∂ST1.area M.1.val := fun d => by
    unfold answer
    by_cases h : Big M δ (loopAt M d)
    · rw [ite_eq_left h, ← mul_assoc, ← div_eq_mul_inv, ← lintegral_const_mul _ (inv_measurable w δ),
        ← lintegral_indicator (redSide_measurable M _)]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ redSide M (loopAt M d) <;> simp [share, h, hp]
    · rw [ite_eq_right h, mul_zero]
      simp [share, h]
  simp only [e]
  rw [← lintegral_finsetSum _ fun d _ => part_measurable' w δ d]
  calc ∫⁻ p, ∑ d, share M w δ d p * (load M w δ p)⁻¹ ∂ST1.area M.1.val = ∫⁻ p, load M w δ p * (load M w δ p)⁻¹ ∂ST1.area M.1.val :=
        lintegral_congr fun p => (Finset.sum_mul ..).symm
    _ ≤ ∫⁻ _, 1 ∂ST1.area M.1.val := lintegral_mono fun p => ENNReal.mul_inv_le_one _
    _ = 1 := by rw [lintegral_one, measure_univ]
end one

/-- The weights of the flags of a map; they do not read the area marks and the seeds. -/
def flagWeight (P : ℝ) (k : ℕ) (c : ST1.F (ST4.size k)) (d : ST1.Flag (ST4.size k)) : ℝ≥0∞ :=
  palmWeight P ⟨k, ((⟨c, ST1.cornerMarks _⟩, fun _ => 0), d)⟩

theorem flagWeight_eq (P : ℝ) (z : PalmSample) : palmWeight P z = flagWeight P z.1 z.2.1.1.1 z.2.2 := rfl

/-- `answer` for a Palm sample. -/
def reply (P : ℝ) (δ : ℝ≥0∞) (z : PalmSample) : ℝ≥0∞ :=
  answer (ST1.representative z.2.1.1.1) (flagWeight P z.1 z.2.1.1.1) δ z.2.2

/-- `reply` read from the map and the flag. -/
def replyAt (P : ℝ) (δ : ℝ≥0∞) (k : ℕ) (q : ST1.F (ST4.size k) × (ST1.Flag (ST4.size k) × Seeds)) : ℝ≥0∞ :=
  answer (ST1.representative q.1) (flagWeight P k q.1) δ q.2.1

theorem replyAt_measurable (P : ℝ) (δ : ℝ≥0∞) (k : ℕ) : Measurable (replyAt P δ k) := by
  refine measurable_from_prod_countable_right fun c => ?_
  have h : Measurable fun d : ST1.Flag (ST4.size k) => replyAt P δ k (c, (d, fun _ => 0)) := measurable_of_countable _
  exact h.comp measurable_fst

theorem reply_eq (P : ℝ) (δ : ℝ≥0∞) (k : ℕ) (x : FiniteSample k × ST1.Flag (ST4.size k)) :
    reply P δ ⟨k, x⟩ = replyAt P δ k (x.1.1.1, (x.2, x.1.2)) := rfl

theorem reply_measurable (P : ℝ) (δ : ℝ≥0∞) : Measurable (reply P δ) := by
  refine P191.measurable_sigma_out _ fun k => ?_
  simp only [reply_eq]
  exact (replyAt_measurable P δ k).comp (reading_measurable k)

/-- The mass of the Palm weights of the maps with k+1 edges. -/
def normal (k : ℕ) (P : ℝ) : ℝ≥0∞ := ∫⁻ z, palmWeight P z ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k)

/-- **The exact inequality.** -/
theorem reply_le (k : ℕ) (P : ℝ) (δ : ℝ≥0∞) {f : (Σ k : ℕ, FiniteSample k) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, normal k P * reply P δ z * meanMarks (f ∘ P534.dropFlag) z ∂exactPalmLaw k P ≤ ∫⁻ s, f ⟨k, s⟩ ∂finiteLaw k := by
  have hF : Measurable (f ∘ P534.dropFlag) := hf.comp P534.dropFlag_measurable
  have hr := reply_measurable P δ
  have hw := P505.palmWeight_measurable P
  have e1 : (fun z => normal k P * reply P δ z * meanMarks (f ∘ P534.dropFlag) z) =
      meanMarks fun z => normal k P * reply P δ z * (f ∘ P534.dropFlag) z := by
    funext z
    have h1 : Measurable fun m : Marks z => (f ∘ P534.dropFlag) (remark z m) :=
      hF.comp ((embed_measurable z.1 z.2.1.1.1 z.2.2).comp (measurable_id.prodMk measurable_const))
    exact (lintegral_const_mul (normal k P * reply P δ z) h1).symm
  have m1 : Measurable fun z => normal k P * reply P δ z * (f ∘ P534.dropFlag) z := (hr.const_mul _).mul hF
  have m2 : Measurable fun z => palmWeight P z * (reply P δ z * (f ∘ P534.dropFlag) z) := hw.mul (hr.mul hF)
  rw [e1, P534.exact_redraw k P m1]
  unfold exactPalmLaw S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw m1]
  have e2 : ∫⁻ z, (palmWeight P * fun z => normal k P * reply P δ z * (f ∘ P534.dropFlag) z) z ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k) =
      normal k P * ∫⁻ z, palmWeight P z * (reply P δ z * (f ∘ P534.dropFlag) z) ∂((finiteLaw k).prod Measure.count).map (Sigma.mk k) := by
    rw [← lintegral_const_mul _ m2]
    exact lintegral_congr fun z => by simp only [Pi.mul_apply]; ring
  rw [e2, smul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_left (ENNReal.inv_mul_le_one (normal k P)) _).trans ?_
  rw [one_mul, lintegral_map m2 (P191.measurable_sigma_in k)]
  have m3 : Measurable fun x : FiniteSample k × ST1.Flag (ST4.size k) =>
      palmWeight P ⟨k, x⟩ * (reply P δ ⟨k, x⟩ * (f ∘ P534.dropFlag) ⟨k, x⟩) := m2.comp (P191.measurable_sigma_in k)
  rw [lintegral_prod _ m3.aemeasurable]
  refine lintegral_mono fun s => ?_
  simp only [lintegral_count, tsum_fintype]
  have h := sum_answer (M := ST1.representative s.1.1) (flagWeight P k s.1.1) δ
  calc ∑ d, palmWeight P ⟨k, (s, d)⟩ * (reply P δ ⟨k, (s, d)⟩ * (f ∘ P534.dropFlag) ⟨k, (s, d)⟩) =
        (∑ d, flagWeight P k s.1.1 d * answer (ST1.representative s.1.1) (flagWeight P k s.1.1) δ d) * f ⟨k, s⟩ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    _ ≤ 1 * f ⟨k, s⟩ := mul_le_mul_left h _
    _ = _ := one_mul _

end CriticalFK.P1911
