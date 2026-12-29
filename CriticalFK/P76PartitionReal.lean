import CriticalFK.P76PartitionMass
import CriticalFK.P76SignedUniqueness

noncomputable section
open scoped ENNReal BigOperators

namespace CriticalFK.P76
open S03

lemma diskBilinear_ne_top {f g : ℕ → ℝ≥0∞}
    (hf : (∑' p, f p) ≠ ⊤) (hg : (∑' p, g p) ≠ ⊤) (p : ℕ) :
    diskBilinear f g p ≠ ⊤ := by
  apply ne_top_of_le_ne_top (show (1/2 : ℝ≥0∞)*((∑' p, f p)*(∑' p, g p)) ≠ ⊤ by
    finiteness)
  rw [← diskBilinear_sum_sym]
  exact (ENNReal.le_tsum (f := diskBilinear f g) p).trans (le_add_right le_rfl)

lemma diskBilinear_toReal {f g : ℕ → ℝ≥0∞}
    (hf : (∑' p, f p) ≠ ⊤) (hg : (∑' p, g p) ≠ ⊤) (p : ℕ) :
    (diskBilinear f g p).toReal =
      realBilinear (fun i => (f i).toReal) (fun i => (g i).toReal) p := by
  have hf' (i) : f i ≠ ⊤ := ne_top_of_le_ne_top hf (ENNReal.le_tsum (f := f) i)
  have hg' (i) : g i ≠ ⊤ := ne_top_of_le_ne_top hg (ENNReal.le_tsum (f := g) i)
  have hb := diskBilinear_ne_top hf hg p
  have hleft : (1/8 : ℝ≥0∞)*(∑ i ∈ Finset.range p, f i*g (p-1-i)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hb
    exact le_add_right le_rfl
  have hright : (1/4 : ℝ≥0∞)*(∑' k, ∑' l,
      (F10.nbKernel k l : ℝ≥0∞)*f l*g (p+k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hb
    exact le_add_left le_rfl
  have hinner (k : ℕ) : (∑' l, (F10.nbKernel k l : ℝ≥0∞)*f l*g (p+k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hf (hg' (p+k)))
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro l
    calc
      _ ≤ 1*f l*g (p+k) := by gcongr; exact nbKernel_le_one k l
      _ = _ := by rw [one_mul]
  unfold diskBilinear realBilinear
  rw [ENNReal.toReal_add hleft hright]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (hf' i) (hg' _)),
    ENNReal.tsum_toReal_eq hinner]
  simp_rw [ENNReal.tsum_toReal_eq (fun l =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hf' l)) (hg' _))]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

def partitionCoeff (x : ℝ) (p : ℕ) : ℝ := (normalizedPartition x p).toReal

lemma partitionCoeff_nonneg (x : ℝ) (p : ℕ) : 0 ≤ partitionCoeff x p :=
  ENNReal.toReal_nonneg

lemma partitionCoeff_zero (x : ℝ) : partitionCoeff x 0 = 1 := by
  simp [partitionCoeff, normalizedPartition, diskPartition_zero]

lemma partitionCoeff_eq {x : ℝ} (hx : 0 < x) (p : ℕ) :
    partitionCoeff x p = F p x / c x^p := by
  simp only [partitionCoeff, normalizedPartition, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*x)]
  unfold F c
  simp only [one_div, inv_pow, div_inv_eq_mul]
  ring

lemma partitionCoeff_summable_norm (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x : ℝ} (hxX : x ≤ X) : Summable (fun p => ‖partitionCoeff x p‖) := by
  simp only [Real.norm_eq_abs, abs_of_nonneg (partitionCoeff_nonneg _ _)]
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top (by norm_num)
    (normalizedPartition_mass_le_two h hr hxX))

lemma partitionCoeff_normMass_le_two (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x : ℝ} (hxX : x ≤ X) : (∑' p, ‖partitionCoeff x p‖) ≤ 2 := by
  have hm := normalizedPartition_mass_le_two h hr hxX
  have hfinite : (∑' p, normalizedPartition x p) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hm
  simp only [Real.norm_eq_abs, partitionCoeff, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← ENNReal.tsum_toReal_eq (fun p => ne_top_of_le_ne_top hfinite
    (ENNReal.le_tsum (f := normalizedPartition x) p))]
  simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hm

lemma partitionCoeff_fixed (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x : ℝ} (hx : 0 < x) (hxX : x ≤ X) (p : ℕ) :
    partitionCoeff x (p+1) = (8/c x^2)*realBilinear (partitionCoeff x) (partitionCoeff x) p := by
  have hf : (∑' p, normalizedPartition x p) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num)
    (normalizedPartition_mass_le_two h hr hxX)
  have he := congrFun (normalizedPartition_fixed hr hx.le) (p+1)
  simp only [parameterStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, ← diskBilinear_self] at he
  have he' := congrArg ENNReal.toReal he.symm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*x), diskBilinear_toReal hf hf] at he'
  change partitionCoeff x (p+1) = (8*(2*x)^2)*realBilinear (partitionCoeff x) (partitionCoeff x) p at he'
  rw [he']
  congr 1
  unfold c
  field_simp

end CriticalFK.P76
