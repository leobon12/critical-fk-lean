import CriticalFK.P76Contraction
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
open scoped ENNReal NNReal BigOperators

namespace CriticalFK.P76
open F10

def realBilinear (f g : ℕ → ℝ) (p : ℕ) : ℝ :=
  (1/8)*(∑ i ∈ Finset.range p, f i*g (p-1-i)) +
    (1/4)*∑' k, ∑' l, (nbKernel k l : ℝ)*f l*g (p+k)

lemma normMass_ne_top {f : ℕ → ℝ} (hf : Summable (fun p => ‖f p‖)) :
    (∑' p, ‖f p‖ₑ) ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hf

lemma nbKernel_le_one (k l : ℕ) : (nbKernel k l : ℝ≥0∞) ≤ 1 := by
  rw [← tsum_nbKernel l]
  exact ENNReal.le_tsum (f := fun k => (nbKernel k l : ℝ≥0∞)) k

lemma realBilinear_face_summable {f g : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) (p : ℕ) :
    Summable (fun z : ℕ × ℕ => (nbKernel z.1 z.2 : ℝ)*f z.2*g (p+z.1)) := by
  apply Summable.of_enorm
  have hle : (∑' z : ℕ × ℕ, ‖(nbKernel z.1 z.2 : ℝ)*f z.2*g (p+z.1)‖ₑ) ≤
      (∑' l, ‖f l‖ₑ)*(∑' k, ‖g (p+k)‖ₑ) := by
    calc
      _ ≤ ∑' z : ℕ × ℕ, ‖f z.2‖ₑ*‖g (p+z.1)‖ₑ := by
        apply ENNReal.tsum_le_tsum
        intro z
        simp only [enorm_mul, NNReal.enorm_eq]
        calc
          _ ≤ 1*‖f z.2‖ₑ*‖g (p+z.1)‖ₑ := by gcongr; exact nbKernel_le_one _ _
          _ = _ := by rw [one_mul]
      _ = _ := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have ht : (∑' k, ‖g (p+k)‖ₑ) ≠ ⊤ := by
    apply normMass_ne_top
    simpa only [Nat.add_comm p] using (summable_nat_add_iff p).mpr hg
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (normMass_ne_top hf) ht) hle

theorem realBilinear_enorm_le (f g : ℕ → ℝ) (p : ℕ) :
    ‖realBilinear f g p‖ₑ ≤ diskBilinear (fun i => ‖f i‖ₑ) (fun i => ‖g i‖ₑ) p := by
  have h8 : ‖(1/8 : ℝ)‖ₑ = (1/8 : ℝ≥0∞) := by
    change ‖((1/8 : ℝ≥0) : ℝ)‖ₑ = _
    rw [NNReal.enorm_eq]
    simp
  have h4 : ‖(1/4 : ℝ)‖ₑ = (1/4 : ℝ≥0∞) := by
    change ‖((1/4 : ℝ≥0) : ℝ)‖ₑ = _
    rw [NNReal.enorm_eq]
    simp
  unfold realBilinear diskBilinear
  calc
    _ ≤ ‖(1/8 : ℝ)‖ₑ*‖∑ i ∈ Finset.range p, f i*g (p-1-i)‖ₑ +
        ‖(1/4 : ℝ)‖ₑ*‖∑' k, ∑' l, (nbKernel k l : ℝ)*f l*g (p+k)‖ₑ := by
      simpa only [enorm_mul] using enorm_add_le
        ((1/8 : ℝ)*(∑ i ∈ Finset.range p, f i*g (p-1-i)))
        ((1/4 : ℝ)*∑' k, ∑' l, (nbKernel k l : ℝ)*f l*g (p+k))
    _ ≤ (1/8)*(∑ i ∈ Finset.range p, ‖f i*g (p-1-i)‖ₑ) +
        (1/4)*(∑' k, ∑' l, ‖(nbKernel k l : ℝ)*f l*g (p+k)‖ₑ) := by
      rw [h8, h4]
      gcongr
      · exact enorm_sum_le _ _
      · exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum (fun _ =>
          enorm_tsum_le_tsum_enorm))
    _ = _ := by simp only [enorm_mul, NNReal.enorm_eq]

lemma realBilinear_add_left {f g h : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hh : Summable (fun p => ‖h p‖)) (p : ℕ) :
    realBilinear (fun i => f i+g i) h p = realBilinear f h p+realBilinear g h p := by
  have hfh := realBilinear_face_summable hf hh p
  have hgh := realBilinear_face_summable hg hh p
  unfold realBilinear
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  simp_rw [(hfh.prod_factor _).tsum_add (hgh.prod_factor _)]
  rw [hfh.prod.tsum_add hgh.prod]
  ring

lemma realBilinear_add_right {f g h : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hh : Summable (fun p => ‖h p‖)) (p : ℕ) :
    realBilinear f (fun i => g i+h i) p = realBilinear f g p+realBilinear f h p := by
  have hfg := realBilinear_face_summable hf hg p
  have hfh := realBilinear_face_summable hf hh p
  unfold realBilinear
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [(hfg.prod_factor _).tsum_add (hfh.prod_factor _)]
  rw [hfg.prod.tsum_add hfh.prod]
  ring

lemma realBilinear_sub_left {f g h : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hh : Summable (fun p => ‖h p‖)) (p : ℕ) :
    realBilinear (fun i => f i-g i) h p = realBilinear f h p-realBilinear g h p := by
  have hfh := realBilinear_face_summable hf hh p
  have hgh := realBilinear_face_summable hg hh p
  unfold realBilinear
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp_rw [(hfh.prod_factor _).tsum_sub (hgh.prod_factor _)]
  rw [hfh.prod.tsum_sub hgh.prod]
  ring

lemma realBilinear_sub_right {f g h : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hh : Summable (fun p => ‖h p‖)) (p : ℕ) :
    realBilinear f (fun i => g i-h i) p = realBilinear f g p-realBilinear f h p := by
  have hfg := realBilinear_face_summable hf hg p
  have hfh := realBilinear_face_summable hf hh p
  unfold realBilinear
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [(hfg.prod_factor _).tsum_sub (hfh.prod_factor _)]
  rw [hfg.prod.tsum_sub hfh.prod]
  ring

lemma summable_norm_add {f g : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    Summable (fun p => ‖f p+g p‖) :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)

lemma summable_norm_sub {f g : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) :
    Summable (fun p => ‖f p-g p‖) :=
  (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)

theorem realBilinear_polarize {f g : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖)) (p : ℕ) :
    realBilinear f f p-realBilinear g g p =
      (1/2)*(realBilinear (fun i => f i+g i) (fun i => f i-g i) p +
        realBilinear (fun i => f i-g i) (fun i => f i+g i) p) := by
  rw [realBilinear_add_left hf hg (summable_norm_sub hf hg),
    realBilinear_sub_left hf hg (summable_norm_add hf hg),
    realBilinear_sub_right hf hf hg, realBilinear_sub_right hg hf hg,
    realBilinear_add_right hf hf hg, realBilinear_add_right hg hf hg]
  ring

lemma diskBilinear_mono {f g h k : ℕ → ℝ≥0∞} (hfh : f ≤ h) (hgk : g ≤ k) (p : ℕ) :
    diskBilinear f g p ≤ diskBilinear h k p := by
  unfold diskBilinear
  gcongr with i hi l j
  all_goals first | exact hfh _ | exact hgk _

end CriticalFK.P76
