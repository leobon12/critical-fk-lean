import CriticalFK.P88Mark

/-! P88, part H2: the resampling identity applied to the seen and unseen surfaces. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

variable {γ s : ℝ} {S : Set HField} {J : Set ℝ}

/-- **Almost no surface is seen only from charts with a mark in `J`.** -/
theorem seen_null (hs : 0 < s) [IsProbabilityMeasure (diskHalfLaw γ s)] (hM : MarkingIdentity γ s)
    (hk : ∀ᵐ k ∂diskHalfLaw γ s, GoodLen γ s k) (hS : MeasurableSet S) (hJ : MeasurableSet J) {u v : ℝ} (hb : J ⊆ Icc u v)
    (h0 : ∀ᵐ k ∂diskHalfLaw γ s, k ∈ unseen γ S J) : ∀ᵐ k ∂diskHalfLaw γ s, k ∉ seen γ S := by
  let F : Bead γ → ℝ≥0∞ := (S13P2.beadSet γ (unseen γ S J)).indicator 1
  let G : Bead γ → ℝ≥0∞ := (S13P2.beadSet γ (seen γ S)).indicator 1
  have hF : Measurable F := measurable_one.indicator (S13P2.measurableSet_beadSet (inv_unseen S J) (measurable_unseen hS hJ))
  have hG : Measurable G := measurable_one.indicator (S13P2.measurableSet_beadSet (inv_seen S) (measurable_seen hS))
  have eF : ∀ k, F (Bead.of γ k) = (unseen γ S J).indicator 1 k := fun k => by
    by_cases h : k ∈ unseen γ S J
    · rw [indicator_of_mem h]; exact indicator_of_mem (((inv_unseen S J).mem_beadSet k).2 h) _
    · rw [indicator_of_notMem h]; exact indicator_of_notMem (fun h' => h (((inv_unseen S J).mem_beadSet k).1 h')) _
  have eG : ∀ k, G (Bead.of γ k) = (seen γ S).indicator 1 k := fun k => by
    by_cases h : k ∈ seen γ S
    · rw [indicator_of_mem h]; exact indicator_of_mem (((inv_seen S).mem_beadSet k).2 h) _
    · rw [indicator_of_notMem h]; exact indicator_of_notMem (fun h' => h (((inv_seen S).mem_beadSet k).1 h')) _
  have hid := hM F G hF hG (fun b => by
      show (S13P2.beadSet γ (seen γ S)).indicator 1 b ≠ ⊤
      by_cases h : b ∈ S13P2.beadSet γ (seen γ S)
      · rw [indicator_of_mem h]; exact ENNReal.one_ne_top
      · rw [indicator_of_notMem h]; exact ENNReal.zero_ne_top)
    fun k a b => by
      rw [eG, eG, chg_mark]
      by_cases h : k ∈ seen γ S
      · rw [indicator_of_mem h, indicator_of_mem ((seen_moved S _ k).2 h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((seen_moved S _ k).1 h')]
  simp only [eF, eG] at hid
  let I : HField → ℝ≥0∞ := fun k => (ENNReal.ofReal s)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, (unseen γ S J).indicator 1
    (chg γ hWin (S33P1.markChart a b) k) ∂halfLength γ k ∂halfLength γ k
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hs1 : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hind : ∀ k', (unseen γ S J).indicator (1 : HField → ℝ≥0∞) k' ≤ 1 := fun k' => indicator_le_self' (fun _ _ => zero_le) k'
  have hin : ∀ k, GoodLen γ s k → ∀ b, ∫⁻ a, (unseen γ S J).indicator 1 (chg γ hWin (S33P1.markChart a b) k) ∂halfLength γ k ≤
      ENNReal.ofReal s := fun k hk b => (lintegral_mono fun a => hind _).trans (by rw [lintegral_const, hk.1, one_mul])
  have hsq : (ENNReal.ofReal s)⁻¹ ^ 2 * (ENNReal.ofReal s * ENNReal.ofReal s) = 1 := by
    rw [← pow_two, ← mul_pow, ENNReal.inv_mul_cancel hs0 hs1, one_pow]
  have hI : ∀ k, GoodLen γ s k → I k ≤ 1 := fun k hk => by
    refine le_trans (mul_le_mul_right ((lintegral_mono (hin k hk)).trans ?_) _) hsq.le
    rw [lintegral_const, hk.1]
  have hL : ∫⁻ k, (seen γ S).indicator 1 k * (unseen γ S J).indicator 1 k ∂diskHalfLaw γ s =
      ∫⁻ k, (seen γ S).indicator 1 k ∂diskHalfLaw γ s := by
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with k hk'
    rw [indicator_of_mem hk', Pi.one_apply, mul_one]
  rw [hL] at hid
  have hg1 : ∀ k, (seen γ S).indicator (1 : HField → ℝ≥0∞) k ≤ 1 := fun k' => indicator_le_self' (fun _ _ => zero_le) k'
  have hae : (fun k => (seen γ S).indicator 1 k * I k) =ᵐ[diskHalfLaw γ s] (seen γ S).indicator 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ ?_ (measurable_one.indicator (measurable_seen hS)).aemeasurable hid.le
    · filter_upwards [hk] with k hk'
      exact (mul_le_mul_right (hI k hk') _).trans (mul_one _).le
    · refine ne_top_of_le_ne_top ENNReal.one_ne_top (hid.symm.le.trans ((lintegral_mono hg1).trans ?_))
      rw [lintegral_const, measure_univ, mul_one]
  filter_upwards [hae, hk] with k h1 h2 h3
  rw [indicator_of_mem h3, Pi.one_apply, one_mul] at h1
  refine not_seen hS hJ hb h2 ?_ h3
  have hn : halfLength γ k univ ≠ ⊤ := by rw [h2.1]; exact hs1
  have h4 : ENNReal.ofReal s * halfLength γ k univ ≤ ∫⁻ b, ∫⁻ a, (unseen γ S J).indicator 1
      (chg γ hWin (S33P1.markChart a b) k) ∂halfLength γ k ∂halfLength γ k := by
    rw [h2.1]
    have h5 := congrArg (fun x => ENNReal.ofReal s * ENNReal.ofReal s * x) h1
    simp only [I, mul_one] at h5
    rw [← mul_assoc, mul_comm (ENNReal.ofReal s * ENNReal.ofReal s), hsq, one_mul] at h5
    exact h5.symm.le
  filter_upwards [full_ae hs1 hn (hin k h2) h4] with b hb'
  filter_upwards [full_ae ENNReal.one_ne_top hn (fun a => hind _) (by rw [one_mul, h2.1]; exact hb'.symm.le)] with a ha
  by_contra hc
  rw [indicator_of_notMem hc] at ha
  exact zero_ne_one ha

/-- **The mixture over all automorphisms sees nothing more than the one without marks in `J`.** -/
theorem mark_ac (hs : 0 < s) [IsProbabilityMeasure (diskHalfLaw γ s)] (hM : MarkingIdentity γ s)
    (hk : ∀ᵐ k ∂diskHalfLaw γ s, GoodLen γ s k) (hS : MeasurableSet S) (hJ : MeasurableSet J) {u v : ℝ} (hb : J ⊆ Icc u v)
    (h0 : automorphismLaw.prod (diskHalfLaw γ s) {p | p.1 ∈ NoMark J ∧ moved γ p.1 p.2 ∈ S} = 0) :
    automorphismLaw.prod (diskHalfLaw γ s) {p | moved γ p.1 p.2 ∈ S} = 0 := by
  have m1 : MeasurableSet {p : DiskAut × HField | moved γ p.1 p.2 ∈ S} := measurable_moved γ hS
  have m2 : MeasurableSet {p : DiskAut × HField | p.1 ∈ NoMark J ∧ moved γ p.1 p.2 ∈ S} :=
    (measurable_fst (measurable_noMark hJ)).inter m1
  have sw : ∀ T : Set (DiskAut × HField), MeasurableSet T → (automorphismLaw.prod (diskHalfLaw γ s) T = 0 ↔
      ∀ᵐ k ∂diskHalfLaw γ s, automorphismLaw ((fun g => (g, k)) ⁻¹' T) = 0) := fun T hT => by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hT, Measure.measure_prod_null (measurable_swap hT)]
    rfl
  rw [sw _ m1]
  have h1 := seen_null hs hM hk hS hJ hb ((sw _ m2).1 h0)
  exact h1.mono fun k hk' => not_not.1 hk'

end CriticalFK.P88
