import CriticalFK.P59BoundaryScalar
import MoT.S03A1BZC

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

def remMass {U : Window} (b t₀ δ T : ℝ) (f : ℝ → ℝ) (h : Fld U) : ℝ :=
  mass f (fun h x => if aliveEvent b t₀ T h x then
    exponential (criticalExponent - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0) h

lemma remMass_nonneg {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (b t₀ δ T : ℝ) (h : Fld U) : 0 ≤ remMass b t₀ δ T f h := by
  apply integral_nonneg
  intro x
  dsimp only
  split_ifs
  · exact mul_nonneg (hf.2 x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · simp

lemma remMass_aemeasurable (hR : S31.A3_Regularity)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b T δ : ℝ}
    (ha : Admissible z r K t₀) (hT : t₀ ≤ T)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    AEMeasurable (remMass (U := S01.diskWindow z r) b t₀ δ T f) (S01.diskLaw z r) := by
  letI : Nonempty (Icc t₀ T) := ⟨⟨t₀, le_rfl, hT⟩⟩
  have hm := measurable_mass (U := S01.diskWindow z r) f
    (N := fun h x => if aliveCountable b t₀ T h x then
      exponential (criticalExponent - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0)
    (((measurable_exponential (U := S01.diskWindow z r) (criticalExponent - δ) T).mul
      (measurable_const.mul (measurable_const.sub (measurable_circle_fixed (U := S01.diskWindow z r) T))).exp).ite
      (measurableSet_aliveCountable b t₀ T) measurable_const)
  apply hm.aemeasurable.congr
  filter_upwards [line_continuous hR ha] with h hc
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ K
    · simp only [aliveCountable_iff (U := S01.diskWindow z r)
        (continuousOn_time_section (T := T) hc hx)]
    · simp only [test_eq_zero_off hf hx, zero_mul]

lemma remMass_le_addMass {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (b t₀ T δ : ℝ) (hT : t₀ ≤ T) (hδ : 0 ≤ δ) (h : Fld U)
    (hi : Integrable (fun x => f x * exponential (criticalExponent - δ) T h x)) :
    remMass b t₀ δ T f h ≤ addMass δ T f h := by
  apply integral_mono_of_nonneg _ hi
  · exact ae_of_all _ fun x => by
      dsimp only
      split_ifs with hh
      · have hd := hh T ⟨hT, le_rfl⟩
        have he : Real.exp (-2 * δ * deficit b h x T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        simpa only [mul_one, mul_assoc, S32.exponential, S32.Kernel.exponential] using mul_le_mul_of_nonneg_left he
          (mul_nonneg (hf.2 x) (Real.exp_pos _).le)
      · simp only [mul_zero]; exact mul_nonneg (hf.2 x) (Real.exp_pos _).le
  · exact ae_of_all _ fun x => by
      dsimp only
      split_ifs
      · exact mul_nonneg (hf.2 x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      · simp

lemma remMass_integrable (hR : S31.A3_Regularity) (hA : S32.C0_Masses)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b T δ : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T) (hδ : δ ∈ Icc (0 : ℝ) gapMax)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    Integrable (remMass (U := S01.diskWindow z r) b t₀ δ T f) (S01.diskLaw z r) := by
  have hi := (((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT δ hδ).2 f hf
    (exponential (criticalExponent - δ) T) (by simp)).2
  apply hi.2.mono' (remMass_aemeasurable hR ha hT f hf).aestronglyMeasurable
  filter_upwards [hi.1] with h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (remMass_nonneg hf b t₀ δ T h)]
  exact remMass_le_addMass hf b t₀ T δ hT hδ.1 h hh

lemma remMass_limit (hR : S31.A3_Regularity) (hA : S32.C0_Masses)
    (hD : S32.D4_SubcriticalRemainder)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b δ : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hδ : δ ∈ Ioc (0 : ℝ) gapMax)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r) (fun T => remMass b t₀ δ T f) atTop (fun _ => 0) := by
  letI := diskLaw_probability z r
  apply inMeasure_of_l1_bound (integrable_zero _ _ _)
    (b := fun T => ∫ h, remMass b t₀ δ T f h ∂S01.diskLaw z r)
  · filter_upwards [eventually_ge_atTop t₀] with T hT
    refine ⟨remMass_integrable hR hA ha hb hT ⟨hδ.1.le, hδ.2⟩ f hf, ?_⟩
    simp only [Pi.zero_apply, sub_zero, abs_of_nonneg (remMass_nonneg hf b t₀ δ T _), le_refl]
  · exact hD z r K t₀ ha b hb δ hδ f hf

lemma subcritical_identity (hA : S32.C0_Masses)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b δ T : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T) (hδ : δ ∈ Ioc (0 : ℝ) gapMax)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    ∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K t₀ b →
      yMass b δ T f h = (addMass δ T f h - remMass b t₀ δ T f h) / δ := by
  have hm := ((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT δ ⟨hδ.1.le, hδ.2⟩).2 f hf
  have hi := (hm (exponential (criticalExponent - δ) T) (by simp)).2.1
  have hy := (hm (fun h x => exponential (criticalExponent - δ) T h x * weight δ (max 0 (deficit b h x T))) (by simp)).2.1
  filter_upwards [hi, hy] with h hi hy hh
  have he : (fun x => f x * (if aliveEvent b t₀ T h x then
      exponential (criticalExponent - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0)) =
      fun x => f x * exponential (criticalExponent - δ) T h x -
        δ * (f x * (exponential (criticalExponent - δ) T h x * weight δ (max 0 (deficit b h x T)))) := by
    funext x
    by_cases hx : x ∈ K
    · have hs : aliveEvent b t₀ T h x := fun s hs => by
        have hc := hh x hx s hs.1
        dsimp only [S32.deficit, S32.Kernel.deficit]; linarith
      have hd := (hs T ⟨hT, le_rfl⟩).le
      simp only [ite_eq_left hs, max_eq_right hd, S32.weight, S31.weight, if_neg hδ.1.ne']
      field_simp [hδ.1.ne']
      ring
    · simp only [test_eq_zero_off hf hx, zero_mul, mul_zero, sub_zero]
  dsimp only [S32.yMass, S32.Kernel.yMass, S32.addMass, S32.Kernel.addMass, remMass, S32.mass, S32.Kernel.mass]
  rw [he, integral_sub hi (hy.const_mul δ), integral_const_mul]
  field_simp [hδ.1.ne']
  ring

lemma addMass_subcritical_limit (hS : S32.R_Subcritical)
    {z r : ℝ} {K : Set ℝ} {t₀ δ : ℝ}
    (ha : Admissible z r K t₀) (hδ : δ ∈ Ioc (0 : ℝ) gapMax)
    (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r) (fun T => addMass δ T f) atTop
      (fun h => ∫ x, f x ∂rawChaos (criticalExponent - δ) z r h) := by
  have hp : 0 < criticalExponent := Real.sqrt_pos.2 (by norm_num)
  have hα : criticalExponent - δ ∈ Ioo (0 : ℝ) criticalExponent := by
    have hd := hδ.2
    dsimp only [gapMax] at hd
    constructor <;> linarith [hδ.1]
  exact (hS z r ha.1 _ hα).2.2 K ha.2.1 ha.2.2.1 f hf

end CriticalFK.P59.Boundary
