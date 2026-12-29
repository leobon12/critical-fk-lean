import CriticalFK.P59Scalar
import MoT.S03A1BZC

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59
open S31

def remMass {U : Window} (b t₀ δ T : ℝ) (f : ℂ → ℝ) (h : Fld U) : ℝ :=
  mass f (fun h x => if aliveEvent b t₀ T h x then
    exponential (2 - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0) h

lemma remMass_nonneg {U : Window} {K : Set ℂ} {f : C(ℂ, ℝ)}
    (hf : NonnegTest K f) (b t₀ δ T : ℝ) (h : Fld U) : 0 ≤ remMass b t₀ δ T f h := by
  apply integral_nonneg
  intro x
  dsimp only
  split_ifs
  · exact mul_nonneg (hf.2 x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · simp

lemma remMass_aemeasurable (hR : S31.A3_Regularity)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ b T δ : ℝ}
    (ha : Admissible z r K t₀) (hT : t₀ ≤ T)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    AEMeasurable (remMass (U := S01.diskWindow z r) b t₀ δ T f) (S01.diskLaw z r) := by
  letI : Nonempty (Icc t₀ T) := ⟨⟨t₀, le_rfl, hT⟩⟩
  have hm := measurable_mass (U := S01.diskWindow z r) f
    (N := fun h x => if aliveCountable b t₀ T h x then
      exponential (2 - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0)
    (((measurable_exponential (U := S01.diskWindow z r) (2 - δ) T).mul
      (measurable_const.mul (measurable_const.sub (measurable_circle_fixed (U := S01.diskWindow z r) T))).exp).ite
      (measurableSet_aliveCountable b t₀ T) measurable_const)
  apply hm.aemeasurable.congr
  filter_upwards [(hR z r ha.1).2 K t₀ ha] with h hc
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ K
    · simp only [aliveCountable_iff (U := S01.diskWindow z r)
        (continuousOn_time_section (T := T) hc hx)]
    · simp only [test_eq_zero_off hf hx, zero_mul]

lemma remMass_le_addMass {U : Window} {K : Set ℂ} {f : C(ℂ, ℝ)}
    (hf : NonnegTest K f) (b t₀ T δ : ℝ) (hT : t₀ ≤ T) (hδ : 0 ≤ δ) (h : Fld U)
    (hi : Integrable (fun x => f x * exponential (2 - δ) T h x)) :
    remMass b t₀ δ T f h ≤ addMass δ T f h := by
  apply integral_mono_of_nonneg _ hi
  · exact ae_of_all _ fun x => by
      dsimp only
      split_ifs with hh
      · have hd := hh T ⟨hT, le_rfl⟩
        have he : Real.exp (-2 * δ * deficit b h x T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        simpa only [mul_one, mul_assoc, exponential] using mul_le_mul_of_nonneg_left he
          (mul_nonneg (hf.2 x) (Real.exp_pos _).le)
      · simp only [mul_zero]; exact mul_nonneg (hf.2 x) (Real.exp_pos _).le
  · exact ae_of_all _ fun x => by
      dsimp only
      split_ifs
      · exact mul_nonneg (hf.2 x) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      · simp

lemma remMass_integrable (hR : S31.A3_Regularity) (hA : S31.A3_Masses)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ b T δ : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    Integrable (remMass (U := S01.diskWindow z r) b t₀ δ T f) (S01.diskLaw z r) := by
  have hi := (((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT δ hδ).2 f hf
    (exponential (2 - δ) T) (by simp)).2
  apply hi.2.mono' (remMass_aemeasurable hR ha hT f hf).aestronglyMeasurable
  filter_upwards [hi.1] with h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (remMass_nonneg hf b t₀ δ T h)]
  exact remMass_le_addMass hf b t₀ T δ hT hδ.1 h hh

lemma remMass_limit (hR : S31.A3_Regularity) (hA : S31.A3_Masses)
    (hD : S31.D4_SubcriticalRemainder)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ b δ : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r) (fun T => remMass b t₀ δ T f) atTop (fun _ => 0) := by
  letI := diskLaw_probability z r
  apply inMeasure_of_l1_bound (integrable_zero _ _ _)
    (b := fun T => ∫ h, remMass b t₀ δ T f h ∂S01.diskLaw z r)
  · filter_upwards [eventually_ge_atTop t₀] with T hT
    refine ⟨remMass_integrable hR hA ha hb hT ⟨hδ.1.le, hδ.2⟩ f hf, ?_⟩
    simp only [Pi.zero_apply, sub_zero, abs_of_nonneg (remMass_nonneg hf b t₀ δ T _), le_refl]
  · exact hD z r K t₀ ha b hb δ hδ f hf

lemma subcritical_identity (hA : S31.A3_Masses)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ b δ T : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (hT : t₀ ≤ T) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    ∀ᵐ h ∂S01.diskLaw z r, h ∈ ceiling K t₀ b →
      yMass b δ T f h = (addMass δ T f h - remMass b t₀ δ T f h) / δ := by
  have hm := ((hA z r K t₀ ha b hb).2 t₀ le_rfl T hT δ ⟨hδ.1.le, hδ.2⟩).2 f hf
  have hi := (hm (exponential (2 - δ) T) (by simp)).2.1
  have hy := (hm (fun h x => exponential (2 - δ) T h x * weight δ (max 0 (deficit b h x T))) (by simp)).2.1
  filter_upwards [hi, hy] with h hi hy hh
  have he : (fun x => f x * (if aliveEvent b t₀ T h x then
      exponential (2 - δ) T h x * Real.exp (-2 * δ * deficit b h x T) else 0)) =
      fun x => f x * exponential (2 - δ) T h x -
        δ * (f x * (exponential (2 - δ) T h x * weight δ (max 0 (deficit b h x T)))) := by
    funext x
    by_cases hx : x ∈ K
    · have hs : aliveEvent b t₀ T h x := fun s hs => by
        have hc := hh x hx s hs.1
        dsimp only [deficit]; linarith
      have hd := (hs T ⟨hT, le_rfl⟩).le
      simp only [ite_eq_left hs, max_eq_right hd, S31.weight, if_neg hδ.1.ne']
      field_simp [hδ.1.ne']
      ring
    · simp only [test_eq_zero_off hf hx, zero_mul, mul_zero, sub_zero]
  dsimp only [yMass, addMass, remMass, S31.mass]
  rw [he, integral_sub hi (hy.const_mul δ), integral_const_mul]
  field_simp [hδ.1.ne']
  ring

lemma localArea_addMass {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ T : ℝ}
    (ha : Admissible z r K t₀) (hT : t₀ ≤ T) (δ : ℝ)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) (h : Fld (S01.diskWindow z r)) :
    (∫ x, f x ∂localArea (2 - δ) h (Real.exp (-T))) = addMass δ T f h := by
  apply MoT.S03A1B.int_dens
    ((measurable_exponential (U := S01.diskWindow z r) (2 - δ) T).comp measurable_prodMk_left)
    (fun x => (Real.exp_pos _).le)
  have hb : ∀ x ∈ tsupport f, Metric.closedBall x (Real.exp (-T)) ⊆ points (S01.diskWindow z r) := by
    intro x hx
    apply (Metric.closedBall_subset_closedBall (show Real.exp (-T) ≤ 2 * Real.exp (-t₀) by
      have he := Real.exp_le_exp.mpr (neg_le_neg hT)
      nlinarith [Real.exp_pos (-t₀)])).trans
    exact ha.2.2.2.2 x (hf.1 hx)
  convert MoT.S03A1B.localArea_cd (2 - δ) h
    (ha.2.1.of_isClosed_subset (isClosed_tsupport f) hf.1) hb using 1
  congr 1
  funext x
  dsimp only [MoT.S03A1B.cd, exponential, S31.circle, id, Function.comp_def]
  rw [← Real.exp_add]
  congr 1 <;> ring

lemma addMass_subcritical_limit (hS : S01.U2_1_Subcritical)
    {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ δ : ℝ}
    (ha : Admissible z r K t₀) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (f : C(ℂ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r) (fun T => addMass δ T f) atTop
      (fun h => ∫ x, f x ∂MoT.qArea (2 - δ) h) := by
  have ht : S01.TestIn (S01.diskWindow z r) f :=
    ⟨ha.2.1.of_isClosed_subset (isClosed_tsupport f) hf.1, hf.1.trans ha.2.2.1⟩
  have he : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun T => Real.exp_pos _⟩
  have hc := ((((hS z r ha.1).2 (2 - δ) (by constructor <;> linarith [hδ.1, hδ.2])).2.2.1 f ht).2.2).comp he
  apply TendstoInMeasure.congr' _ (ae_of_all _ fun _ => rfl) hc
  filter_upwards [eventually_ge_atTop t₀] with T hT
  exact ae_of_all _ fun h => localArea_addMass ha hT δ f hf h

end CriticalFK.P59
