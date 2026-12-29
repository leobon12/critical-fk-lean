import CriticalFK.P58GoodSpatial
import CriticalFK.S32TruthTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S31 (brownLaw brownRho brownAlive brownBad brownGood)
open S32

abbrev circlePath (x a : ℝ) {U : Window} (h : Fld U) := S31.circlePath (x : ℂ) a h

lemma test_integrable {K : Set ℝ} (hK : IsCompact K) {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) : Integrable f volume :=
  f.continuous.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hf.1)

lemma test_eq_zero {K : Set ℝ} {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {x : ℝ} (hx : x ∉ K) : f x = 0 := by
  by_contra hh
  exact hx (hf.1 (subset_closure hh))

lemma measurable_circle {U : Window} (x s : ℝ) :
    Measurable (fun h : Fld U => circle h x s) := P57.measurable_circle (x : ℂ) s

lemma measurable_circle_fixed_time (U : Window) (s : ℝ) :
    Measurable (fun p : Fld U × ℝ => circle p.1 p.2 s) := by
  let g : Fld U × ℝ → Fld U × ℂ := fun p => (p.1, (p.2 : ℂ))
  have hg : Measurable g := measurable_fst.prodMk (Complex.continuous_ofReal.measurable.comp measurable_snd)
  have hm := (P58.measurable_circle_fixed_time U s).comp hg
  exact hm

lemma circlePath_simultaneous {z r a u : ℝ} {K : Set ℝ}
    (ha : Admissible z r K a) (hu : a ≤ u) :
    ∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, ∀ t : ℝ≥0,
      circlePath x u h t = circle h x (u + t) - circle h x u := by
  filter_upwards [P58.circlePath_simultaneous (admissible_real_image ha) hu] with h hh
  exact fun x hx => hh (x : ℂ) ⟨x, hx, rfl⟩

lemma circlePath_measurable_version {z r a u : ℝ} {K : Set ℝ}
    (ha : Admissible z r K a) (hu : a ≤ u) :
    ∃ W : Fld (S01.diskWindow z r) × ℝ → MoT.HalfPath, Measurable W ∧
      ∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, W (h, x) = circlePath x u h := by
  obtain ⟨W, hm, he⟩ := P58.circlePath_measurable_version (admissible_real_image ha) hu
  refine ⟨fun p => W (p.1, (p.2 : ℂ)), hm.comp
    (measurable_fst.prodMk (Complex.continuous_ofReal.measurable.comp measurable_snd)), ?_⟩
  filter_upwards [he] with h hh
  exact fun x hx => hh (x : ℂ) ⟨x, hx, rfl⟩

lemma circlePath_joint_aemeasurable {z r a u : ℝ} {K : Set ℝ}
    (ha : Admissible z r K a) (hu : a ≤ u) :
    AEMeasurable (fun p : Fld (S01.diskWindow z r) × ℝ =>
      if p.2 ∈ K then circlePath p.2 u p.1 else 0) ((S01.diskLaw z r).prod volume) := by
  obtain ⟨W, hm, he⟩ := circlePath_measurable_version ha hu
  have hm' : Measurable (fun p => if p.2 ∈ K then W p else (0 : MoT.HalfPath)) :=
    Measurable.ite (ha.2.1.measurableSet.preimage measurable_snd) hm measurable_const
  apply hm'.aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
  by_cases hx : p.2 ∈ K
  · simp only [hx, ite_true, hp p.2 hx]
  · simp only [hx, ite_false]

def startBound (b t : ℝ) : ℝ := 2 * Real.exp (criticalExponent * b + t)
lemma startBound_pos (b t : ℝ) : 0 < startBound b t := by unfold startBound; positivity

lemma initial_factor_bound {b a δ β : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (hR : 0 ≤ b + criticalExponent * a - β) :
    Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * a / 2) *
      (1 + (b + criticalExponent * a - β)) ≤ startBound b a := by
  let R := b + criticalExponent * a - β
  have he : Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * a / 2) ≤
      Real.exp (criticalExponent * b + a - R / 2) := by
    apply Real.exp_le_exp.mpr
    have hid := congrArg (fun x : ℝ => x * a) (suppression_exponent δ)
    have hm := mul_nonneg (show 0 ≤ criticalExponent - δ - 1 / 2 by linarith [exponent_lower_bound hδ]) hR
    have hd := mul_nonneg hδ.1 hb
    have hs := mul_nonneg (sq_nonneg δ) ha
    dsimp [R]
    nlinarith
  calc
    _ ≤ Real.exp (criticalExponent * b + a - R / 2) * (2 * Real.exp (R / 2)) :=
      mul_le_mul he (by linarith [Real.add_one_le_exp (R / 2)]) (by linarith [hR]) (Real.exp_pos _).le
    _ = _ := by unfold startBound; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma spatial_integrable_of_bound {z : ℝ} {r : ℝ} {K : Set ℝ} (hK : IsCompact K)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) {N : Fld (S01.diskWindow z r) → ℝ → ℝ}
    (hm : AEStronglyMeasurable (fun p : Fld (S01.diskWindow z r) × ℝ => f p.2 * N p.1 p.2)
      ((S01.diskLaw z r).prod volume)) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ h x, x ∈ K → 0 ≤ N h x ∧ N h x ≤ C) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => f p.2 * N p.1 p.2)
      ((S01.diskLaw z r).prod volume) := by
  let := diskLaw_probability z r
  have hi : Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => C * f p.2)
      ((S01.diskLaw z r).prod volume) := ((test_integrable hK hf).const_mul C).comp_snd (S01.diskLaw z r)
  apply hi.mono' hm
  exact ae_of_all _ fun p => by
    by_cases hx : p.2 ∈ K
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.2 _) (hN _ _ hx).1)]
      simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hN _ _ hx).2 (hf.2 p.2)
    · simp only [test_eq_zero hf hx, mul_zero, zero_mul, norm_zero, le_refl]

lemma test_integral_bound {K : Set ℝ} (hK : IsCompact K) {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    (∫ x, f x) ≤ M * (volume K).toReal := by
  have he : (fun x => f x) = K.indicator f := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, test_eq_zero hf hx]
  rw [he, integral_indicator hK.measurableSet]
  calc
    _ ≤ ∫ _ in K, M := setIntegral_mono_on (test_integrable hK hf).integrableOn
      (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
        (fun x _ => (le_abs_self _).trans (hfM x))
    _ = _ := by simp [integral_const, measureReal_def, mul_comm]

end CriticalFK.P58.Boundary
