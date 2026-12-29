import CriticalFK.P56Regularity
import CriticalFK.P56Paths

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31

variable {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ u : ℝ}

theorem ae_continuous_increments (hA : Admissible z r K t₀) (hu : t₀ ≤ u)
    {x : ℂ} (hx : x ∈ K) :
    ∀ᵐ h ∂S01.diskLaw z r, Continuous
      (fun t : ℝ≥0 => circle h x (u + t) - circle h x u) := by
  filter_upwards [(A3_Regularity_of z r hA.1).2 K t₀ hA] with h hh
  have hc : Continuous (fun t : ℝ≥0 => circle h x (u + t)) :=
    hh.comp_continuous (continuous_const.prodMk (continuous_const.add NNReal.continuous_coe))
      (fun t => ⟨hx, hu.trans (le_add_of_nonneg_right t.2)⟩)
  exact hc.sub continuous_const

theorem circlePath_spec (hA : Admissible z r K t₀) (hu : t₀ ≤ u)
    {x : ℂ} (hx : x ∈ K) :
    ∀ᵐ h ∂S01.diskLaw z r, ∀ t : ℝ≥0,
      circlePath x u h t = circle h x (u + t) - circle h x u :=
  (ae_continuous_increments hA hu hx).mono fun h hh t => MoT.S04L1.toC_apply hh t

theorem aemeasurable_circlePath (hA : Admissible z r K t₀) (hu : t₀ ≤ u)
    {x : ℂ} (hx : x ∈ K) :
    AEMeasurable (circlePath (U := S01.diskWindow z r) x u) (S01.diskLaw z r) :=
  aemeasurable_toC (fun t => (measurable_circle_eval x (u + t)).sub
    (measurable_circle_eval x u)) (ae_continuous_increments hA hu hx)

theorem future_gaussian (h1 : S31.A1_ExactCovariance)
    (hA : Admissible z r K t₀) (hu : t₀ ≤ u) {x : ℂ} (hx : x ∈ K) :
    IsGaussianProcess (fun (t : ℝ≥0) (h : Fld (S01.diskWindow z r)) =>
      circle h x (u + t) - circle h x u) (S01.diskLaw z r) := by
  have hG := (h1 z r K t₀ hA).1
  let a (t : ℝ≥0) : K × Ici t₀ := (⟨x,hx⟩, ⟨u + t, hu.trans (le_add_of_nonneg_right t.2)⟩)
  let b (_ : ℝ≥0) : K × Ici t₀ := (⟨x,hx⟩, ⟨u,hu⟩)
  simpa only [a, b, one_mul] using gaussian_lincomb hG a b (fun _ => 1)

theorem future_covariance (h1 : S31.A1_ExactCovariance)
    (hA : Admissible z r K t₀) (hu : t₀ ≤ u) {x : ℂ} (hx : x ∈ K)
    (s t : ℝ≥0) :
    cov[fun h : Fld (S01.diskWindow z r) => circle h x (u + s) - circle h x u,
        fun h => circle h x (u + t) - circle h x u; S01.diskLaw z r] =
      min (s : ℝ) t := by
  have h := h1 z r K t₀ hA
  have hs : t₀ ≤ u + s := hu.trans (le_add_of_nonneg_right s.2)
  have ht : t₀ ≤ u + t := hu.trans (le_add_of_nonneg_right t.2)
  have hm := fun v hv => (h.2.1 x hx v hv).2
  letI := h.1.isProbabilityMeasure
  erw [covariance_fun_sub_left (hm _ hs) (hm _ hu) ((hm _ ht).sub (hm _ hu)),
    covariance_fun_sub_right (hm _ hs) (hm _ ht) (hm _ hu),
    covariance_fun_sub_right (hm _ hu) (hm _ ht) (hm _ hu),
    h.2.2.1 x hx _ hs _ ht, h.2.2.1 x hx _ hs _ hu,
    h.2.2.1 x hx _ hu _ ht, h.2.2.1 x hx _ hu _ hu,
    min_eq_right (le_add_of_nonneg_right s.2),
    min_eq_left (le_add_of_nonneg_right t.2), min_self, min_add_add_left]
  ring

theorem future_preBrownian (h1 : S31.A1_ExactCovariance)
    (hA : Admissible z r K t₀) (hu : t₀ ≤ u) {x : ℂ} (hx : x ∈ K) :
    IsPreBrownianReal (fun (t : ℝ≥0) (h : Fld (S01.diskWindow z r)) =>
      circle h x (u + t) - circle h x u) (S01.diskLaw z r) := by
  have h := h1 z r K t₀ hA
  letI := h.1.isProbabilityMeasure
  refine (future_gaussian h1 hA hu hx).isPreBrownianReal_of_covariance (fun t => ?_)
    (fun s t hst => ?_)
  · have ht : t₀ ≤ u + t := hu.trans (le_add_of_nonneg_right t.2)
    rw [integral_sub ((h.2.1 x hx _ ht).2.integrable (by norm_num))
      ((h.2.1 x hx _ hu).2.integrable (by norm_num)),
      (h.2.1 x hx _ ht).1, (h.2.1 x hx _ hu).1, sub_self]
  · rw [future_covariance h1 hA hu hx, min_eq_left (show (s : ℝ) ≤ t from hst)]

theorem circlePath_law (h1 : S31.A1_ExactCovariance)
    (hA : Admissible z r K t₀) (hu : t₀ ≤ u) {x : ℂ} (hx : x ∈ K) :
    (S01.diskLaw z r).map (circlePath x u) = brownLaw := by
  refine map_path_eq_wiener (aemeasurable_circlePath hA hu hx)
    ((future_preBrownian h1 hA hu hx).congr fun t => ?_)
  exact (circlePath_spec hA hu hx).mono fun h hh => (hh t).symm

theorem future_past_covariance (h1 : S31.A1_ExactCovariance)
    (hA : Admissible z r K t₀) (hu : t₀ ≤ u) {x : ℂ} (hx : x ∈ K)
    (t : ℝ≥0) (s : Icc t₀ u) :
    cov[fun h : Fld (S01.diskWindow z r) => circle h x (u + t) - circle h x u,
      fun h => circle h x s; S01.diskLaw z r] = 0 := by
  have h := h1 z r K t₀ hA
  letI := h.1.isProbabilityMeasure
  have ht : t₀ ≤ u + t := hu.trans (le_add_of_nonneg_right t.2)
  erw [covariance_fun_sub_left (h.2.1 x hx _ ht).2 (h.2.1 x hx _ hu).2
    (h.2.1 x hx _ s.2.1).2, h.2.2.1 x hx _ ht _ s.2.1,
    h.2.2.1 x hx _ hu _ s.2.1,
    min_eq_right (s.2.2.trans (le_add_of_nonneg_right t.2)), min_eq_right s.2.2, sub_self]

theorem circlePath_indep_past (h1 : S31.A1_ExactCovariance)
    (hA : Admissible z r K t₀) (hu : t₀ ≤ u) {x : ℂ} (hx : x ∈ K) :
    IndepFun (circlePath x u)
      (fun h : Fld (S01.diskWindow z r) => fun s : Icc t₀ u => circle h x s)
      (S01.diskLaw z r) := by
  have hG := (h1 z r K t₀ hA).1
  let a : ℝ≥0 ⊕ Icc t₀ u → K × Ici t₀ := Sum.elim
    (fun t => (⟨x,hx⟩, ⟨u + t, hu.trans (le_add_of_nonneg_right t.2)⟩))
    (fun s => (⟨x,hx⟩, ⟨s,s.2.1⟩))
  let b (_ : ℝ≥0 ⊕ Icc t₀ u) : K × Ici t₀ := (⟨x,hx⟩, ⟨u,hu⟩)
  let c : ℝ≥0 ⊕ Icc t₀ u → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have he : (fun i (h : Fld (S01.diskWindow z r)) =>
      circle h (a i).1 (a i).2 - c i * circle h (b i).1 (b i).2) =
      Sum.elim (fun (t : ℝ≥0) h => circle h x (u + t) - circle h x u)
        (fun (s : Icc t₀ u) h => circle h x s) := by
    funext i h
    cases i <;> simp only [a, b, c, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, sub_zero]
  have hg := gaussian_lincomb hG a b c
  rw [he] at hg
  have hind := hg.indepFun_of_covariance_eq_zero
    (fun t => ((measurable_circle_eval x (u+t)).sub (measurable_circle_eval x u)).aemeasurable)
    (fun s => (measurable_circle_eval x s).aemeasurable)
    (future_past_covariance h1 hA hu hx)
  apply indep_path_left
  refine hind.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [circlePath_spec hA hu hx] with h hh
  exact funext fun t => (hh t).symm

end CriticalFK.P56
