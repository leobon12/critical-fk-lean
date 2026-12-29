import CriticalFK.P56Brownian
import CriticalFK.P56Covariance

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P56
open S31

variable {z : ℂ} {r : ℝ} {K : Set ℂ} {t₀ u : ℝ}

theorem far_covariance (h1 : A1_ExactCovariance) (hA : Admissible z r K t₀)
    (hu : t₀ ≤ u) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hfar : 2 * Real.exp (-u) ≤ ‖x-y‖) {s t : ℝ} (hs : u ≤ s) (ht : u ≤ t) :
    cov[fun h => circle h x s, fun h => circle h y t; S01.diskLaw z r] =
      diskGreen z r x y := by
  apply (h1 z r K t₀ hA).2.2.2 x hx y hy s (hu.trans hs) t (hu.trans ht)
  have hse := Real.exp_le_exp.mpr (neg_le_neg hs)
  have hte := Real.exp_le_exp.mpr (neg_le_neg ht)
  linarith

theorem future_far_covariance (h1 : A1_ExactCovariance) (hA : Admissible z r K t₀)
    (hu : t₀ ≤ u) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hfar : 2 * Real.exp (-u) ≤ ‖x-y‖) (s : ℝ≥0) {t : ℝ} (ht : u ≤ t) :
    cov[fun h => circle h x (u+s) - circle h x u,
      fun h => circle h y t; S01.diskLaw z r] = 0 := by
  have h := h1 z r K t₀ hA
  letI := h.1.isProbabilityMeasure
  have hs : u ≤ u + s := le_add_of_nonneg_right s.2
  erw [covariance_fun_sub_left (h.2.1 x hx _ (hu.trans hs)).2 (h.2.1 x hx _ hu).2
    (h.2.1 y hy _ (hu.trans ht)).2,
    far_covariance h1 hA hu hx hy hfar hs ht,
    far_covariance h1 hA hu hx hy hfar le_rfl ht, sub_self]

theorem circlePaths_indep (h1 : A1_ExactCovariance) (hA : Admissible z r K t₀)
    (hu : t₀ ≤ u) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hfar : 2 * Real.exp (-u) ≤ ‖x-y‖) :
    IndepFun (circlePath x u) (circlePath y u) (S01.diskLaw z r) := by
  have h := h1 z r K t₀ hA
  letI := h.1.isProbabilityMeasure
  let a : ℝ≥0 ⊕ ℝ≥0 → K × Ici t₀ := Sum.elim
    (fun t => (⟨x,hx⟩,⟨u+t,hu.trans (le_add_of_nonneg_right t.2)⟩))
    (fun t => (⟨y,hy⟩,⟨u+t,hu.trans (le_add_of_nonneg_right t.2)⟩))
  let b : ℝ≥0 ⊕ ℝ≥0 → K × Ici t₀ := Sum.elim
    (fun _ => (⟨x,hx⟩,⟨u,hu⟩)) (fun _ => (⟨y,hy⟩,⟨u,hu⟩))
  have he : (fun i (h : Fld (S01.diskWindow z r)) =>
      circle h (a i).1 (a i).2 - 1 * circle h (b i).1 (b i).2) =
      Sum.elim (fun (t : ℝ≥0) h => circle h x (u+t)-circle h x u)
        (fun (t : ℝ≥0) h => circle h y (u+t)-circle h y u) := by
    funext i h; cases i <;> simp only [a,b,Sum.elim_inl,Sum.elim_inr,one_mul]
  have hg := gaussian_lincomb h.1 a b (fun _ => 1)
  rw [he] at hg
  have hind := hg.indepFun_of_covariance_eq_zero
    (fun t => ((measurable_circle_eval x (u+t)).sub (measurable_circle_eval x u)).aemeasurable)
    (fun t => ((measurable_circle_eval y (u+t)).sub (measurable_circle_eval y u)).aemeasurable)
    (fun s t => by
      erw [covariance_fun_sub_right
        ((h.2.1 x hx _ (hu.trans (le_add_of_nonneg_right s.2))).2.sub (h.2.1 x hx _ hu).2)
        (h.2.1 y hy _ (hu.trans (le_add_of_nonneg_right t.2))).2 (h.2.1 y hy _ hu).2,
        future_far_covariance h1 hA hu hx hy hfar s (le_add_of_nonneg_right t.2),
        future_far_covariance h1 hA hu hx hy hfar s le_rfl, sub_self])
  apply indep_path_pair
  apply hind.congr
  · filter_upwards [circlePath_spec hA hu hx] with h hh
    exact funext fun t => (hh t).symm
  · filter_upwards [circlePath_spec hA hu hy] with h hh
    exact funext fun t => (hh t).symm

theorem circlePaths_indep_start (h1 : A1_ExactCovariance) (hA : Admissible z r K t₀)
    (hu : t₀ ≤ u) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hfar : 2 * Real.exp (-u) ≤ ‖x-y‖) :
    IndepFun (fun h => (circlePath x u h, circlePath y u h))
      (fun h : Fld (S01.diskWindow z r) => (circle h x u, circle h y u))
      (S01.diskLaw z r) := by
  let p : Bool → K := fun b => if b then ⟨x,hx⟩ else ⟨y,hy⟩
  let a : (Bool × ℝ≥0) ⊕ Bool → K × Ici t₀ := Sum.elim
    (fun t => (p t.1,⟨u+t.2,hu.trans (le_add_of_nonneg_right t.2.2)⟩))
    (fun b => (p b,⟨u,hu⟩))
  let b : (Bool × ℝ≥0) ⊕ Bool → K × Ici t₀ := Sum.elim
    (fun t => (p t.1,⟨u,hu⟩)) (fun b => (p b,⟨u,hu⟩))
  let c : (Bool × ℝ≥0) ⊕ Bool → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have he : (fun i (h : Fld (S01.diskWindow z r)) =>
      circle h (a i).1 (a i).2 - c i * circle h (b i).1 (b i).2) =
      Sum.elim (fun (t : Bool × ℝ≥0) h => circle h (p t.1) (u+t.2)-circle h (p t.1) u)
        (fun (b : Bool) h => circle h (p b) u) := by
    funext i h; cases i <;> simp only [a,b,c,Sum.elim_inl,Sum.elim_inr,one_mul,zero_mul,sub_zero]
  have hg := gaussian_lincomb (h1 z r K t₀ hA).1 a b c
  rw [he] at hg
  have hc : ∀ (t : Bool × ℝ≥0) (d : Bool),
      cov[fun h => circle h (p t.1) (u+t.2)-circle h (p t.1) u,
        fun h => circle h (p d) u; S01.diskLaw z r] = 0 := by
    rintro ⟨e,t⟩ d
    cases e <;> cases d
    · exact future_past_covariance h1 hA hu hy t ⟨u,hu,le_rfl⟩
    · exact future_far_covariance h1 hA hu hy hx (by simpa only [norm_sub_rev] using hfar) t le_rfl
    · exact future_far_covariance h1 hA hu hx hy hfar t le_rfl
    · exact future_past_covariance h1 hA hu hx t ⟨u,hu,le_rfl⟩
  have hind := hg.indepFun_of_covariance_eq_zero
    (fun t => ((measurable_circle_eval (p t.1) (u+t.2)).sub (measurable_circle_eval (p t.1) u)).aemeasurable)
    (fun d => (measurable_circle_eval (p d) u).aemeasurable) hc
  have hpaths : IndepFun (fun h d => circlePath (p d) u h)
      (fun h d => circle h (p d) u) (S01.diskLaw z r) := by
    apply indep_path_family_left
    apply hind.congr ?_ Filter.EventuallyEq.rfl
    filter_upwards [circlePath_spec hA hu hx, circlePath_spec hA hu hy] with h hhx hhy
    funext ⟨d,t⟩
    cases d
    · exact (hhy t).symm
    · exact (hhx t).symm
  exact hpaths.comp ((measurable_pi_apply true).prodMk (measurable_pi_apply false))
    ((measurable_pi_apply true).prodMk (measurable_pi_apply false))

theorem brownianSplitting_of_covariance (h1 : CriticalFK.S31.A1_ExactCovariance) :
    CriticalFK.S31.A2_BrownianSplitting := by
  intro z r K t₀ hA u hu
  refine ⟨fun x hx => ⟨aemeasurable_circlePath hA hu hx, circlePath_law h1 hA hu hx,
    circlePath_indep_past h1 hA hu hx, circlePath_spec hA hu hx⟩, ?_⟩
  intro x hx y hy hfar
  letI := (h1 z r K t₀ hA).1.isProbabilityMeasure
  have hm := aemeasurable_circlePath hA hu hx
  have hn := aemeasurable_circlePath hA hu hy
  rw [(circlePaths_indep_start h1 hA hu hx hy hfar).symm.map_prod_eq_prod_map_map
      ((measurable_circle_eval x u).prodMk (measurable_circle_eval y u)).aemeasurable (hm.prodMk hn),
    (circlePaths_indep h1 hA hu hx hy hfar).map_prod_eq_prod_map_map hm hn,
    circlePath_law h1 hA hu hx, circlePath_law h1 hA hu hy]

theorem A2_BrownianSplitting_of : CriticalFK.S31.A2_BrownianSplitting :=
  brownianSplitting_of_covariance A1_ExactCovariance_of

end CriticalFK.P56
