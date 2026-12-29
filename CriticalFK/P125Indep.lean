import CriticalFK.P125Box
import CriticalFK.P125Tilt
import CriticalFK.P125Far
import LQGMetric.Papers.GM.S2.SpatialIndepCirc
import LQGMetric.Papers.GM.S3.DeterministicScale

/-! P125. The coarse circle average is independent of the field seen in the chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

lemma tops : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun z _ => mem_univ (star z)

lemma fld_meas {Ω : Type} [MeasurableSpace Ω] {V : Window} {g : Ω → Fld V} (h : ∀ φ : Test V, Measurable fun ω => g ω φ) :
    Measurable g := Lib.N2_3R.measurable_fld_iff.2 h

/-- The field minus its average on the circle `(x, ρ)`. -/
def dn (ρ x : ℝ) (h : PlaneField) : PlaneField := addConst h (-circleAvg h ρ x)

lemma rec_dn {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) (h : PlaneField) : rec ρ x h = affineComp ρ x (dn ρ x h) :=
  (GM.affineComp_addConst hρ _ _ _).symm

/-- What the test functions of the box become in the plane. -/
lemma supp_box {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) (φ : Test Vw) :
    tsupport (testAffinePull ρ (x : ℂ) (evenTest ⊤ φ) : ℂ → ℝ) ⊆ Metric.ball (x : ℂ) ρ := by
  have hK : IsCompact (Kw ∪ star ⁻¹' Kw) := by
    refine Kw_compact.union ?_
    have : star ⁻¹' Kw = star '' Kw := by
      ext z; exact ⟨fun h => ⟨star z, h, star_star z⟩, by rintro ⟨w, h, rfl⟩; simpa using h⟩
    rw [this]; exact Kw_compact.image continuous_star
  have hc : Continuous fun z : ℂ => (z - x) / ρ := by fun_prop
  have h1 : tsupport (testAffinePull ρ (x : ℂ) (evenTest ⊤ φ) : ℂ → ℝ) ⊆ (fun z : ℂ => (z - x) / ρ) ⁻¹' (Kw ∪ star ⁻¹' Kw) := by
    refine closure_minimal (fun z hz => ?_) (hK.isClosed.preimage hc)
    rw [Function.mem_support, testAffinePull_apply _ _ hρ.ne'] at hz
    by_contra hn
    refine hz ?_
    have a1 : ∀ u ∉ Kw, φ u = 0 := fun u hu =>
      image_eq_zero_of_notMem_tsupport fun h => hu (Vw_sub (φ.tsupport_subset h))
    have hn' := not_or.1 hn
    show (√2)⁻¹ * (asTest ⊤ φ ((z - x) / ρ) + asTest ⊤ (fun u => φ (star u)) ((z - x) / ρ)) = 0
    rw [asTest_apply le_top, exists_flip tops le_top, a1 _ hn'.1, a1 _ hn'.2]
    ring
  intro z hz
  have h2 : ∀ u ∈ Kw, ‖u‖ < 1 := fun u hu => by
    have := Bw_ball (Or.inl (Kw_sub hu)); rwa [mem_ball_zero_iff] at this
  have h3 : ‖(z - x) / ρ‖ < 1 := by
    rcases h1 hz with h | h
    · exact h2 _ h
    · rw [← norm_star]; exact h2 _ h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ] at h3
  rwa [mem_ball_iff_norm]

theorem indep_chart {ρ s x : ℝ} (hs : 0 < s) (hsρ : s < ρ) (hρ3 : ρ ≤ 3) (hx : x ∈ Icc (-1 : ℝ) 1) :
    IndepFun (inc ρ x 4 0) (fun h => (inc s x ρ x h, evenFld Vw (rec ρ x h))) wp := by
  have hρ := hs.trans hsρ
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball (x : ℂ) ρ, Metric.isOpen_ball⟩
  have hnest : Metric.closedBall (x : ℂ) ρ ⊆ Metric.closedBall (0 : ℂ) 4 := by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.2 hx; linarith
  have hI := indepFun_circleAvg_restrict_nested (P := wp) (h := id) wp_norm.1 hρ
    (by norm_num : (0 : ℝ) < 4) hnest U Metric.ball_subset_closedBall
  have hm : Measurable[LQGMetric.Blueprint.fieldSigma (dn ρ x) U]
      fun h => (circleAvg (dn ρ x h) s x, evenFld Vw (affineComp ρ x (dn ρ x h))) := by
    refine Measurable.prodMk ?_ ?_
    · refine (GM.measurable_circleAvg_fieldSigma (dn ρ x) s x (sub_pos.2 hsρ)).mono (GM.fieldSigma_mono _ fun z hz => ?_) le_rfl
      obtain ⟨w, hw, h1⟩ := Metric.mem_thickening_iff.1 hz
      rw [Metric.mem_sphere, abs_of_pos hs] at hw
      show dist z x < ρ
      linarith [dist_triangle z w x]
    · refine @fld_meas _ (LQGMetric.Blueprint.fieldSigma (dn ρ x) U) _ _ fun φ => ?_
      have e : ∀ h, evenFld Vw (affineComp ρ x (dn ρ x h)) φ =
          (ρ ^ 2)⁻¹ * dn ρ x h (testAffinePull ρ (x : ℂ) (evenTest ⊤ φ)) := fun h => by
        rw [evenFld_eval tops le_top, GFFInv.affineComp_apply]
      simp only [e]
      exact (GM.measurable_pair_fieldSigma (dn ρ x) _ (supp_box hρ x φ)).const_mul _
  have h1 : IndepFun (inc ρ x 4 0)
      (fun h => (circleAvg (dn ρ x h) s x, evenFld Vw (affineComp ρ x (dn ρ x h)))) wp := by
    rw [IndepFun_iff_Indep] at hI ⊢
    exact indep_of_indep_of_le_right hI hm.comap_le
  refine h1.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [CircleAvg.ae_circleAvg_addConst (P := wp) (h := id) wp_norm.1 x hs] with h h2
  rw [← rec_dn hρ]
  exact Prod.ext ((h2 _).trans (sub_eq_add_neg _ _).symm) rfl

/-- The same with a function of the field in the chart, measurable up to null sets. -/
theorem indep_fun {ρ s x : ℝ} (hs : 0 < s) (hsρ : s < ρ) (hρ3 : ρ ≤ 3) (hx : x ∈ Icc (-1 : ℝ) 1)
    {Λ : Fld Vw → ℝ≥0∞} (hΛ : AEMeasurable Λ (wp.map fun h => evenFld Vw (rec ρ x h)))
    (hm : Measurable fun h : PlaneField => evenFld Vw (rec ρ x h)) {F : ℝ → ℝ≥0∞ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    IndepFun (inc ρ x 4 0) (fun h => (inc s x ρ x h, F (inc s x ρ x h) (Λ (evenFld Vw (rec ρ x h))))) wp := by
  have h1 := (indep_chart hs hsρ hρ3 hx).comp (φ := id) (ψ := fun y : ℝ × Fld Vw => (y.1, F y.1 (hΛ.mk Λ y.2)))
    measurable_id (measurable_fst.prodMk (hF.comp (measurable_fst.prodMk (hΛ.measurable_mk.comp measurable_snd))))
  refine h1.congr (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [ae_of_ae_map hm.aemeasurable hΛ.ae_eq_mk] with h h2
  show (_, F _ (hΛ.mk Λ _)) = _
  rw [← h2]

end CriticalFK.P125
