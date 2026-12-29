import CriticalFK.P210Final
import CriticalFK.P201Loops

/-! Closed bounded-domain fan input. P210's construction uses only existence
and uniqueness of the two-valued maps, supplied by the proved S43 statement. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P221.FanInput
open IGBlueprint IGBlueprint.Lib CriticalFK.S10 P210

variable {U : Window} (hU : IsJordanWindow U) (c : ℝ)
include hU

theorem half_meas : Measurable (halfLayer U c) := (P201.U6_1a_new.2.1 U (dirichlet hU) (c * heightGap) heightGap heightGap gap_pos gap_pos (by linarith)).1.1

/-- A fixed pair. -/
theorem fix_same (e : Ends U) : ∀ᵐ p ∂(gffLaw U fun _ => c * heightGap).prod smp, Same U (ly c ((p.1, e), p.2)) (halfLayer U c p.1) := by
  have hg := gap_pos
  have h2 := (P201.U6_1a_new.2.1 U (dirichlet hU) (c * heightGap) heightGap heightGap hg hg (by linarith)).2 _ (ly_coupling hU c e)
  have hi : Measurable fun p : Fld U × Smp => ((p.1, e), p.2) := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hr : Measurable fun p : Fld U × Smp => (p.1, ly c ((p.1, e), p.2)) := measurable_fst.prodMk ((meas_ly hU c).comp hi)
  exact ae_of_ae_map hr.aemeasurable h2

/-- **Random pairs.** -/
theorem real_ae (ν : Measure (Ends U)) [IsProbabilityMeasure ν] : ∀ᵐ q ∂ν.prod (gffLaw U fun _ => c * heightGap), ∃ z, Rl c q.1 q.2 z := by
  have := prob_gff hU c
  obtain ⟨N, hN, hN1, hN2⟩ := N5_3Fin.ae_measurable_set ae_gd
  let E : Set (Ends U × (Fld U × Smp)) := {p | up c ((p.2.1, p.1), p.2.2) ∈ N ∧ Same U (ly c ((p.2.1, p.1), p.2.2)) (halfLayer U c p.2.1)}
  have hi : Measurable fun p : Ends U × (Fld U × Smp) => ((p.2.1, p.1), p.2.2) := (measurable_snd.fst.prodMk measurable_fst).prodMk measurable_snd.snd
  have hE : MeasurableSet E := (((meas_up hU c).comp hi) hN).inter
    ((((meas_ly hU c).comp hi).prodMk ((half_meas hU c).comp measurable_snd.fst)) (same_meas U))
  have h2 : ∀ᵐ p ∂ν.prod ((gffLaw U fun _ => c * heightGap).prod smp), p ∈ E := by
    refine (Measure.ae_prod_iff_ae_ae hE).2 (ae_of_all _ fun e => ?_)
    have h3 : ∀ᵐ p ∂(gffLaw U fun _ => c * heightGap).prod smp, up c ((p.1, e), p.2) ∈ N :=
      ae_of_ae_map (f := fun p : Fld U × Smp => up c ((p.1, e), p.2)) ((meas_up hU c).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
        (by rw [up_law hU c e]; exact hN2)
    filter_upwards [h3, fix_same hU c e] with p a b using ⟨a, b⟩
  have h4 : ∀ᵐ p ∂(ν.prod (gffLaw U fun _ => c * heightGap)).prod smp, MeasurableEquiv.prodAssoc p ∈ E :=
    (measurePreserving_prodAssoc ν (gffLaw U fun _ => c * heightGap) smp).quasiMeasurePreserving.ae h2
  refine (Measure.ae_ae_of_ae_prod h4).mono fun q hq => ?_
  obtain ⟨ω, h5, h6⟩ := hq.exists
  refine ⟨cv (up c ((q.2, q.1), ω)), hN1 _ h5, ?_, h6⟩
  have h7 : cur Ty.root = graphPath 4 (Word.adjacent (-1) (-1)) := ite_eq_left trivial
  have h8 : up c ((q.2, q.1), ω) 0 = fun _ => pe c (q.2, q.1) := Function.update_self _ _ _
  show (graphPath 4 (Word.adjacent (-1) (-1)) (pe c (q.2, q.1))).map (Fe q.1) = (cur Ty.root (up c ((q.2, q.1), ω) 0 ())).map (Fe q.1)
  rw [h7, h8]

/-- **Random lists.** -/
theorem list_ae (μ : Measure (ℕ → Sph × (ℕ → Sph))) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, ∀ k, OrdinaryTargets U (w k).1 (w k).2) :
    ∀ᵐ w ∂μ.prod (gffLaw U fun _ => c * heightGap), ∀ k i (hh : (w.1 k).1 ∈ frontier (onSphere U) ∧ (w.1 k).2 i ∈ frontier (onSphere U) ∧ (w.1 k).1 ≠ (w.1 k).2 i),
      ∃ z, Rl (U := U) c (⟨((w.1 k).1, (w.1 k).2 i), hh⟩ : Ends U) w.2 z := by
  have := prob_gff hU c
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun i => ?_
  have hgood : ∀ {w : ℕ → Sph × (ℕ → Sph)}, OrdinaryTargets U (w k).1 (w k).2 →
      (w k).1 ∈ frontier (onSphere U) ∧ (w k).2 i ∈ frontier (onSphere U) ∧ (w k).1 ≠ (w k).2 i := fun h => ⟨h.1, (h.2.2.1 i).1, (h.2.2.1 i).2.symm⟩
  obtain ⟨w0, hw0⟩ := hμ.exists
  let e0 : Ends U := ⟨((w0 k).1, (w0 k).2 i), hgood (hw0 k)⟩
  let pr : (ℕ → Sph × (ℕ → Sph)) → Sph × Sph := fun w => ((w k).1, (w k).2 i)
  have hpr : Measurable pr := (measurable_pi_apply k).fst.prodMk ((measurable_pi_apply i).comp (measurable_pi_apply k).snd)
  let t : (ℕ → Sph × (ℕ → Sph)) → Ends U := fun w => if h : pr w ∈ {e : Sph × Sph | e.1 ∈ frontier (onSphere U) ∧ e.2 ∈ frontier (onSphere U) ∧ e.1 ≠ e.2} then ⟨pr w, h⟩ else e0
  have ht : Measurable t := by
    have hS := hpr (meas_ends U)
    have hf : Measurable fun w : pr ⁻¹' {e : Sph × Sph | e.1 ∈ frontier (onSphere U) ∧ e.2 ∈ frontier (onSphere U) ∧ e.1 ≠ e.2} => (⟨pr w.1, w.2⟩ : Ends U) :=
      (hpr.comp measurable_subtype_coe).subtype_mk
    have hd := Measurable.dite hf (measurable_const (a := e0)) hS
    convert hd using 1
    funext w
    exact dite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hp : IsProbabilityMeasure (μ.map t) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 inferInstance
  have h2 := real_ae hU c (μ.map t)
  have h3 : (μ.map t).prod (gffLaw U fun _ => c * heightGap) = (μ.prod (gffLaw U fun _ => c * heightGap)).map (Prod.map t id) := by
    rw [← Measure.map_prod_map _ _ ht measurable_id, Measure.map_id]
  rw [h3] at h2
  refine (ae_of_ae_map (ht.prodMap measurable_id).aemeasurable h2).mono fun w hw hh => ?_
  have e : t w.1 = ⟨((w.1 k).1, (w.1 k).2 i), hh⟩ := dite_eq_left hh
  obtain ⟨z, hz⟩ := hw
  have hz' : Rl c (t w.1) w.2 z := hz
  rw [e] at hz'
  exact ⟨z, hz'⟩

theorem fam_ae (c : ℝ) (μ : Measure (ℕ → Sph × (ℕ → Sph))) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, ∀ k, OrdinaryTargets U (w k).1 (w k).2) :
    ∀ᵐ w ∂μ.prod (gffLaw U fun _ => c * heightGap), (∀ k, Fam c w.2 (w.1 k).1 (w.1 k).2) ∧ ∃ (e : Ends U) (z : Cvs), Rl c e w.2 z := by
  have := prob_gff hU c
  have h2 : ∀ᵐ w ∂μ.prod (gffLaw U fun _ => c * heightGap), ∀ k, OrdinaryTargets U (w.1 k).1 (w.1 k).2 :=
    Measure.quasiMeasurePreserving_fst.ae hμ
  have h3 := list_ae hU c μ hμ
  filter_upwards [h2, h3] with w a b
  exact fam_of (U := U) hU (c := c) (w := w) a b

omit hU

/-- **Lemma 6.5, crosscuts and branching.** -/
theorem L6_5_crosscuts_of : CriticalFK.S10.L6_5_crosscuts := fun U hU c μ hp hμ => by
  filter_upwards [fam_ae hU c μ hμ] with w hw k using (hw.1 k).cross

/-- **Lemma 6.5, identification.** -/
theorem L6_5_identification_of : CriticalFK.S10.L6_5_identification := fun U hU c μ hp hμ => by
  filter_upwards [fam_ae hU c μ hμ] with w hw
  obtain ⟨hF, e, z, r⟩ := hw
  refine ⟨fun k => ?_, fun k l => (hF k).same_exc (hF l), fun n hn => ?_, fun k b hb t ht => (hF k).signs hU hb ht⟩
  · obtain ⟨z', -, -, -, -, r'⟩ := (hF k).tree 0
    exact (fan_fill (hF k).brs (hF k).dens r').trans (r.trace_eq hU c)
  · have h2 := r.cell_ok hU c hn
    exact ⟨h2.1, h2.2.1⟩

/-- **Lemma 6.5, ordinary points.** -/
theorem L6_5_point_of : CriticalFK.S10.L6_5_point := fun U hU c z hz => by
  have := prob_gff hU c
  have hx : pt z ∈ frontier (onSphere U) := by rw [fr_sph hU.2]; exact mem_image_of_mem _ hz
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ frontier (points U), z ≠ y := by
    obtain ⟨f, hf⟩ := P214.exists_jordanMap hU
    have h2 : ∀ w : ℂ, ‖w‖ = 1 → f w ∈ frontier (points U) := fun w hw => by
      rw [← P214.rim_image hf]; exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw)
    by_cases h3 : z = f 1
    · refine ⟨f (-1), h2 _ (by simp), fun h4 => ?_⟩
      have h5 := P214.injc hf (by simp) (by simp) (h3.symm.trans h4)
      norm_num at h5
    · exact ⟨f 1, h2 _ (by simp), h3⟩
  let e : Ends U := ⟨(pt z, pt y), hx, by rw [fr_sph hU.2]; exact mem_image_of_mem _ hy, fun h => hne (OnePoint.coe_injective h)⟩
  have h2 := real_ae hU c (Measure.dirac e)
  refine (ae_of_dirac e _ h2).mono fun h hh n hn hzn => ?_
  obtain ⟨t, r⟩ := hh
  exact (r.cell_ok hU c hn).2.2 (mem_image_of_mem _ hzn)

/-- **Lemma 6.5.** -/
theorem L6_5_of : CriticalFK.S10.L6_5 :=
  ⟨L6_5_crosscuts_of, L6_5_identification_of, L6_5_point_of⟩

end CriticalFK.P221.FanInput

namespace CriticalFK.P221
theorem L6_5_closed : S10.L6_5 := FanInput.L6_5_of
end CriticalFK.P221
