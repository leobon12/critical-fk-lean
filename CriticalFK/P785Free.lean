import CriticalFK.P605Plan
import CriticalFK.P612CircleRotation
import CriticalFK.P149BoundaryLaw
import CriticalFK.P291Good
import MoT.S15O3A
import MoT.S03S2E

/-! P785, part 1: almost every lateral field `halfLat` of the punctured disk has a genuine, nonzero critical length in the
angle chart of the circle. Route: pinned field of the half-plane, constants (`P603.exchange`), free field, lateral field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P785
open S49 P603 P612 MoT.S03F1 MoT.S03F3

/-- A genuine critical limit in the angle chart, which is not zero. -/
def Fine (h : PField) : Prop := P291.CG Jc (slabF 2 h) ∧ criticalAngles h ≠ 0

theorem fine_add {h : PField} (H : Fine h) {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) :
    Fine (h + regular pWin u) := by
  have hc : ContinuousOn (fun z => u (E z)) (points (slab 0) ∪ onLine Jc) :=
    hu.comp continuous_E.continuousOn (maps_Sc Jc)
  have k := P291.cg_add flat_J H.1 hc
  unfold Fine criticalAngles
  rw [slab_add 2 h (hu.mono subset_union_left)]
  refine ⟨k.1, fun h0 => H.2 ?_⟩
  rw [k.2] at h0
  have mw : AEMeasurable (fun x : ℝ => u (E x)) (S04.boundaryCritical (slab 0) Jc (slabF 2 h)) := by
    have c : ContinuousOn (fun x : ℝ => u (E x)) Jc :=
      hu.comp (continuous_E.comp Complex.continuous_ofReal).continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩
    have e : (S04.boundaryCritical (slab 0) Jc (slabF 2 h)).restrict Jc = S04.boundaryCritical (slab 0) Jc (slabF 2 h) :=
      Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 (H.1.spec isOpen_Ioo).1).mono fun _ hx => not_not.1 hx)
    rw [← e]
    exact c.aemeasurable isOpen_Ioo.measurableSet
  have ac := withDensity_absolutelyContinuous' mw.exp.ennreal_ofReal
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos (u (E x)))).ne')
  rw [h0] at ac
  exact Measure.absolutelyContinuous_zero_iff.1 ac

theorem fine_add_iff {h : PField} {u : ℂ → ℝ} (hu : ContinuousOn u (Sc Jc)) :
    Fine (h + regular pWin u) ↔ Fine h := by
  refine ⟨fun H => ?_, fun H => fine_add H hu⟩
  have k := fine_add H hu.neg
  change Fine (h + regular pWin u + regular pWin fun z => -u z) at k
  rwa [S03S2.reg_neg (S03S2.loc_cont (hu.mono subset_union_left)), add_neg_cancel_right] at k

theorem fine_shift {h : PField} (a : ℝ) : Fine (shift h a) ↔ Fine h :=
  fine_add_iff (u := fun _ => a) continuousOn_const

/-! ## The pinned field of the half-plane -/

theorem fine_fr : ∀ᵐ G ∂S24N8A.fr, Fine (comp pWin fi G) := by
  have h1 : LocGFFEdge hWin univ S24N8A.fr := (S03S2.fields (γ := 1) ⟨one_pos, one_lt_two⟩).2.1 _ S03F1.semi_pin.1
  have h2 := S03S2.locGFFEdge_chg 2 (S08L.flat_open isOpen_univ) chart_fi h1
  have mc : Measurable (chg 2 (slab 0) (fi ∘ E) : HField → Fld (slab 0)) := measurable_chg 2 chart_fi.1
  have : IsProbabilityMeasure S24N8A.fr := gauss_fr.1
  have hp : IsProbabilityMeasure (S24N8A.fr.map (chg 2 (slab 0) (fi ∘ E))) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have h3 := (P149.local_chaos.1 (slab 0) Jc flat_J).2 _ hp h2
  filter_upwards [ae_of_ae_map mc.aemeasurable (P291.cg_ae flat_J h2), ae_of_ae_map mc.aemeasurable h3] with G a b
  have k : Fine (chg 2 pWin fi G) := by
    unfold Fine criticalAngles
    rw [slab_chart]
    refine ⟨a, fun h0 => ?_⟩
    have := b.2 Jc isOpen_Ioo ⟨0, by constructor <;> linarith [Real.pi_pos]⟩ subset_rfl
    rw [h0] at this
    simp at this
  rw [slab_comp 2 G]
  exact fine_add k (cont_ci 2).neg

/-! ## The free field and the lateral field -/

theorem fine_free : ∀ᵐ h ∂freeP, Fine h := by
  have : IsProbabilityMeasure S24N8A.fr := gauss_fr.1
  have mf : Measurable (comp pWin fi : HField → PField) := measurable_comp (conf_rootH Iim)
  have ms : Measurable fun q : ℝ × PField => shift q.2 q.1 :=
    measurable_shift2.comp (measurable_snd.prodMk measurable_fst)
  have m1 : Measurable fun q : ℝ × HField => shift (comp pWin fi q.2) q.1 :=
    ms.comp (measurable_fst.prodMk (mf.comp measurable_snd))
  have e : (volume.prod S24N8A.fr).map (fun q : ℝ × HField => shift (comp pWin fi q.2) q.1) =
      (volume.prod freeP).map fun q : ℝ × PField => shift q.2 q.1 := by
    refine Measure.ext_of_lintegral _ fun Ψ hΨ => ?_
    rw [lintegral_map hΨ m1, lintegral_map hΨ ms,
      lintegral_prod (fun q : ℝ × HField => Ψ (shift (comp pWin fi q.2) q.1)) (hΨ.comp m1).aemeasurable,
      lintegral_prod (fun q : ℝ × PField => Ψ (shift q.2 q.1)) (hΨ.comp ms).aemeasurable]
    have k := exchange Iim 0 hΨ
    have z : ∀ u : ℝ, S03A5.ex (0 * u) = 1 := fun u => by rw [zero_mul, S03A5.ex_zero]
    have r : regular pWin (fun z => -0 * pw Complex.I z) = 0 := by
      refine S03S2.fext fun φ => ?_
      have c : ContinuousOn (fun z => -0 * pw Complex.I z) (points pWin) := (continuous_pw Iim).continuousOn.const_mul _
      rw [S03S2.reg_apply (S03S2.loc_cont c)]; simp
    simp only [z, one_mul, r, add_zero] at k
    exact k
  have h1 : ∀ᵐ q ∂(volume : Measure ℝ).prod S24N8A.fr, Fine (shift (comp pWin fi q.2) q.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae fine_fr] with q hq
    exact (fine_shift _).2 hq
  have h2 := S15O3.ae_map_law m1.aemeasurable h1
  rw [e] at h2
  obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod (ae_of_ae_map ms.aemeasurable h2)).exists
  exact hu.mono fun h hh => (fine_shift u).1 hh

theorem cont_radF' (b : MoT.HalfPath) : ContinuousOn (radF b) (Sc Jc) := by
  refine b.continuous.comp_continuousOn (continuous_real_toNNReal.comp_continuousOn
    (continuous_norm.continuousOn.log fun u hu => ?_).neg)
  rcases hu with hu | ⟨x, -, rfl⟩
  · exact (mem_p.1 hu).1.ne'
  · simp only [norm_Er]; exact one_ne_zero

/-- **Almost every lateral field has a genuine nonzero critical length.** -/
theorem fine_lat : ∀ᵐ G ∂halfLat, Fine G := by
  have h1 : ∀ᵐ p ∂MoT.wiener.prod halfLat, Fine (glue p) := ae_of_ae_map measurable_glue.aemeasurable fine_free
  obtain ⟨b, hb⟩ := (Measure.ae_ae_of_ae_prod h1).exists
  exact hb.mono fun G hG => (fine_add_iff (cont_radF' b)).1 hG

/-! ## Rotations -/

theorem latD_rot {c : ℂ} (hc : ‖c‖ = 1) (z w : ℂ) : latD (c * z) (c * w) = latD z w := by
  have h := kerD_rot hc z w
  unfold kerD at h
  unfold latD
  rw [h, norm_mul, norm_mul, hc, one_mul, one_mul]

theorem chg_rot {c : ℂ} (hc : ‖c‖ = 1) (h : PField) :
    chg 2 pWin (fun u => c * u) h = comp pWin (fun u => c * u) h := by
  rw [S03S2.chg_eq 2 (conf_rot hc)]
  have e : corr 2 (fun u : ℂ => c * u) = fun _ => 0 := by
    funext z
    have hd : deriv (fun u : ℂ => c * u) z = c := by simp
    unfold corr
    rw [hd, hc, Real.log_one, mul_zero]
  have r : regular pWin (fun _ : ℂ => (0 : ℝ)) = 0 := by
    refine S03S2.fext fun φ => ?_
    rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]; simp
  rw [e, r, add_zero]

theorem mp_rot_lat {c : ℂ} (hc : ‖c‖ = 1) : MeasurePreserving (chg 2 pWin fun u => c * u) halfLat halfLat := by
  rw [show (chg 2 pWin fun u => c * u : PField → PField) = comp pWin fun u => c * u from funext (chg_rot hc)]
  exact ⟨measurable_comp (conf_rot hc),
    gauss_unique (comp_law (conf_rot hc) (fun z _ w _ _ => latD_rot hc z w) gauss_halfLat) gauss_halfLat⟩

theorem fine_rot (c : ℝ) : ∀ᵐ G ∂halfLat, Fine (chg 2 pWin (fun u => E c * u) G) :=
  (mp_rot_lat (norm_Er c)).quasiMeasurePreserving.ae fine_lat

end CriticalFK.P785
