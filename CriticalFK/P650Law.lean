import CriticalFK.P650Exist
import CriticalFK.P475Each
import CriticalFK.P907Limit
import CriticalFK.P463Transport

/-! P650: the law of the sample, and how almost sure statements of S44 are read on it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P650
open S44 (levelLaw cutConst critLaw signedSample)
open S07 (freshMarked cutReadout cutMix SplitLaw branchPath sidePath)
open S48 (LoopDisk unitLaw)

instance : IsProbabilityMeasure inpLaw := by unfold inpLaw; infer_instance
instance : IsProbabilityMeasure extLaw := by unfold extLaw; infer_instance
instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The input of the exploration. -/
def smp (w : Smp) : P475.Cs := signedSample 0 (freshMarked w.1.1 w.1.2.1, w.1.2.2)

theorem br_eq (w : Smp) : br w = cutReadout 2 (smp w) := rfl

theorem pres_inp : MeasurePreserving (Prod.fst : Smp → Inp) law inpLaw := measurePreserving_fst

theorem meas_fresh : Measurable fun v : Inp => ((freshMarked v.1 v.2.1, v.2.2) : S05.MarkedD × Fld dWin) :=
  (P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

theorem inp_fresh : inpLaw.map (fun v : Inp => ((freshMarked v.1 v.2.1, v.2.2) : S05.MarkedD × Fld dWin)) =
    (P475.mkd (S05.K 2 1)).prod (levelLaw 0) := P475.fresh_map (S05.K 2 1) 0

theorem meas_smp : Measurable smp :=
  (P475.sample_meas P463.Q13_transport_of 0).comp (meas_fresh.comp measurable_fst)

theorem one_ae : ∀ᵐ l ∂Measure.dirac (1 : ℝ), 0 < l := (ae_dirac_iff measurableSet_Ioi).2 one_pos

theorem marks_ae : ∀ᵐ d ∂P475.mkd (S05.K 2 1), P112.Marks d := P475.mkd_marks (P475.ae_OK one_pos)

theorem smp_law : law.map smp = (P475.mkd (S05.K 2 1)).prod critLaw := by
  have h1 : law.map smp = ((law.map Prod.fst).map fun v : Inp => ((freshMarked v.1 v.2.1, v.2.2) : S05.MarkedD × Fld dWin)).map
      (signedSample 0) := by
    rw [Measure.map_map meas_fresh measurable_fst, Measure.map_map (P475.sample_meas P463.Q13_transport_of 0) (meas_fresh.comp measurable_fst)]
    rfl
  rw [h1, pres_inp.map_eq, inp_fresh, P475.sample_law P463.Q13_transport_of 0 _ marks_ae]

theorem ae_mix {q : P475.Cs → Prop} (h : ∀ ρ, SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, q p) : ∀ᵐ w ∂law, q (smp w) := by
  refine P475.ae_pull meas_smp smp_law ?_
  have h1 := P475.ae_mixed one_ae h
  rwa [Measure.dirac_bind P475.meas_K] at h1

theorem ae_always {Q : ℝ → S05.D → ℝ → Fld dWin → Prop} (h : P475.Always Q) : ∀ᵐ w ∂law, Q 0 w.1.1 w.1.2.1 w.1.2.2 :=
  pres_inp.quasiMeasurePreserving.ae (h (Measure.dirac 1) one_ae (S05.K 2 1) (P475.near_K one_pos) 0)

theorem frac_ae : ∀ᵐ w ∂law, w.1.2.1 ∈ Ioo (0 : ℝ) 1 := by
  refine pres_inp.quasiMeasurePreserving.ae (p := fun v : Inp => v.2.1 ∈ Ioo (0 : ℝ) 1) ?_
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae P475.un_ae)

theorem disk_ae {p : S05.D → Prop} (h : ∀ᵐ d ∂S05.K 2 1, p d) : ∀ᵐ w ∂law, p w.1.1 :=
  pres_inp.quasiMeasurePreserving.ae (p := fun v : Inp => p v.1) (Measure.quasiMeasurePreserving_fst.ae h)

theorem fld_ae {p : Fld dWin → Prop} (h : ∀ᵐ d ∂levelLaw 0, p d) : ∀ᵐ w ∂law, p w.1.2.2 :=
  pres_inp.quasiMeasurePreserving.ae (p := fun v : Inp => p v.2.2)
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h))

/-- The disk with its loops, and the target. -/
theorem ask_law : law.map (fun w => (((w.1.1, nst w.1.2.2) : LoopDisk), w.1.2.1)) = unitLaw.prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : MeasurePreserving (Prod.map id Prod.swap : S05.D × (ℝ × Fld dWin) → S05.D × (Fld dWin × ℝ)) inpLaw
      ((S05.K 2 1).prod ((levelLaw 0).prod P475.un)) := (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : S05.D × (Fld dWin × ℝ) → _)
      ((S05.K 2 1).prod ((levelLaw 0).prod P475.un)) (((S05.K 2 1).prod (levelLaw 0)).prod P475.un) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have h3 : MeasurePreserving nst (levelLaw 0) (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) :=
    ⟨nst_spec.1, nst_spec.2.1⟩
  have h4 := (((MeasurePreserving.id (S05.K 2 1)).prod h3).prod (MeasurePreserving.id P475.un)).comp (h2.comp (h1.comp pres_inp))
  exact h4.map_eq

theorem disk_law : law.map (fun w => ((w.1.1, nst w.1.2.2) : LoopDisk)) = unitLaw := by
  have m : Measurable fun w : Smp => (((w.1.1, nst w.1.2.2) : LoopDisk), w.1.2.1) :=
    (measurable_fst.fst.prodMk (nst_spec.1.comp measurable_fst.snd.snd)).prodMk measurable_fst.snd.fst
  have h := congrArg (Measure.map Prod.fst) ask_law
  rw [Measure.map_map measurable_fst m, Measure.map_fst_prod, show (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 from measure_univ, one_smul] at h
  exact h

/-- **The path starts at the lengths of the two arcs.** -/
theorem start_ae (h5 : S44.P5_3) (hp : AEMeasurable path law) : ∀ᵐ w ∂law, (path w).2.val 0 = (w.1.2.1, 1 - w.1.2.1) := by
  have m0 : Measurable fun v : S07.CornerPath => v.2.val 0 := by
    have h := (P142.measurable_side .left 0).prodMk (P142.measurable_side .right 0)
    exact h
  obtain ⟨Y, mY, eY⟩ := hp
  have mN : MeasurableSet {w : Smp | (Y w).2.val 0 = (w.1.2.1, 1 - w.1.2.1)} :=
    measurableSet_eq_fun (m0.comp mY) (measurable_fst.snd.fst.prodMk (measurable_const.sub measurable_fst.snd.fst))
  -- the fraction first
  have d1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ℝ × (S05.D × Fld dWin) → _)
      (P475.un.prod ((S05.K 2 1).prod (levelLaw 0))) ((P475.un.prod (S05.K 2 1)).prod (levelLaw 0)) := (measurePreserving_prodAssoc _ _ _).symm
  have d2 : MeasurePreserving (Prod.map Prod.swap id : (ℝ × S05.D) × Fld dWin → _)
      ((P475.un.prod (S05.K 2 1)).prod (levelLaw 0)) (((S05.K 2 1).prod P475.un).prod (levelLaw 0)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  have d3 := measurePreserving_prodAssoc (S05.K 2 1) P475.un (levelLaw 0)
  have d4 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ℝ × ((S05.D × Fld dWin) × Ext) → _)
      (P475.un.prod (((S05.K 2 1).prod (levelLaw 0)).prod extLaw)) ((P475.un.prod ((S05.K 2 1).prod (levelLaw 0))).prod extLaw) :=
    (measurePreserving_prodAssoc _ _ _).symm
  have g0 : MeasurePreserving (fun z : ℝ × ((S05.D × Fld dWin) × Ext) => (((z.2.1.1, (z.1, z.2.1.2)), z.2.2) : Smp))
      (P475.un.prod (((S05.K 2 1).prod (levelLaw 0)).prod extLaw)) law :=
    ((d3.comp (d2.comp d1)).prod (MeasurePreserving.id extLaw)).comp d4
  have h1 : ∀ᵐ z ∂P475.un.prod (((S05.K 2 1).prod (levelLaw 0)).prod extLaw), (Y (((z.2.1.1, (z.1, z.2.1.2)), z.2.2) : Smp)).2.val 0 =
      (z.1, 1 - z.1) := by
    refine (Measure.ae_prod_iff_ae_ae (g0.measurable mN)).2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (g0.quasiMeasurePreserving.ae eY), P475.un_ae] with u h1 hu
    have mm : Measurable fun d : S05.D => freshMarked d u := P229.measurable_fresh.comp (measurable_id.prodMk measurable_const)
    have e : S05.J 2 (1 * u, 1 * (1 - u)) = (S05.K 2 1).map fun d => freshMarked d u := by
      have e1 : S05.total (1 * u, 1 * (1 - u)) = 1 := by show 1 * u + 1 * (1 - u) = (1 : ℝ); ring
      show S04.prescribedTargetLaw 2 (S05.total (1 * u, 1 * (1 - u))) (1 * u / S05.total (1 * u, 1 * (1 - u))) = _
      rw [e1, div_one, one_mul]; rfl
    have hz : ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ F04.positiveQuadrant := by
      rw [one_mul, one_mul]; exact ⟨hu.1, sub_pos.2 hu.2⟩
    obtain ⟨c1, c2, -⟩ := h5 1 u one_pos hu.1 hu.2
    have c3 : ∀ᵐ p ∂S07.cutLaw (1 * u, 1 * (1 - u)), (branchPath (cutReadout 2 p)).2.val 0 = (u, 1 - u) := by
      have h : ∀ᵐ v ∂S07.cornerLaw (1 * u, 1 * (1 - u)), v.2.val 0 = (u, 1 - u) := by
        filter_upwards [(P149.L5_1_of.2 _ hz).1.2.2.1] with v hv
        rw [hv.1, one_mul, one_mul]
      rw [← c2.2.1] at h
      exact ae_of_ae_map (c1.2.1.comp_aemeasurable c1.1) h
    have e2 : ((S05.K 2 1).prod (levelLaw 0)).map (fun x : S05.D × Fld dWin => signedSample 0 (freshMarked x.1 u, x.2)) =
        S07.cutLaw (1 * u, 1 * (1 - u)) := by
      have m : Measurable (Prod.map (fun d : S05.D => freshMarked d u) (id : Fld dWin → Fld dWin)) := mm.prodMap measurable_id
      have hM : ∀ᵐ d ∂(S05.K 2 1).map (fun d => freshMarked d u), P112.Marks d :=
        (ae_map_iff mm.aemeasurable P475.measurableSet_marks).2 ((P475.ae_OK one_pos).mono fun d hd => P475.ok_marks hd hu)
      have h := P475.sample_law P463.Q13_transport_of 0 ((S05.K 2 1).map fun d => freshMarked d u) hM
      rw [show ((S05.K 2 1).map fun d => freshMarked d u).prod (levelLaw 0) = ((S05.K 2 1).prod (levelLaw 0)).map
          (Prod.map (fun d : S05.D => freshMarked d u) (id : Fld dWin → Fld dWin)) from by
            rw [← Measure.map_prod_map _ _ mm measurable_id, Measure.map_id],
        Measure.map_map (P475.sample_meas P463.Q13_transport_of 0) m, ← e] at h
      exact h
    have mx : Measurable fun x : S05.D × Fld dWin => signedSample 0 (freshMarked x.1 u, x.2) :=
      (P475.sample_meas P463.Q13_transport_of 0).comp ((mm.comp measurable_fst).prodMk measurable_snd)
    have c4 := Measure.quasiMeasurePreserving_fst (μ := (S05.K 2 1).prod (levelLaw 0)) (ν := extLaw) |>.ae (P475.ae_pull mx e2 c3)
    filter_upwards [h1, c4] with x a b
    rw [← a]; exact b
  have h2 : ∀ᵐ w ∂law, (Y w).2.val 0 = (w.1.2.1, 1 - w.1.2.1) := by
    rw [← g0.map_eq]
    exact (ae_map_iff g0.measurable.aemeasurable mN).2 h1
  filter_upwards [h2, eY] with w a b
  rw [b]; exact a

end CriticalFK.P650
