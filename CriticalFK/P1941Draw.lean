import CriticalFK.P1717
import CriticalFK.P1718Main
import CriticalFK.P1719Main
import CriticalFK.P1720Main
import CriticalFK.P1721Main
import CriticalFK.P1722
import CriticalFK.P1723
import CriticalFK.P1724
import CriticalFK.P910Regular
import CriticalFK.P908Rim
import CriticalFK.P1854Big

/-! P1941, part 1: what is used of one sample of `P650.law` (`Good`), and its law: the fields of the pieces, in the order of their sizes, are independent free
fields, given disk, target, exploration, disks of the pieces and ALL spare variables (`draw_law`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S44 (levelLaw)
open P650
open P1720 (q0 e1 meas_e1 meas_q0 raw_law exists_ver gw_ae Gw e1_inj E1 fresh_through same_br same_pc same_dsk fld_eq fld_some same_turn std_E1 ex Xt meas_ex)

/-- What is used of one sample. -/
structure Good (w : Smp) : Prop where
  nc : w ∈ Gw
  geo : S48.StepGeometry (step w)
  rank : path w ∈ P660.RankSet
  start : (path w).2.val 0 = (w.1.2.1, 1 - w.1.2.1)
  loops : Loops w

/-- The facts on the step which are used. -/
structure Facts : Prop where
  fresh : S44.Q13_fresh
  roots : Roots
  fits : FitsAE
  charts : ChartsMeas
  good : ∀ᵐ w ∂law, Good w

theorem facts_of (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h6 : S44.CritMap_exists)
    (h7 : S44.Q13_dense) (h8 : S44.R_coupling) (h9 : S44.R_marked) (h10 : S44.P5_3_mixed) (h11 : S44.Q13_grid) (h12 : S09.LabelInput_critical)
    (h13 : S44.Q16_source) : Facts := by
  have r : Roots := P1717.Gap1_of h1 h2 h3 h4 h5
  have f : FitsAE := P1718.Gap2_of h6 h2 h1 h4 r
  have m : ChartsMeas := P1719.Gap3_of r f
  have a : FreshAll := P1720.Gap4_of h3 h6 r f m
  have hM : Meas := ⟨r.1, dsk_meas r, m.1, m.2⟩
  have hL := P1724.Gap8_of h1 h10 h2 h3 h4 h11 r f (P1723.Gap7_of r f m a)
  have hK := P660.rankSet_ae
  have hp : law.map path = S07.uniformSplitLaw 1 := by
    have := split_prob r
    have e := congrArg (Measure.map Prod.fst) r.2.2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (r.1.prodMk (AEMeasurable.of_eval r.2.1)), Measure.map_fst_prod,
      measure_univ, one_smul] at e
  rw [← hp] at hK
  refine ⟨h3, r, f, m, ?_⟩
  filter_upwards [disk_ae ae_diskOK, fld_ae ae_loopsIn, kids_ae hM (disks_of r) (fresh_of r m a), explored_ae h1 h10 h12 h13 r.1, f, P1721.Gap5_of r f m,
    P1722.Gap6_of h6 h7 h5 h8 h9 r f, hL, gw_ae h6, ae_of_ae_map r.1 hK] with w a b c d e f g h i j
  exact ⟨i, step_geometry a b c d e f g h, j, d.start, h⟩

/-! ### Fields by the order of the sizes -/

/-- The field of the piece with exactly i larger ones. -/
def kidFld (w : Smp) (i : ℕ) : Fld dWin := fld w (S48.bySize (path w) i)
/-- All spare fields. -/
def spare (w : Smp) (n : ℕ) : Fld dWin := (w.2 n).2.2
/-- Disk and target. -/
def ques (w : Smp) : S05.D × ℝ := (w.1.1, w.1.2.1)

abbrev Flds := ℕ → Fld dWin
def fldsLaw : Measure Flds := Measure.infinitePi fun _ : ℕ => levelLaw 0
instance : IsProbabilityMeasure fldsLaw := by unfold fldsLaw; infer_instance

variable {w w' : Smp}

theorem Good.ranks (h : Good w) : Function.Injective (S48.bySize (path w)) ∧ (∀ i, (S07.jumpEnumeration (path w) (S48.bySize (path w) i)).isSome) ∧
    ∀ j, (S07.jumpEnumeration (path w) j).isSome → ∃ i, S48.bySize (path w) i = j :=
  P910.bySize_spec h.geo.2.2.1.1.2.1 h.rank

theorem Good.piece (h : Good w) {n : ℕ} (hn : (S07.jumpEnumeration (path w) n).isSome) : (pc w n).isSome := h.geo.2.2.2.2.2.2.2.2.1 n hn

theorem same_path (h : smp w = smp w') : path w = path w' := by unfold path; rw [same_br h]

theorem kid_meas (F : Facts) : AEMeasurable kidFld law := by
  refine AEMeasurable.of_eval fun i => ?_
  have hp := F.roots.1
  have hf := F.charts.1
  refine ⟨fun w => (hf (P908.rankM (hp.mk _ w) i)).mk _ w, ?_, ?_⟩
  · exact P564.measurable_varying (f := fun w n => (hf n).mk _ w) (fun n => (hf n).measurable_mk) ((P908.measurable_rankM i).comp hp.measurable_mk)
  · filter_upwards [F.good, hp.ae_eq_mk, ae_all_iff.2 fun n => (hf n).ae_eq_mk] with w g h1 h2
    unfold kidFld
    rw [P908.bySize_eq g.rank, h1, h2]

/-- Without the spare fields. -/
theorem draw_one (F : Facts) : law.map (fun w => ((ques w, e1 (q0 w)), kidFld w)) = (law.map fun w => (ques w, e1 (q0 w))).prod fldsLaw := by
  have hC : S44.CritMap_exists := P1719.critMap
  obtain ⟨V⟩ := exists_ver hC
  have := standard_smp
  have := standard_fld
  have := std_E1
  obtain ⟨w0, -⟩ := (gw_ae hC).exists
  let _ : Nonempty Smp := ⟨w0⟩
  have mq : Measurable fun w => e1 (q0 w) := meas_e1.comp meas_q0
  have hl : law.map (fun w => (e1 (q0 w), V.raw w)) = (law.map fun w => e1 (q0 w)).prod (Measure.infinitePi fun _ : ℕ => levelLaw 0) := by
    have h := congrArg (Measure.map (Prod.map e1 id)) (raw_law V F.fresh)
    have h2 := Measure.map_prod_map (law.map q0) (Measure.infinitePi fun _ : ℕ => levelLaw 0) meas_e1 measurable_id
    rw [Measure.map_id, Measure.map_map meas_e1 meas_q0] at h2
    rw [Measure.map_map (meas_e1.prodMap measurable_id) (meas_q0.prodMk V.meas_raw), ← h2] at h
    exact h
  let s : E1 → Smp := Function.invFunOn (fun w => e1 (q0 w)) Gw
  have hs : ∀ w ∈ Gw, smp w = smp (s (e1 (q0 w))) ∧ ex w.2 = ex (s (e1 (q0 w))).2 := fun w hw => by
    have h : ∃ a ∈ Gw, (fun w => e1 (q0 w)) a = e1 (q0 w) := ⟨w, hw, rfl⟩
    exact e1_inj hw (Function.invFunOn_mem h) (Function.invFunOn_eq h).symm
  let R : E1 → Flds → Flds := fun e f => if Function.Injective (S48.bySize (path (s e))) then
    fun i => P1720.turn (s e) (S48.bySize (path (s e)) i) (f (S48.bySize (path (s e)) i)) else f
  have hR : ∀ e, MeasurePreserving (R e) fldsLaw fldsLaw := fun e => by
    by_cases h : Function.Injective (S48.bySize (path (s e)))
    · have e1 : R e = fun f i => P1720.turn (s e) (S48.bySize (path (s e)) i) (f (S48.bySize (path (s e)) i)) := funext fun f => ite_eq_left h
      have ht := fun i => P1720.turn_law (s e) (S48.bySize (path (s e)) i)
      rw [e1]
      refine ⟨measurable_pi_iff.2 fun i => (ht i).measurable.comp (measurable_pi_apply _), ?_⟩
      refine (P1854.Relabel.pick_law (levelLaw 0) h fun i => (ht i).measurable).trans ?_
      exact congrArg _ (funext fun i => (ht i).map_eq)
    · have e1 : R e = id := funext fun f => ite_eq_right h
      rw [e1]; exact MeasurePreserving.id _
  refine fresh_through mq.aemeasurable V.meas_raw.aemeasurable hl ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk mq).aemeasurable (kid_meas F)
    (Ψ := fun e => ((e.1.1.1, ((path (s e)).2.val 0).1), e)) (R := R) hR ?_ ?_
  · filter_upwards [F.good] with w g
    have e2 := same_path (hs w g.nc).1
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show w.1.2.1 = ((path (s (e1 (q0 w)))).2.val 0).1
    rw [← e2, g.start]
  · filter_upwards [F.good, V.ok_ae] with w g hk
    have e2 := same_path (hs w g.nc).1
    have hi : Function.Injective (S48.bySize (path (s (e1 (q0 w))))) := e2 ▸ g.ranks.1
    funext i
    simp only [R]
    rw [ite_eq_left hi, ← e2]
    unfold kidFld
    rw [fld_eq V hk, same_turn (hs w g.nc).1 (hs w g.nc).2]

/-! ### The spare fields -/

/-- New spare fields. -/
def putT (w : Smp) (t : Flds) : Smp := (w.1, fun n => ((w.2 n).1, ((w.2 n).2.1, t n)))

theorem spare_meas : Measurable spare := measurable_pi_iff.2 fun n => ((measurable_pi_apply n).comp measurable_snd).snd.snd

theorem putT_law : MeasurePreserving (fun z : Smp × Flds => putT z.1 z.2) (law.prod fldsLaw) law := by
  set A := Measure.infinitePi fun _ : ℕ => S05.K 2 1
  set U := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  have z1 := P485.zip_law (volume : Measure I) (levelLaw 0)
  have z2 := P485.zip_law (S05.K 2 1) ((volume : Measure I).prod (levelLaw 0))
  have z3 : MeasurePreserving (fun q : Xt × Flds => ((fun n => (q.1.1 n, (q.1.2 n, q.2 n))) : Ext)) ((A.prod U).prod fldsLaw) extLaw :=
    z2.comp (((MeasurePreserving.id A).prod z1).comp (measurePreserving_prodAssoc A U fldsLaw))
  have hx : MeasurePreserving ex extLaw (A.prod U) := by
    refine ⟨meas_ex, ?_⟩
    rw [← z3.map_eq, Measure.map_map meas_ex z3.measurable]
    exact (measurePreserving_fst (μ := A.prod U) (ν := fldsLaw)).map_eq
  have h1 := z3.comp (hx.prod (MeasurePreserving.id fldsLaw))
  exact ((MeasurePreserving.id inpLaw).prod h1).comp (measurePreserving_prodAssoc inpLaw extLaw fldsLaw)

theorem kid_putT (g : Good w) (t : Flds) : kidFld (putT w t) = kidFld w := by
  have h1 : smp (putT w t) = smp w := rfl
  have h2 : ex (putT w t).2 = ex w.2 := rfl
  funext i
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (g.piece (g.ranks.2.1 i))
  unfold kidFld
  rw [same_path h1, fld_some hc, fld_some ((same_pc h1 _).trans hc), same_dsk h1 h2]
  rfl

/-- Everything which is known of a sample before the fields of its pieces. -/
abbrev Kn := ((S05.D × ℝ) × E1) × Flds
def kn (w : Smp) : Kn := ((ques w, e1 (q0 w)), spare w)

theorem ques_meas : Measurable ques := measurable_fst.fst.prodMk measurable_fst.snd.fst
theorem kn_meas : Measurable kn := (ques_meas.prodMk (meas_e1.comp meas_q0)).prodMk spare_meas

/-- **The law of one draw.** -/
theorem draw_law (F : Facts) : law.map (fun w => (kn w, kidFld w)) = (law.map kn).prod fldsLaw := by
  have mq : Measurable fun w => (ques w, e1 (q0 w)) := ques_meas.prodMk (meas_e1.comp meas_q0)
  have aA : AEMeasurable (fun w => ((ques w, e1 (q0 w)), kidFld w)) law := mq.aemeasurable.prodMk (kid_meas F)
  -- the spare fields are independent of all the rest
  have h1 : law.map (fun w => (((ques w, e1 (q0 w)), kidFld w), spare w)) = (law.map fun w => ((ques w, e1 (q0 w)), kidFld w)).prod fldsLaw := by
    have aL : AEMeasurable (fun w => (((ques w, e1 (q0 w)), kidFld w), spare w)) law := aA.prodMk spare_meas.aemeasurable
    have e := aL
    rw [← putT_law.map_eq] at e
    conv_lhs => rw [← putT_law.map_eq, AEMeasurable.map_map_of_aemeasurable e putT_law.measurable.aemeasurable]
    have h2 := Measure.map_prod_map law fldsLaw aA.measurable_mk measurable_id
    rw [Measure.map_id] at h2
    rw [Measure.map_congr aA.ae_eq_mk, h2]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae F.good, Measure.quasiMeasurePreserving_fst.ae aA.ae_eq_mk] with z g h3
    refine Prod.ext (Eq.trans ?_ h3) rfl
    show ((ques (putT z.1 z.2), e1 (q0 (putT z.1 z.2))), kidFld (putT z.1 z.2)) = _
    rw [kid_putT g]; rfl
  have h2 := P1854.swap_right (μ := law.map fun w => (ques w, e1 (q0 w))) (ν := fldsLaw) (ρ := fldsLaw)
  have : IsProbabilityMeasure (law.map fun w => (ques w, e1 (q0 w))) := (Measure.isProbabilityMeasure_map_iff mq.aemeasurable).2 inferInstance
  have aL : AEMeasurable (fun w => (((ques w, e1 (q0 w)), kidFld w), spare w)) law := aA.prodMk spare_meas.aemeasurable
  rw [draw_one F] at h1
  have h3 : law.map (fun w => (kn w, kidFld w)) = ((law.map fun w => (ques w, e1 (q0 w))).prod fldsLaw).prod fldsLaw := by
    rw [← h2.map_eq, ← h1, AEMeasurable.map_map_of_aemeasurable h2.measurable.aemeasurable aL]; rfl
  have h4 : law.map kn = (law.map fun w => (ques w, e1 (q0 w))).prod fldsLaw := by
    have h := congrArg (Measure.map Prod.fst) h3
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (kn_meas.aemeasurable.prodMk (kid_meas F)), Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  rw [h3, h4]

end CriticalFK.P1941
#print axioms CriticalFK.P1941.draw_law
#print axioms CriticalFK.P1941.facts_of
