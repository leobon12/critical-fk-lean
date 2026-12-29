import CriticalFK.P650Plan
import CriticalFK.P475Read

/-! P1719: Borel versions of the chart and of the field of a piece, for one cut number `m`; the label `n` is split over its cut numbers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1719
open P650
open S44 (levelLaw cutConst critLaw)
open S07 (cutIndex cutReadout)

/-! ## Pieces and cut numbers -/

variable {w : Smp} {n m : ℕ}

theorem pc_some (h : cutIndex (br w) n = some m) : ∃ c, pc w n = some c ∧ (cutReadout 2 (smp w)).exploration.offspring m = some c := by
  obtain ⟨j, ch, h1, h2, h3⟩ := P157.cut_offspring h
  refine ⟨ch, ?_, h2⟩
  unfold pc
  rw [show S07.jumpEnumeration (path w) n = some j from h1]
  exact h3

theorem pc_none (h : cutIndex (br w) n = none) : pc w n = none := by
  unfold pc
  unfold S07.cutIndex at h
  change (match S07.jumpEnumeration (path w) n with
    | none => none
    | some j => _) = none at h
  cases hj : S07.jumpEnumeration (path w) n with
  | none => rfl
  | some j =>
    rw [hj] at h
    simp only at h ⊢
    split_ifs at h with hx
    unfold S07.jumpComponent
    rw [dite_eq_right hx]

theorem index_meas (H : S44.CritMap_exists) (n : ℕ) (o : Option ℕ) : NullMeasurableSet {w | cutIndex (br w) n = o} law := by
  have hs : ∀ m, NullMeasurableSet {w | cutIndex (br w) n = some m} law := fun m => by
    have h := P475.index_null H marks_ae n m
    rw [← smp_law] at h
    exact h.preimage ⟨meas_smp, Measure.AbsolutelyContinuous.rfl⟩
  cases o with
  | some m => exact hs m
  | none =>
    have e : {w | cutIndex (br w) n = none} = (⋃ m, {w | cutIndex (br w) n = some m})ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
      cases cutIndex (br w) n <;> simp
    rw [e]
    exact (NullMeasurableSet.iUnion hs).compl

/-- A function which on each part `cutIndex = o` agrees with a measurable one is measurable. -/
theorem split {Z : Type*} [MeasurableSpace Z] (H : S44.CritMap_exists) (n : ℕ) {X : Smp → Z}
    (h : ∀ o, ∃ Y : Smp → Z, AEMeasurable Y law ∧ ∀ᵐ w ∂law, cutIndex (br w) n = o → X w = Y w) : AEMeasurable X law := by
  have e : ⋃ o : Option ℕ, {w | cutIndex (br w) n = o} = univ := eq_univ_of_forall fun w => mem_iUnion.2 ⟨_, rfl⟩
  rw [← Measure.restrict_univ (μ := law), ← e, aemeasurable_iUnion_iff]
  intro o
  obtain ⟨Y, h1, h2⟩ := h o
  exact h1.restrict.congr (((ae_restrict_iff'₀ (index_meas H n o)).2 h2).mono fun w hw => hw.symm)

/-! ## Evaluation of a measurable chart at a measurable point -/

theorem chart_at {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ} (hf : ∀ ω, MoT.Conf (f ω) dWin dWin)
    (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {y : Ω → ℂ} (my : Measurable y) (hy : ∀ ω, y ω ∈ points dWin) :
    Measurable fun ω => f ω (y ω) := by
  have h : Measurable (Function.uncurry fun (z : points dWin) (ω : Ω) => f ω z) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuousOn_iff_continuous_domRestrict.1 (hf ω).diff.continuousOn) fun z => mf z z.2
  exact h.comp ((my.subtype_mk (h := hy)).prodMk measurable_id)

/-! ## The chart for one cut number -/

/-- The disk of a cut, scaled to length 1. -/
def un1 (d : S05.D) : S05.D := (S08.scaleDisk ((P475.per d ^ 2)⁻¹) d.1, d.2)

theorem meas_un1 : Measurable un1 :=
  (P494.measurable_scaleDisk.comp (((P475.measurable_per.pow_const 2).inv).prodMk measurable_fst)).prodMk measurable_snd

variable (D : ∀ m, P475.Data m ((P475.mkd (S05.K 2 1)).prod critLaw)) (Y : Smp → S05.D)

/-- The chart of the cut number `m`, for the disk `Y`. -/
def F (m : ℕ) (w : Smp) : ℂ → ℂ := (D m).C (smp w) ∘ P157.mv (un1 ((D m).h (smp w)), Y w)

theorem F_conf (m : ℕ) (w : Smp) : MoT.Conf (F D Y m w) dWin dWin := ((D m).conf _).comp (P157.mv_onto _).conf

variable {Y}

theorem F_meas (mY : Measurable Y) (m : ℕ) {z : ℂ} (hz : z ∈ points dWin) : Measurable fun w => F D Y m w z := by
  have m1 : Measurable fun w => P157.mv (un1 ((D m).h (smp w)), Y w) z :=
    (P157.measurable_mv z).comp ((meas_un1.comp ((D m).mh.comp meas_smp)).prodMk mY)
  exact chart_at (f := fun w => (D m).C (smp w)) (fun w => (D m).conf _) (fun z hz => ((D m).mch z hz).comp meas_smp) m1
    fun w => (P157.mv_onto _).conf.maps hz

/-- The field in this chart. -/
def T (Y : Smp → S05.D) (m : ℕ) (w : Smp) : Fld dWin := pullAdd dWin (F D Y m w) (fun _ => -(D m).k (smp w)) w.1.2.2

theorem T_meas (mY : Measurable Y) (m : ℕ) : Measurable (T D Y m) :=
  (IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := dWin) (F D Y m) (fun w _ => -(D m).k (smp w)) (fun w => (F_conf D Y m w).diff)
    (fun w => (F_conf D Y m w).inj) (fun w => (F_conf D Y m w).maps) (fun _ hz => F_meas D mY m hz) (fun _ => continuousOn_const)
    fun _ _ => ((D m).mc.comp meas_smp).neg).comp (measurable_fst.snd.snd.prodMk measurable_id)

/-- **The chart and the constant of the piece** from the Borel data. -/
theorem eq_ae (n : ℕ) (hY : ∀ᵐ w ∂law, dsk w n = Y w) :
    ∀ᵐ w ∂law, ∀ m, cutIndex (br w) n = some m → ∃ c, pc w n = some c ∧ cht w n = F D Y m w ∧ cutConst 0 c = (D m).k (smp w) := by
  have h1 : ∀ᵐ w ∂law, ∀ m, _ := ae_all_iff.2 fun m => P475.ae_pull meas_smp smp_law (D m).spec
  have h2 : ∀ᵐ w ∂law, ∀ m, _ := ae_all_iff.2 fun m => P475.ae_pull meas_smp smp_law (D m).chart
  filter_upwards [h1, h2, hY] with w a b e m hm
  obtain ⟨c, hc, ho⟩ := pc_some hm
  obtain ⟨x, hx, ex, hp⟩ := P475.child_per ho
  obtain ⟨a1, a2, -⟩ := (a m).2 x hx
  have hd : c.disk = (D m).h (smp w) := by rw [ex]; exact a2
  refine ⟨c, hc, ?_, ?_⟩
  · have hu : P650.unit c = un1 ((D m).h (smp w)) := by unfold P650.unit un1; rw [hp, hd]
    have hch : c.chart = (D m).C (smp w) := by rw [ex]; exact b m x hx
    unfold cht
    rw [hc]
    show c.chart ∘ P157.mv (unit c, dsk w n) = _
    rw [hu, hch, e]; rfl
  · rw [ex]
    exact (a1 0).trans (zero_add _)

end CriticalFK.P1719
