import CriticalFK.P104Canon
import CriticalFK.S05DefsRunPinch
import CriticalFK.P91Marking
import IGBlueprint.Lib.N36_3Change

/-! P104: the canonical field of a disk with source and target is a measurable and invariant observation. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ComplexConjugate ENNReal
namespace CriticalFK.P104
open S04
open MoT.Sk26 (rootAt)
open MoT.S26TR4 (measurable_rootAt₂)

abbrev area (d : S05.MarkedD) : Measure ℂ := (d.1.1.2.1 : Measure ℂ)
/-- The disks for which the canonical chart has a meaning. -/
def GoodD (d : S05.MarkedD) : Prop := ‖d.2‖ = 1 ∧ area d (Metric.ball 0 1)ᶜ = 0 ∧ area d ≠ 0
/-- The canonical field of a disk with source and target. -/
def canonD (γ : ℝ) (d : S05.MarkedD) : HField := canon γ (S05.unitField γ d.1.1) (area d) d.2

/-! ### Measurability -/

theorem measurable_cen {T : Type*} [MeasurableSpace T] {m : T → FiniteMeasure ℂ} (hm : Measurable m) {X : T × ℂ → ℝ}
    (hX : Measurable X) : Measurable fun t => cen (m t : Measure ℂ) fun z => X (t, z) := by
  have hZ : MeasurableSet {t | (m t : Measure ℂ) univ = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp hm)) measurable_const
  refine measurable_of_Ioi fun a => ?_
  have hb : Measurable fun t => bal (P91.lenKer (m t)) (fun z => X (t, z)) a := by
    have h1 : StronglyMeasurable fun p : T × ℂ => Real.arctan (a + X p) :=
      (Real.measurable_arctan.comp (measurable_const.add hX)).stronglyMeasurable
    exact (h1.integral_kernel_prod_right' (κ := P91.lenKer.comap m hm)).measurable
  have e : (fun t => cen (m t : Measure ℂ) fun z => X (t, z)) ⁻¹' Ioi a =
      ({t | (m t : Measure ℂ) univ = 0} ∩ {_t | a < cen (0 : Measure ℂ) (fun _ => (0 : ℝ))}) ∪
        ({t | (m t : Measure ℂ) univ = 0}ᶜ ∩ {t | bal (P91.lenKer (m t)) (fun z => X (t, z)) a < 0}) := by
    ext t
    by_cases h : (m t : Measure ℂ) univ = 0
    · have h0 : (m t : Measure ℂ) = 0 := Measure.measure_univ_eq_zero.1 h
      have h1 : cen (m t : Measure ℂ) (fun z => X (t, z)) = cen (0 : Measure ℂ) (fun _ => (0 : ℝ)) := by
        rw [h0]; unfold cen bal; simp
      show a < cen (m t : Measure ℂ) (fun z => X (t, z)) ↔ _
      rw [h1]
      exact ⟨fun k => Or.inl ⟨h, k⟩, fun k => k.elim And.right fun k => absurd h k.1⟩
    · have hX' : Measurable fun z => X (t, z) := hX.comp measurable_prodMk_left
      have h2 : P91.lenKer (m t) = ((m t : Measure ℂ) univ)⁻¹ • (m t : Measure ℂ) := rfl
      have h3 : ((m t : Measure ℂ) univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
      have h4 : ((m t : Measure ℂ) univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 h
      have h5 : P91.lenKer (m t) ≠ 0 := fun h0 => by
        rw [h2] at h0
        have := congrArg (fun μ : Measure ℂ => μ univ) h0
        simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply] at this
        rw [ENNReal.inv_mul_cancel h (measure_ne_top _ _)] at this; exact one_ne_zero this
      have h6 : cen (P91.lenKer (m t)) (fun z => X (t, z)) = cen (m t : Measure ℂ) (fun z => X (t, z)) := by rw [h2, cen_smul h3 h4]
      have h7 := lt_cen h5 (μ := P91.lenKer (m t)) hX'.aestronglyMeasurable (t := a)
      simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, h, false_and, not_false_eq_true, true_and,
        false_or]
      rw [← h6]; exact h7
  rw [e]
  exact (hZ.inter (MeasurableSet.const _)).union (hZ.compl.inter (measurableSet_lt hb measurable_const))

theorem measurable_gs {T : Type*} [MeasurableSpace T] {m : T → FiniteMeasure ℂ} (hm : Measurable m) {y : T → ℂ} (hy : Measurable y) :
    Measurable fun t => gs (m t) (y t) :=
  measurable_cen hm (X := fun p => Real.log (rootAt (y p.1) p.2).im)
    (Complex.measurable_im.comp (measurable_rootAt₂.comp ((hy.comp measurable_fst).prodMk measurable_snd))).log

theorem measurable_gb {T : Type*} [MeasurableSpace T] {m : T → FiniteMeasure ℂ} (hm : Measurable m) {y : T → ℂ} (hy : Measurable y) :
    Measurable fun t => gb (m t) (y t) :=
  measurable_cen hm (X := fun p => Real.exp (gs (m p.1) (y p.1)) * (rootAt (y p.1) p.2).re)
    (((measurable_gs hm hy).comp measurable_fst).exp.mul
      (Complex.measurable_re.comp (measurable_rootAt₂.comp ((hy.comp measurable_fst).prodMk measurable_snd))))

theorem conf_strip : Conf (fun z => Complex.log (uncayley z)) dWin quantumStrip := S06P9.conf_log.comp P88.conf_uncayley

theorem measurable_unitField (γ : ℝ) : Measurable (S05.unitField γ) := (measurable_chg γ conf_strip).comp measurable_fst

/-- The mark, with a fallback. -/
def mk1 (y : ℂ) : ℂ := by classical exact if ‖y‖ = 1 then y else 1
theorem mk1_norm (y : ℂ) : ‖mk1 y‖ = 1 := by unfold mk1; split_ifs with h; exacts [h, norm_one]
theorem mk1_eq {y : ℂ} (h : ‖y‖ = 1) : mk1 y = y := by unfold mk1; simp [h]
theorem measurable_mk1 : Measurable mk1 := by
  unfold mk1; exact Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) measurable_id measurable_const

theorem measurable_backs {T : Type*} [MeasurableSpace T] {s b : T → ℝ} {y : T → ℂ} (hs : Measurable s) (hb : Measurable b) (hy : Measurable y)
    (z : ℂ) : Measurable fun t => back (s t) (b t) (y t) z := by
  unfold back
  refine hy.mul (P88.measurable_cayley.comp ?_)
  exact (Complex.measurable_ofReal.comp hs.neg.exp).mul (measurable_const.sub (Complex.measurable_ofReal.comp hb))

/-- The canonical field of a measurable family of disks. -/
theorem measurable_canon_fam (γ : ℝ) {T : Type} [MeasurableSpace T] {u : T → S04.DiskField} {m : T → FiniteMeasure ℂ} {y : T → ℂ}
    (hu : Measurable u) (hm : Measurable m) (hy : Measurable y) (h1 : ∀ t, ‖y t‖ = 1) :
    Measurable fun t => canon γ (u t) (m t) (y t) := by
  have hs := measurable_gs hm hy
  have hb := measurable_gb hm hy
  have h2 : Measurable fun q : Fld dWin × T => chg γ hWin (back (gs (m q.2) (y q.2)) (gb (m q.2) (y q.2)) (y q.2)) q.1 :=
    MoT.S05M6.measurable_chg_family (Ω := T) γ (U := dWin) (V := hWin) (F := fun t => back (gs (m t) (y t)) (gb (m t) (y t)) (y t))
      (fun t => conf_back (h1 t) _ _) fun z _ => measurable_backs hs hb hy z
  exact Measurable.comp (g := fun q : Fld dWin × T => chg γ hWin (back (gs (m q.2) (y q.2)) (gb (m q.2) (y q.2)) (y q.2)) q.1)
    (f := fun t => (u t, t)) h2 (hu.prodMk measurable_id)

theorem measurable_canon1 (γ : ℝ) : Measurable fun d : S05.MarkedD => canon γ (S05.unitField γ d.1.1) (area d) (mk1 d.2) :=
  measurable_canon_fam γ (u := fun d : S05.MarkedD => S05.unitField γ d.1.1) (m := fun d => d.1.1.2.1) (y := fun d => mk1 d.2)
    ((measurable_unitField γ).comp measurable_fst.fst) measurable_fst.fst.snd.fst (measurable_mk1.comp measurable_snd) fun _ => mk1_norm _

theorem measurableSet_good : MeasurableSet {d : S05.MarkedD | GoodD d} := by
  have hm : Measurable fun d : S05.MarkedD => area d := measurable_subtype_coe.comp measurable_fst.fst.snd.fst
  have h1 : MeasurableSet {d : S05.MarkedD | ‖d.2‖ = 1} := measurableSet_eq_fun measurable_snd.norm measurable_const
  have h2 : MeasurableSet {d : S05.MarkedD | area d (Metric.ball 0 1)ᶜ = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe Metric.isOpen_ball.measurableSet.compl).comp hm) measurable_const
  have h3 : MeasurableSet {d : S05.MarkedD | area d univ = 0} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hm) measurable_const
  have e : {d : S05.MarkedD | GoodD d} = {d | ‖d.2‖ = 1} ∩ ({d | area d (Metric.ball 0 1)ᶜ = 0} ∩ {d | area d univ = 0}ᶜ) := by
    ext d; simp [GoodD, Measure.measure_univ_eq_zero]
  rw [e]; exact h1.inter (h2.inter h3.compl)

open Classical in
/-- The tests: functions of the canonical field, zero outside the good disks. -/
def testF (γ : ℝ) (Ψ : HField → ℝ≥0∞) (d : S05.MarkedD) : ℝ≥0∞ := if GoodD d then Ψ (canonD γ d) else 0

theorem measurable_testF (γ : ℝ) {Ψ : HField → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (testF γ Ψ) := by
  classical
  have e : testF γ Ψ = fun d => if GoodD d then
      Ψ (canon γ (S05.unitField γ d.1.1) (area d) (mk1 d.2)) else 0 := by
    funext d; unfold testF
    by_cases h : GoodD d
    · simp only [h, ite_true]; rw [mk1_eq h.1]; rfl
    · simp only [h, ite_false]
  rw [e]; exact Measurable.ite measurableSet_good (hΨ.comp (measurable_canon1 γ)) measurable_const

/-! ### Invariance -/

theorem ball_eq : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := by
  ext z; rw [Lib.N36_3.mem_D_iff, mem_ball_zero_iff]

/-- A conformal map of the disk which is continuous on the closed disk is an automorphism, on the closed disk. -/
theorem exists_aut {f : ℂ → ℂ} (hf : ConfOnto f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1)) :
    ∃ g : DiskAut, EqOn f (autMap g) (Metric.closedBall 0 1) := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  obtain ⟨hd, hb⟩ := hf
  rw [e] at hd hb
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (Metric.mem_ball_self one_pos)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  obtain ⟨l, hl, H⟩ := Lib.N36_3.disk_automorphism (N := f) (by rwa [ball_eq]) (by rwa [ball_eq]) (by rwa [ball_eq]) ha0
  let g : DiskAut := ⟨(a, l), ha1, hl⟩
  have h1 : EqOn f (autMap g) (Metric.ball 0 1) := fun z hz => by
    rw [H z (by rwa [ball_eq]), P88.autMap_def]; unfold Lib.N36_3.diskMob; rw [mul_div_assoc]
  refine ⟨g, h1.of_subset_closure hc ?_ Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])⟩
  intro z hz
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  have h2 := P88.one_sub_ne (a := a) ha1 hz'
  have : ContinuousAt (autMap g) z := by
    unfold autMap
    exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) h2
  exact this.continuousWithinAt

theorem surf_field {γ : ℝ} {d d' : S05.MarkedD} {f : ℂ → ℂ}
    (h : S05.markedSurface γ d' = (S05.markedSurface γ d).pull γ dWin f) :
    S05.unitField γ d'.1.1 = chg γ dWin f (S05.unitField γ d.1.1) ∧
      bdryMark dWin d'.2 = (bdryMark dWin d.2).comap f ⊓ 𝓟 (points dWin) ∧
      bdryMark dWin d'.1.2 = (bdryMark dWin d.1.2).comap f ⊓ 𝓟 (points dWin) := by
  unfold S05.markedSurface Srf.pull at h
  injection h with _ h2 h3
  exact ⟨h2, congrFun h3 1, congrFun h3 0⟩

theorem mark_neBot {y : ℂ} (hy : ‖y‖ ≤ 1) : (bdryMark dWin y).NeBot := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  unfold bdryMark; rw [e]
  have : y ∈ closure (Metric.ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hy
  exact mem_closure_iff_nhdsWithin_neBot.1 this

theorem mark_le {y : ℂ} (h : (bdryMark dWin y).NeBot) : ‖y‖ ≤ 1 := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  unfold bdryMark at h; rw [e] at h
  have : y ∈ closure (Metric.ball (0 : ℂ) 1) := mem_closure_iff_nhdsWithin_neBot.2 h
  rw [closure_ball _ one_ne_zero] at this; exact mem_closedBall_zero_iff.1 this

/-- The marks correspond. -/
theorem mark_map {f : ℂ → ℂ} (hf : ConfOnto f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1)) {y y' : ℂ}
    (h : bdryMark dWin y' = (bdryMark dWin y).comap f ⊓ 𝓟 (points dWin)) (h1 : ‖y‖ ≤ 1 ∨ ‖y'‖ ≤ 1) : ‖y'‖ ≤ 1 ∧ y = f y' := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  have h2 : ‖y'‖ ≤ 1 := by
    rcases h1 with h1 | h1
    · refine mark_le ?_
      rw [h]
      have := mark_neBot h1
      refine Filter.inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨V, hV, hVU⟩ := hU
      have h3 : V ∩ points dWin ∈ bdryMark dWin y := inter_mem hV (mem_inf_of_right (mem_principal_self _))
      obtain ⟨w, hw, hwD⟩ := this.nonempty_of_mem h3
      obtain ⟨z, hz, rfl⟩ := hf.2.surjOn hwD
      exact ⟨z, hVU hw, hz⟩
    · exact h1
  refine ⟨h2, ?_⟩
  have := mark_neBot h2
  have t1 : Tendsto f (bdryMark dWin y') (𝓝 y) := by
    rw [h]; exact (tendsto_comap.mono_left inf_le_left).mono_right inf_le_left
  have t2 : Tendsto f (bdryMark dWin y') (𝓝 (f y')) := by
    unfold bdryMark; rw [e]
    exact (hc y' (mem_closedBall_zero_iff.2 h2)).mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
  exact tendsto_nhds_unique t1 t2

theorem aut_iff (g : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖autMap g z‖ < 1 ↔ ‖z‖ < 1 := by
  refine ⟨fun h => lt_of_le_of_ne hz fun h1 => ?_, P88.autMap_lt g⟩
  rw [P88.autMap_circle g h1] at h; exact lt_irrefl _ h

/-- **The canonical field is invariant.** -/
theorem canonD_inv {γ : ℝ} {d d' : S05.MarkedD} {f : ℂ → ℂ} (h1 : S05.DiskDataSupported d'.1.1)
    (hf : ConfOnto f dWin dWin) (hc : ContinuousOn f (Metric.closedBall 0 1))
    (hs : S05.markedSurface γ d' = (S05.markedSurface γ d).pull γ dWin f) (ha : area d = (area d').map f) :
    (GoodD d ↔ GoodD d') ∧ (GoodD d' → canonD γ d = canonD γ d') := by
  obtain ⟨g, hg⟩ := exists_aut hf hc
  obtain ⟨s1, s2, -⟩ := surf_field hs
  have hsup : ∀ᵐ z ∂area d', ‖z‖ ≤ 1 := by
    have := h1.1; rw [ae_iff]; convert this using 2; ext z; simp
  have hm : area d = (area d').map (autMap g) := by
    rw [ha]; exact Measure.map_congr (hsup.mono fun z hz => hg (mem_closedBall_zero_iff.2 hz))
  have hgm := P88.measurable_autMap g
  have a1 : area d (Metric.ball 0 1)ᶜ = area d' (Metric.ball 0 1)ᶜ := by
    rw [hm, Measure.map_apply hgm Metric.isOpen_ball.measurableSet.compl]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (hsup.mono fun z hz => ?_))
    simpa using not_congr (aut_iff g hz)
  have a2 : area d ≠ 0 ↔ area d' ≠ 0 := by rw [hm, Ne, Ne, Measure.map_eq_zero_iff hgm.aemeasurable]
  have a3 : ‖d.2‖ = 1 ↔ ‖d'.2‖ = 1 := by
    constructor
    · intro h
      obtain ⟨h2, h3⟩ := mark_map hf hc s2 (Or.inl h.le)
      refine le_antisymm h2 (not_lt.1 fun h4 => ?_)
      rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
      have := P88.autMap_lt g h4; rw [← h3, h] at this; exact lt_irrefl _ this
    · intro h
      obtain ⟨h2, h3⟩ := mark_map hf hc s2 (Or.inr h.le)
      rw [h3, hg (mem_closedBall_zero_iff.2 h2)]; exact P88.autMap_circle g h
  refine ⟨by unfold GoodD; rw [a1, a2, a3], fun H => ?_⟩
  obtain ⟨h2, h3⟩ := mark_map hf hc s2 (Or.inr H.1.le)
  rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
  have hb : ∀ᵐ z ∂area d', ‖z‖ < 1 := by
    have := H.2.1; rw [ae_iff]; convert this using 2; ext z; simp
  have := canon_aut γ g H.1 (S05.unitField γ d.1.1) H.2.2 hb
  unfold canonD
  rw [h3, hm, ← this, s1]
  congr 1
  exact (S03S2.chg_congr' γ (fun z hz => hg (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _).symm

theorem testF_inv (γ : ℝ) (Ψ : HField → ℝ≥0∞) : S05.MarkInvariant γ (testF γ Ψ) := by
  intro d d' f _ h1 hf hc hs ha _
  obtain ⟨e1, e2⟩ := canonD_inv h1 hf hc hs ha
  unfold testF
  by_cases h : GoodD d'
  · simp only [e1.2 h, h, ite_true]; rw [e2 h]
  · simp only [h, mt e1.1 h, ite_false]

end CriticalFK.P104
