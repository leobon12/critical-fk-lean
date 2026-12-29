import CriticalFK.P997Geo
import CriticalFK.P475NearGood
import CriticalFK.P474Inputs
import CriticalFK.P149BoundaryLaw

/-! P997, part 2: **critical disks with a random length and any label are good** (`P475.Gg`) for almost every field. The label may be fixed or
may depend on the length: `lam` is any finite law of (length, label). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P997
open S05
open S07 (freshMarked branchPath cutReadout CornerRegular)
open S44 (levelLaw critLaw signedSample cutLaw)
open P475 (OK OA Gd Gg Tst Cs sp postV rem kid)

/-- The critical disks as a kernel. -/
def Kk : Kernel (ℝ × ℝ) S05.D := ⟨fun q => S05.K 2 q.1, P475.meas_K.comp measurable_fst⟩

instance : IsFiniteKernel Kk := ⟨⟨1, ENNReal.one_lt_top, fun q => P101.K_le (Or.inr rfl) q.1⟩⟩

/-- Length, label and disk. -/
def Pm (lam : Measure (ℝ × ℝ)) : Measure ((ℝ × ℝ) × S05.D) := lam ⊗ₘ Kk

/-- The disk with its second mark. -/
def fr (w : (ℝ × ℝ) × S05.D) : MarkedD := freshMarked w.2 w.1.2

theorem meas_fr : Measurable fr := P229.measurable_fresh.comp (measurable_snd.prodMk measurable_fst.snd)

/-- Admissible laws of length and label. -/
def Adm (lam : Measure (ℝ × ℝ)) : Prop := ∀ᵐ q ∂lam, 0 < q.1 ∧ 0 < q.2 ∧ q.2 < 1

variable {lam : Measure (ℝ × ℝ)} [IsFiniteMeasure lam]

instance : IsFiniteMeasure (Pm lam) := by unfold Pm; infer_instance

theorem snd_law : (Pm lam).map Prod.snd = (lam.map Prod.fst).bind (S05.K 2) := by
  ext N mN
  have m : Measurable fun l => S05.K 2 l N := (Measure.measurable_coe mN).comp P475.meas_K
  rw [Measure.map_apply measurable_snd mN, Pm, Measure.compProd_apply (measurable_snd mN), Measure.bind_apply mN P475.meas_K.aemeasurable,
    lintegral_map m measurable_fst]
  rfl

omit [IsFiniteMeasure lam] in
theorem ae_first (h : Adm lam) : ∀ᵐ l ∂lam.map Prod.fst, 0 < l :=
  (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).2 (h.mono fun _ hq => hq.1)

theorem ae_oa (h : Adm lam) : ∀ᵐ w ∂Pm lam, OA w.2 := by
  have h1 := P475.ae_OA_bind (ae_first h)
  rw [← snd_law] at h1
  exact ae_of_ae_map measurable_snd.aemeasurable h1

theorem ae_lab (h : Adm lam) : ∀ᵐ w ∂Pm lam, w.1.2 ∈ Ioo (0 : ℝ) 1 := by
  have mS : MeasurableSet {w : (ℝ × ℝ) × S05.D | w.1.2 ∈ Ioo (0 : ℝ) 1} := measurable_fst.snd measurableSet_Ioo
  exact (Measure.ae_compProd_iff mS).2 (h.mono fun q hq => ae_of_all _ fun _ => ⟨hq.2.1, hq.2.2⟩)

theorem ae_marks (h : Adm lam) : ∀ᵐ d ∂(Pm lam).map fr, P112.Marks d := by
  refine (ae_map_iff meas_fr.aemeasurable P475.measurableSet_marks).2 ?_
  filter_upwards [ae_oa h, ae_lab h] with w a b using P475.ok_marks a.ok b

/-- The samples are a mixture of critical cuts. -/
theorem mix_cut (h : Adm lam) : ((Pm lam).map fr).prod critLaw = (lam.map sp).bind cutLaw := by
  have := S44.critLaw_prob
  ext N mN
  let f : MarkedD → ℝ≥0∞ := fun d => critLaw (Prod.mk d ⁻¹' N)
  have mf : Measurable f := measurable_measure_prodMk_left mN
  have mc : Measurable fun z => cutLaw z N := (Measure.measurable_coe mN).comp S44.measurable_cutLaw
  have mg : Measurable fun w => f (fr w) := mf.comp meas_fr
  have e1 : (((Pm lam).map fr).prod critLaw) N = ∫⁻ q, ∫⁻ d, f (fr (q, d)) ∂Kk q ∂lam :=
    (Measure.prod_apply mN).trans ((lintegral_map mf meas_fr).trans (Measure.lintegral_compProd mg))
  have e2 : ((lam.map sp).bind cutLaw) N = ∫⁻ q, cutLaw (sp q) N ∂lam :=
    (Measure.bind_apply mN S44.measurable_cutLaw.aemeasurable).trans (lintegral_map mc P475.measurable_sp)
  rw [e1, e2]
  refine lintegral_congr_ae (h.mono fun q hq => ?_)
  have e3 := P475.cut_apply (u := q.2) hq.1 mN
  exact e3.symm

/-- A test which is measurable for the mixture and vanishes for each cut vanishes for the mixture. -/
theorem mix_zero (h : Adm lam) {F : Cs → ℝ≥0∞} (hF : AEMeasurable F (((Pm lam).map fr).prod critLaw))
    (h0 : ∀ᵐ q ∂lam, ∀ᵐ p ∂cutLaw (sp q), F p = 0) : ∀ᵐ p ∂((Pm lam).map fr).prod critLaw, F p = 0 := by
  refine (lintegral_eq_zero_iff' hF).1 ?_
  rw [mix_cut h] at hF ⊢
  have m : AEMeasurable (fun z => ∫⁻ p, F p ∂cutLaw z) (lam.map sp) :=
    (Measure.aemeasurable_lintegral hF).comp_measurable S44.measurable_cutLaw
  rw [Measure.lintegral_bind S44.measurable_cutLaw.aemeasurable hF, lintegral_map' m P475.measurable_sp.aemeasurable]
  exact (lintegral_congr_ae (h0.mono fun q hq => (lintegral_congr_ae hq).trans lintegral_zero)).trans lintegral_zero

theorem mix_down (h : Adm lam) {p : Cs → Prop} (hp : ∀ᵐ x ∂((Pm lam).map fr).prod critLaw, p x) : ∀ᵐ q ∂lam, ∀ᵐ x ∂cutLaw (sp q), p x := by
  rw [mix_cut h] at hp
  exact ae_of_ae_map P475.measurable_sp.aemeasurable (Measure.ae_ae_of_ae_bind S44.measurable_cutLaw.aemeasurable hp)

theorem quad_sp {q : ℝ × ℝ} (hq : 0 < q.1 ∧ 0 < q.2 ∧ q.2 < 1) : sp q ∈ F04.positiveQuadrant :=
  ⟨mul_pos hq.1 hq.2.1, mul_pos hq.1 (by linarith [hq.2.2])⟩

/-! ## One cut -/

theorem cut_regular (h5 : S44.P5_3) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ p ∂cutLaw z, CornerRegular (branchPath (cutReadout 2 p)) := by
  obtain ⟨h1, h2, -⟩ := P474.cuttingLaw h5 hz
  have h3 := (P149.L5_1_of.2 z hz).2.1
  rw [← h2.2.1] at h3
  exact ae_of_ae_map (S07.measurable_branchPath.comp_aemeasurable h1.1) h3

theorem cut_kids (h5 : S44.P5_3) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {T : S05.D → ℝ≥0∞} (hT : Tst T)
    (h0 : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) :
    ∀ᵐ p ∂cutLaw z, ∀ n ch, (cutReadout 2 p).exploration.offspring n = some ch → T ch.disk = 0 := by
  obtain ⟨h1, h2, h3⟩ := P474.cuttingLaw h5 hz
  exact P231.ae_child_test h1.1 h2.2.2.2.1 (h3.mono fun _ h => h.2.2.2.2.1) hT.meas hT.inv hT.le
    fun l hl => (lintegral_congr_ae (h0 l hl)).trans lintegral_zero

/-! ## The mixture -/

theorem mix_kids (he : S44.CritMap_exists) (h5 : S44.P5_3) (h : Adm lam) {T : S05.D → ℝ≥0∞} (hT : Tst T)
    (h0 : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) :
    ∀ᵐ p ∂((Pm lam).map fr).prod critLaw, ∀ n ch, (cutReadout 2 p).exploration.offspring n = some ch → T ch.disk = 0 := by
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨D⟩ := P475.exists_data he (ae_marks h) n
  have m : Measurable (D.V.indicator fun p => T (D.h p)) := (hT.meas.comp D.mh).indicator D.mV
  have h1 := mix_zero h m.aemeasurable (by
    filter_upwards [mix_down h D.spec, h] with q hs hq
    filter_upwards [hs, cut_kids h5 (quad_sp hq) hT h0] with p a b
    by_cases hp : p ∈ D.V
    · rw [indicator_of_mem hp]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (a.1.2 hp)
      have := b n (pinchChild 2 p.1 p.2 x) (by
        show (rawCut 2 p.1 p.2 n).map _ = _
        rw [hx]; rfl)
      rwa [(a.2 x hx).2.1] at this
    · exact indicator_of_notMem hp _)
  filter_upwards [h1, D.spec] with p a b ch hc
  obtain ⟨x, hx, rfl, -⟩ := P475.child_per hc
  have hV := b.1.1 (show (rawCut 2 p.1 p.2 n).isSome by rw [hx]; rfl)
  rw [indicator_of_mem hV] at a
  rw [(b.2 x hx).2.1]; exact a

theorem mix_time (he : S44.CritMap_exists) (h5 : S44.P5_3) (h : Adm lam) {T : S05.D → ℝ≥0∞} (hT : Tst T)
    (h0 : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) (t : ℝ≥0) :
    ∀ᵐ p ∂((Pm lam).map fr).prod critLaw, postV (fun D => T D.1) p.1 p.2 t = 0 := by
  have H := P475.pst_const t
  have hm := H.post_ae he (F := fun D => T D.1) (hT.meas.comp measurable_fst) (ae_marks h)
  refine mix_zero h hm (h.mono fun q hq => ?_)
  have hz := quad_sp hq
  obtain ⟨h1, h2, -⟩ := P474.cuttingLaw h5 hz
  have e := P475.post_zero ((P114.measurable_lengths.comp P231.measurable_explore).comp_aemeasurable h1.1) (cut_regular h5 hz) H
    (h2.2.2.2.2.1 t) (hT.meas.comp measurable_fst) (P475.mark_of_root hT.inv) (fun d => hT.le _) fun z hz => by
      refine (P475.J_first hT.meas).trans ?_
      exact (lintegral_congr_ae (h0 _ (add_pos hz.1 hz.2))).trans lintegral_zero
  have : IsFiniteMeasure (S05.J 2 (sp q)) := by have := P474.marked_prob hz; infer_instance
  exact (lintegral_eq_zero_iff' (H.post_ae he (F := fun D => T D.1) (hT.meas.comp measurable_fst) (P474.ae_marked hz))).1 e

theorem mix_rest (he : S44.CritMap_exists) (h5 : S44.P5_3) (h : Adm lam) {T : S05.D → ℝ≥0∞} (hT : Tst T)
    (h0 : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂S05.K 2 l, T d = 0) :
    ∀ᵐ p ∂((Pm lam).map fr).prod critLaw, ∀ᵐ t : ℝ, 0 < t → postV (fun D => T D.1) p.1 p.2 t.toNNReal = 0 := by
  have := S44.critLaw_prob
  let m : Measure ℝ≥0 := (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal
  have hm := P475.cs_joint he (fun d g t => postV (fun D => T D.1) d g t) (fun _ _ R a b => P475.post_joint R a b (hT.meas.comp measurable_fst))
    (ae_marks h) m
  have h1 : ∫⁻ q, postV (fun D => T D.1) q.1.1 q.1.2 q.2 ∂(((Pm lam).map fr).prod critLaw).prod m = 0 := by
    rw [lintegral_prod_symm _ hm]
    exact (lintegral_congr fun t => (lintegral_congr_ae (mix_time he h5 h hT h0 t)).trans lintegral_zero).trans lintegral_zero
  filter_upwards [Measure.ae_ae_of_ae_prod ((lintegral_eq_zero_iff' hm).1 h1)] with p hp
  exact (ae_restrict_iff' measurableSet_Ioi).1 (ae_of_ae_map measurable_real_toNNReal.aemeasurable hp)

/-! ## Good disks -/

/-- **Critical disks with random length and any label are good.** -/
theorem ae_gae (hq : S44.Q13_transport) (he : S44.CritMap_exists) (h5 : S44.P5_3) {c : ℝ} (hE : Expl c) (h : Adm lam) :
    ∀ᵐ w ∂Pm lam, OA w.2 ∧ Gae c w.2 w.1.2 := by
  have := P475.level_prob c
  obtain ⟨T, hT, T0, T1⟩ := P475.exists_tstOA
  have down : ∀ {q : Cs → Prop}, (∀ᵐ p ∂((Pm lam).map fr).prod critLaw, q p) →
      ∀ᵐ w ∂Pm lam, ∀ᵐ J ∂levelLaw c, q (signedSample c (fr w, J)) := fun hp => by
    have h1 := P475.ae_pull (P475.sample_meas hq c) (P475.sample_law hq c _ (ae_marks h)) hp
    exact ae_of_ae_map meas_fr.aemeasurable (Measure.ae_ae_of_ae_prod h1)
  filter_upwards [ae_oa h, ae_lab h, down (mix_kids he h5 h hT T0), down (mix_rest he h5 h hT T0)] with w a b c1 c2
  refine ⟨a, ?_⟩
  filter_upwards [hE _ _ a.ok b, c1, c2] with J g k1 k2
  refine ⟨a, b, g, fun n ch hc => T1 _ (P475.kid_form hc) (k1 n ch hc), ?_⟩
  filter_upwards [k2] with t ht h1 h2
  exact T1 _ (P475.rem_form _ _ _) ((ite_eq_left h2).symm.trans (ht h1))

/-- The same for one length and one label. -/
theorem ae_gae_one (hq : S44.Q13_transport) (he : S44.CritMap_exists) (h5 : S44.P5_3) {c : ℝ} (hE : Expl c) {l u : ℝ} (hl : 0 < l)
    (hu : u ∈ Ioo (0 : ℝ) 1) : ∀ᵐ d ∂S05.K 2 l, Gae c d u := by
  have ha : Adm (Measure.dirac (l, u)) := by unfold Adm; rw [ae_dirac_eq]; exact ⟨hl, hu.1, hu.2⟩
  have h1 := Measure.ae_ae_of_ae_compProd (ae_gae hq he h5 hE ha)
  rw [ae_dirac_eq] at h1
  exact (show ∀ᵐ d ∂S05.K 2 l, OA d ∧ Gae c d u from h1).mono fun _ h => h.2

end CriticalFK.P997
