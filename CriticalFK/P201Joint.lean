import CriticalFK.P201Back
import CriticalFK.P201Select
import IGBlueprint.Lib.GaMarkov79

/-! P201: one jointly Borel version of the two-valued sets for all windows, from existence and
uniqueness for each window (Lusin and Souslin). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
  IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Lwc
open scoped Classical

namespace CriticalFK.P201

/-- Admissible offsets. -/
def Off (a b : ℝ) : Prop := 0 < a ∧ 0 < b ∧ 2 * heightGap ≤ a + b

/-- Uniqueness in one window, among all couplings. -/
def Uniq (U : Window) (c a b : ℝ) (F : Fld U → Layer) : Prop :=
  ∀ P : Measure (Fld U × Layer), TwoValuedCoupling U c a b P →
    ∀ᵐ x ∂P, x.2.trace = (F x.1).trace ∧ ∀ n, CellIndex U x.2 n → x.2.label n = (F x.1).label n

variable {U : Window} {c a b : ℝ} {F : Fld U → Layer}

/-- A solution of the relation is carried by the graph of the map. -/
theorem rel_graph (hU : LQGMetric.ZBAdmissible U) (hF : Uniq U c a b F) {ν : ProbabilityMeasure ZP}
    (h : ((cw U, c, a, b), ν) ∈ Rel) :
    ∀ᵐ z ∂(ν : Measure ZP), z.2 = cl (nrm U (F (decode U z.1))) := by
  have h1 := ae_of_ae_map (meas_dec2 U).aemeasurable (hF _ (coupling_of_rel hU h))
  filter_upwards [h1, h.2.1] with z hz hz'
  have h2 := hz'.1
  rw [show dw ((cw U, c, a, b) : TP).1 = U from dw_cw U] at h2
  have h3 : nrm U (dl z.2) = dl z.2 := by
    refine layer_ext rfl (funext fun n => ?_)
    show (if CellIndex U (dl z.2) n then (dl z.2).label n else 0) = _
    by_cases hn : CellIndex U (dl z.2) n
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]; exact ((goodL_iff.1 h2).2.2.2.2 n hn).symm
  rw [← hz'.2, ← h3]
  exact congrArg cl (nrm_eq hz.1 hz.2)

theorem rel_uniq (hU : LQGMetric.ZBAdmissible U) (hm : Measurable F) (hF : Uniq U c a b F)
    {ν ν' : ProbabilityMeasure ZP} (h : ((cw U, c, a, b), ν) ∈ Rel) (h' : ((cw U, c, a, b), ν') ∈ Rel) :
    ν = ν' := by
  have hg : Measurable fun x : Code => (x, cl (nrm U (F (decode U x)))) :=
    measurable_id.prodMk ((meas_cl.comp (meas_nrmU U)).comp (hm.comp (measurable_decode U)))
  have key : ∀ {ν : ProbabilityMeasure ZP}, ((cw U, c, a, b), ν) ∈ Rel →
      (ν : Measure ZP) = ((gffLaw U fun _ => c).map (code U)).map
        fun x => (x, cl (nrm U (F (decode U x)))) := by
    intro ν h
    rw [← rel_fst hU h, Measure.map_map hg measurable_fst]
    conv_lhs => rw [← Measure.map_id (μ := (ν : Measure ZP))]
    refine Measure.map_congr ?_
    filter_upwards [rel_graph hU hF h] with z hz
    exact Prod.ext rfl hz
  exact Subtype.ext ((key h).trans (key h').symm)

theorem dec_enc (x : Fld U × Layer) : dec2 U (enc2 U x) = (x.1, nrm U x.2) := by
  show (decode U (code U x.1), dl (cl (nrm U x.2))) = _
  rw [decode_code, dl_cl]

/-- The map in normal form is again a two-valued map. -/
theorem map_of_ae (hU : LQGMetric.ZBAdmissible U) (hF : TwoValuedMap U c a b F)
    (hR : ∀ᵐ h ∂gffLaw U (fun _ => c), Ring (off U (F h))) {G : Fld U → Layer} (hG : Measurable G)
    (h : ∀ᵐ k ∂gffLaw U (fun _ => c), G k = nrm U (F k)) : TwoValuedMap U c a b G := by
  have hp : Measurable fun k : Fld U => (k, F k) := measurable_id.prodMk hF.1
  have hR' : ∀ᵐ x ∂(gffLaw U fun _ => c).map (fun k => (k, F k)), Ring (off U x.2) := by
    refine (ae_map_iff hp.aemeasurable ?_).2 hR
    have h0 : Measurable fun x : Fld U × Layer => off U x.2 :=
      meas_off.comp (measurable_const.prodMk measurable_snd)
    exact h0 meas_ring
  have h1 := coupling_of_rel hU (rel_of_coupling hU hF.2 hR')
  have e : ((codeLaw U _ hF.2.1 : ProbabilityMeasure ZP) : Measure ZP).map (dec2 U) =
      (gffLaw U fun _ => c).map fun k => (k, G k) := by
    show (((gffLaw U fun _ => c).map fun k => (k, F k)).map (enc2 U)).map (dec2 U) = _
    rw [Measure.map_map (meas_dec2 U) (meas_enc2 U),
      Measure.map_map ((meas_dec2 U).comp (meas_enc2 U)) hp]
    refine Measure.map_congr ?_
    filter_upwards [h] with k hk
    show dec2 U (enc2 U (k, F k)) = _
    rw [dec_enc, hk]
  rw [e] at h1
  exact ⟨hG, h1⟩

/-- **One Borel version for all windows.** -/
theorem exists_family (H1 : ∀ U, IsDirichletDomain U → ∀ c a b, Off a b → ∃ F : Fld U → Layer,
      TwoValuedMap U c a b F ∧ Uniq U c a b F ∧ ∀ᵐ h ∂gffLaw U (fun _ => c), Ring (off U (F h)))
    (H3 : MeasurableSet {U : Window | IsDirichletDomain U})
    (H4 : ∀ U, IsDirichletDomain U → LQGMetric.ZBAdmissible U) : ∃ F, TwoValuedFamilySpec F := by
  set S : Set TP := {t | IsDirichletDomain (dw t.1) ∧ Off t.2.2.1 t.2.2.2 ∧ cw (dw t.1) = t.1}
  have hS : MeasurableSet S := by
    refine ((meas_dw.comp measurable_fst) H3).inter (MeasurableSet.inter ?_ ?_)
    · have ha : Measurable fun t : TP => t.2.2.1 := by fun_prop
      have hb : Measurable fun t : TP => t.2.2.2 := by fun_prop
      exact (measurableSet_lt measurable_const ha).inter ((measurableSet_lt measurable_const hb).inter
        (measurableSet_le measurable_const (ha.add hb)))
    · exact measurableSet_eq_fun ((meas_cw.comp meas_dw).comp measurable_fst) measurable_fst
  have hStc : ∀ t ∈ S, ∃ U c a b, IsDirichletDomain U ∧ Off a b ∧ t = (cw U, c, a, b) := by
    rintro ⟨s, c, a, b⟩ ⟨h1, h2, h3⟩
    exact ⟨dw s, c, a, b, h1, h2, by rw [show cw (dw s) = s from h3]⟩
  have hR' : ∀ {U c a b} {F : Fld U → Layer}, TwoValuedMap U c a b F →
      (∀ᵐ h ∂gffLaw U (fun _ => c), Ring (off U (F h))) →
      ∀ᵐ x ∂(gffLaw U fun _ => c).map (fun k => (k, F k)), Ring (off U x.2) := by
    intro U c a b F hF hR
    have hp : Measurable fun k : Fld U => (k, F k) := measurable_id.prodMk hF.1
    refine (ae_map_iff hp.aemeasurable ?_).2 hR
    have h0 : Measurable fun x : Fld U × Layer => off U x.2 :=
      meas_off.comp (measurable_const.prodMk measurable_snd)
    exact h0 meas_ring
  obtain ⟨K, hK, hKR⟩ := exists_sel hS meas_Rel
    (by
      intro t ht
      obtain ⟨U, c, a, b, hU, hab, rfl⟩ := hStc t ht
      obtain ⟨F, hF, -, hR⟩ := H1 U hU c a b hab
      exact ⟨_, rel_of_coupling (H4 U hU) hF.2 (hR' hF hR)⟩)
    (by
      intro t ht ν ν' h h'
      obtain ⟨U, c, a, b, hU, hab, rfl⟩ := hStc t ht
      obtain ⟨F, hF, hu, hR⟩ := H1 U hU c a b hab
      exact rel_uniq (H4 U hU) hF.1 hu h h')
  obtain ⟨Φ, hΦ, hΦK⟩ := exists_graph K
  have hdl : Measurable fun q : TP × Code => dl (Φ q) := meas_dl.comp hΦ
  refine ⟨fun U c a b h => if ((cw U, c, a, b) : TP) ∈ S then dl (Φ ((cw U, c, a, b), code U h))
    else emptyLayer, fun U hU c a b ha hb hab => ?_, fun V => ?_⟩
  · have ht : ((cw U, c, a, b) : TP) ∈ S :=
      ⟨by rw [show dw ((cw U, c, a, b) : TP).1 = U from dw_cw U]; exact hU, ⟨ha, hb, hab⟩,
        congrArg cw (dw_cw U)⟩
    simp only [ht, ite_true]
    obtain ⟨F, hF, hu, hR⟩ := H1 U hU c a b ⟨ha, hb, hab⟩
    have hUa := H4 U hU
    refine map_of_ae hUa hF hR (hdl.comp (measurable_const.prodMk (measurable_code U))) ?_
    have hrel := rel_of_coupling hUa hF.2 (hR' hF hR)
    have hKt := hKR _ ht _ hrel
    have hg : Measurable fun x : Code => cl (nrm U (F (decode U x))) :=
      (meas_cl.comp (meas_nrmU U)).comp (hF.1.comp (measurable_decode U))
    have h1 := hΦK (cw U, c, a, b) _ hg (by rw [hKt]; exact rel_graph hUa hu hrel)
    rw [hKt] at h1
    have h2 := ae_of_ae_map (meas_enc2 U).aemeasurable h1
    have hp : Measurable fun k : Fld U => (k, F k) := measurable_id.prodMk hF.1
    have h3 := ae_of_ae_map hp.aemeasurable h2
    filter_upwards [h3] with k hk
    have hk' : cl (nrm U (F k)) = Φ ((cw U, c, a, b), code U k) := hk
    show dl (Φ ((cw U, c, a, b), code U k)) = _
    rw [← hk', dl_cl]
  · have hle : MeasurableSet {U : Window | U ≤ V} := by
      have e : {U : Window | U ≤ V} = ⋂ n : {n : ℕ // ¬ bl n ≤ V}, {U : Window | (bl n.1 : Set ℂ) ⊆ points U}ᶜ := by
        ext O
        simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, mem_compl_iff]
        constructor
        · intro h n hn h'; exact hn (h'.trans h)
        · intro h z hz
          obtain ⟨n, h1, h2⟩ := exists_bl O.isOpen hz
          by_contra h3
          exact h n (fun h4 => h3 (h4 h1)) h2
      rw [e]
      exact MeasurableSet.iInter fun n : {n : ℕ // ¬ bl n ≤ V} => (meas_sub (bl n.1).isOpen).compl
    -- the code of the restriction, written without the choice in `restrictField`
    set cr : Window × Fld V → Code := fun q j =>
      if (block j.1 : Set ℂ) ⊆ points q.1 then q.2 (asTest V (IGBlueprint.QMarkov.gen j)) else 0 with hcr
    have hcrm : Measurable cr := by
      refine measurable_pi_iff.2 fun j => Measurable.ite ?_ ?_ measurable_const
      · exact measurable_fst (measurableSet_subset_window (block j.1).isCompact)
      · exact (meas_ev _).comp measurable_snd
    have hcre : ∀ q : Window × Fld V, q.1 ≤ V → code q.1 (restrictField q.1 q.2) = cr q := by
      rintro ⟨U, h⟩ hUV
      funext j
      show code U (restrictField U h) j = if (block j.1 : Set ℂ) ⊆ points U then _ else 0
      by_cases hj : (block j.1 : Set ℂ) ⊆ points U
      · rw [ite_eq_left hj, IGBlueprint.QMarkov.code_eq hj, IGBlueprint.Lib.N2_3R.restrictField_apply hUV,
          IGBlueprint.QMarkov.asTest_coe' (IGBlueprint.QMarkov.gen j)
            (subset_trans (IGBlueprint.QMarkov.tsupport_gen j) hj)]
      · rw [ite_eq_right hj]
        unfold code; exact dite_eq_right hj
    have ht : Measurable fun x : Window × ℝ × ℝ × ℝ × Fld V =>
        ((cw x.1, x.2.1, x.2.2.1, x.2.2.2.1) : TP) :=
      (meas_cw.comp measurable_fst).prodMk (by fun_prop)
    have hx : Measurable fun x : Window × ℝ × ℝ × ℝ × Fld V => cr (x.1, x.2.2.2.2) :=
      hcrm.comp (measurable_fst.prodMk (by fun_prop))
    have h1 : Measurable fun x : Window × ℝ × ℝ × ℝ × Fld V => if x.1 ≤ V then
        (if ((cw x.1, x.2.1, x.2.2.1, x.2.2.2.1) : TP) ∈ S then
          dl (Φ ((cw x.1, x.2.1, x.2.2.1, x.2.2.2.1), cr (x.1, x.2.2.2.2))) else emptyLayer)
        else emptyLayer :=
      Measurable.ite (measurable_fst hle) (Measurable.ite (ht hS) (hdl.comp (ht.prodMk hx))
        measurable_const) measurable_const
    refine meas_eq h1 fun x => ?_
    by_cases hxV : x.1 ≤ V
    · simp only [hxV, ite_true, hcre (x.1, x.2.2.2.2) hxV]
    · simp only [hxV, ite_false]

end CriticalFK.P201
