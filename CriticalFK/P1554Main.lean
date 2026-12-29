import CriticalFK.P736Plan
import CriticalFK.P38ConformalCells
import CriticalFK.P38PlaneCoupling
import CriticalFK.P38ConformalWindows

/-! P1554: covariance of the two-valued layers in a fixed pair of subwindows of a puncture chart.
If the puncture lies in the subwindow, the restricted chart is again a puncture chart; otherwise
both subwindows are bounded and the restricted chart is a conformal bijection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Bornology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open SupercriticalConformalCovariance.ZBConformal (distPullback measurable_distPullback)
open scoped Classical
namespace CriticalFK.P1554
open S10 P211 P736

theorem restrict_twice {U V W : Window} (hWV : W ≤ V) (hVU : V ≤ U) (k : Fld U) :
    restrictField W (restrictField V k) = restrictField W k := by
  apply Lib.N25_2.fld_ext
  intro φ
  rw [Lib.N2_3R.restrictField_apply hWV, Lib.N2_3R.restrictField_apply hVU,
    Lib.N2_3R.restrictField_apply (hWV.trans hVU)]
  apply congrArg k
  apply DFunLike.coe_injective
  rw [P201.ext_coe hVU, P201.ext_coe hWV, P201.ext_coe (hWV.trans hVU)]

theorem mean_congr {V : Window} {A B : Layer} (ht : A.trace = B.trace)
    (hl : ∀ n, CellIndex V A n → A.label n = B.label n) (z : ℂ) :
    layerMean V A z = layerMean V B z := by
  rw [← P201.nrm_mean z (A := A), ← P201.nrm_mean z (A := B), P201.nrm_eq ht hl]

section
variable {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
  {V W : Window} (hWU : W ≤ U) (hm : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V)
include P hWU hm

/-- The chart restricts to the subwindows. -/
theorem conf_g {V' : Window} (hV' : ∀ z, z ∈ V' ↔ z ∈ V ∧ z ∈ P201.pn D q) :
    IsConformalBijection g (W : Set ℂ) (V' : Set ℂ) := by
  refine ⟨P.hg.1.mono hWU, fun w hw => (hV' _).2 ⟨(hm w (hWU hw)).1 hw, P.hg.2.mapsTo (hWU hw)⟩,
    P.hg.2.injOn.mono hWU, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := (hV' z).1 hz
  exact ⟨f z, (hm _ (P.hf.2.mapsTo h2)).2 (by rw [P.gf z h2]; exact h1), P.gf z h2⟩

theorem conf_f {V' : Window} (hV' : ∀ z, z ∈ V' ↔ z ∈ V ∧ z ∈ P201.pn D q) :
    IsConformalBijection f (V' : Set ℂ) (W : Set ℂ) := by
  have hs : (V' : Set ℂ) ⊆ P201.pn D q := fun z hz => ((hV' z).1 hz).2
  refine ⟨P.hf.1.mono hs, fun z hz => ?_, P.hf.2.injOn.mono hs, fun w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := (hV' z).1 hz
    exact (hm _ (P.hf.2.mapsTo h2)).2 (by rw [P.gf z h2]; exact h1)
  · exact ⟨g w, (conf_g P hWU hm hV').2.mapsTo hw, P.fg w (hWU hw)⟩

/-- Closures correspond at the points of the ambient chart. -/
theorem closure_iff {w : ℂ} (hw : w ∈ U) : w ∈ closure (points W) ↔ g w ∈ closure (points V) := by
  constructor
  · intro h
    have hc : ContinuousAt g w := P.hg.1.continuousOn.continuousAt (U.isOpen.mem_nhds hw)
    exact closure_mono (image_subset_iff.2 fun u hu => (hm u (hWU hu)).1 hu)
      (mem_closure_image hc h)
  · intro h
    refine mem_closure_iff.2 fun O hO hwO => ?_
    have ho : IsOpen ((P201.pn D q : Set ℂ) ∩ f ⁻¹' O) :=
      P.hf.1.continuousOn.isOpen_inter_preimage (P201.pn D q).isOpen hO
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 h _ ho
      ⟨P.hg.2.mapsTo hw, by rw [mem_preimage, P.fg w hw]; exact hwO⟩
    exact ⟨f z, h2, (hm _ (P.hf.2.mapsTo h1)).2 (by rw [P.gf z h1]; exact h3)⟩

/-- A match inside the subwindow extends to the ambient chart. -/
theorem match_ext {A B : Layer} (hA : P221.TraceBounds V A) (hB : P221.TraceBounds W B)
    (h : ∀ w ∈ points W, w ∈ B.trace ↔ g w ∈ A.trace) : LayerMatch U g A B := by
  intro w hw
  by_cases h0 : w ∈ points W
  · exact h w h0
  have h1 : g w ∉ points V := fun h' => h0 ((hm w hw).2 h')
  have h2 := closure_iff P hWU hm hw
  constructor
  · intro h3
    refine hA.frontier ?_
    rw [show frontier (points V) = closure (points V) \ points V from V.isOpen.frontier_eq]
    exact ⟨h2.1 (hB.closure h3), h1⟩
  · intro h3
    refine hB.frontier ?_
    rw [show frontier (points W) = closure (points W) \ points W from W.isOpen.frontier_eq]
    exact ⟨h2.2 (hA.closure h3), h0⟩

end

/-- From a transported law and an almost sure match inside to the whole statement. -/
theorem finish {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
    {V W : Window} (hWU : W ≤ U) (hm : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V)
    (hV : IsDirichletDomain V) (hW : IsDirichletDomain W)
    {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b)
    {T : Fld V → Fld W} (hT : Measurable T)
    (hl : (gffLaw V (fun _ => c)).map T = gffLaw W (fun _ => c))
    (h : ∀ᵐ k ∂gffLaw V (fun _ => c), ∀ w ∈ points W,
      (w ∈ (twoValued W c a b (T k)).trace ↔ g w ∈ (twoValued V c a b k).trace) ∧
      layerMean W (twoValued W c a b (T k)) w = layerMean V (twoValued V c a b k) (g w)) :
    ∀ᵐ k ∂gffLaw V (fun _ => c),
      LayerMatch U g (twoValued V c a b k) (twoValued W c a b (T k)) ∧
      ∀ w ∈ points W, layerMean W (twoValued W c a b (T k)) w =
        layerMean V (twoValued V c a b k) (g w) := by
  have h1 := P221.traceBounds_ae (P201.U6_1a_new.1.1 V hV c a b ha hb hab)
  have h2 := P221.traceBounds_ae (P201.U6_1a_new.1.1 W hW c a b ha hb hab)
  rw [← hl] at h2
  filter_upwards [h, h1, ae_of_ae_map hT.aemeasurable h2] with k hk k1 k2
  exact ⟨match_ext P hWU hm k1 k2 fun w hw => (hk w hw).1, fun w hw => (hk w hw).2⟩

/-- The puncture lies in the subwindow: the restricted chart is a puncture chart. -/
theorem sub_punct {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
    {V W : Window} (hVD : V ≤ D) (hWU : W ≤ U) (hV : IsDirichletDomain V)
    (hW : IsDirichletDomain W) (hq : q ∈ V)
    (hm : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V) : P201.Punct V W q f g := by
  have hV' : ∀ z, z ∈ P201.pn V q ↔ z ∈ V ∧ z ∈ P201.pn D q := fun z =>
    ⟨fun h => ⟨h.1, hVD h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hcb : IsBounded (points W)ᶜ := by
    rw [isBounded_def, compl_compl]
    have hU : (U : Set ℂ) ∈ cobounded ℂ := by
      have := isBounded_def.1 P.ub
      rwa [compl_compl] at this
    filter_upwards [hU, P.inf'.eventually (V.isOpen.mem_nhds hq)] with w h1 h2 using (hm w h1).2 h2
  have hex : ∃ F, IsUniformization F disc (onSphere W ∪ {pole}) := by
    refine hW.resolve_left fun h => ?_
    have := h.2.union hcb
    rw [union_compl_self] at this
    exact NormedSpace.unbounded_univ ℝ ℂ this
  obtain ⟨un, ⟨ub, uc⟩, -⟩ := P201.dirichlet_iff2.1 hex
  exact ⟨P201.bounded_disk hV (P.bD.subset hVD), hq, P.qr, conf_f P hWU hm hV', conf_g P hWU hm hV',
    fun z hz => P.gf z ((hV' z).1 hz).2, fun w hw => P.fg w (hWU hw), P.inf, P.inf', ub, uc, un⟩

/-- **The puncture inside.** -/
theorem case_in {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
    {V W : Window} (hVD : V ≤ D) (hWU : W ≤ U) (hV : IsDirichletDomain V)
    (hW : IsDirichletDomain W) (hq : q ∈ V)
    (hm : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V)
    {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∃ T : Fld V → Fld W, Measurable T ∧
      (gffLaw V (fun _ => c)).map T = gffLaw W (fun _ => c) ∧
      (∀ k : Fld D, restrictField W (P201.rf P k) = T (restrictField V k)) ∧
      ∀ᵐ k ∂gffLaw V (fun _ => c),
        LayerMatch U g (twoValued V c a b k) (twoValued W c a b (T k)) ∧
        ∀ w ∈ points W, layerMean W (twoValued W c a b (T k)) w =
          layerMean V (twoValued V c a b k) (g w) := by
  have Q := sub_punct P hVD hWU hV hW hq hm
  have hl := P201.rf_law Q hW c
  refine ⟨P201.rf Q, P201.meas_rf Q, hl, fun k => ?_,
    finish P hWU hm hV hW ha hb hab (P201.meas_rf Q) hl ?_⟩
  · have hn : P201.pn V q ≤ P201.pn D q := fun z hz => ⟨hVD hz.1, hz.2⟩
    unfold P201.rf
    rw [P38.restrict_distPullback P.hg Q.hg hWU hn, restrict_twice hn (P201.pn_le D q),
      restrict_twice (P201.pn_le V q) hVD]
  · have hF := P201.U6_1a_new.1.1 V hV c a b ha hb hab
    have h1 := P201.coup_toU Q hW hF.2 (P201.point_null Q.dir ha hb hF.2 hq)
    have hu := (P201.U6_1a_new.2.1 W hW c a b ha hb hab).2 _ h1
    have hu1 := ae_of_ae_map (((P201.meas_rf Q).comp measurable_fst).prodMk
      ((P201.meas_tr Q.toU).comp measurable_snd)).aemeasurable hu
    have hu2 := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hu1
    filter_upwards [hu2] with k hk w hw
    change (P201.tr V W (P201.pn V q) W f g (twoValued V c a b k)).trace =
      (twoValued W c a b (P201.rf Q k)).trace ∧ ∀ n, _ → _ = _ at hk
    exact ⟨by rw [← hk.1]; exact P201.tr_mem Q.toU hw,
      (mean_congr hk.1 hk.2 w).symm.trans (P201.tr_mean Q.toU hw)⟩

/-- **The puncture outside the closure.** -/
theorem case_out {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : P201.Punct D U q f g)
    {V W : Window} (hVD : V ≤ D) (hWU : W ≤ U) (hV : IsDirichletDomain V)
    (hW : IsDirichletDomain W) (hq : q ∉ closure (points V))
    (hm : ∀ w ∈ points U, w ∈ points W ↔ g w ∈ points V)
    {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∃ T : Fld V → Fld W, Measurable T ∧
      (gffLaw V (fun _ => c)).map T = gffLaw W (fun _ => c) ∧
      (∀ k : Fld D, restrictField W (P201.rf P k) = T (restrictField V k)) ∧
      ∀ᵐ k ∂gffLaw V (fun _ => c),
        LayerMatch U g (twoValued V c a b k) (twoValued W c a b (T k)) ∧
        ∀ w ∈ points W, layerMean W (twoValued W c a b (T k)) w =
          layerMean V (twoValued V c a b k) (g w) := by
  have hn : V ≤ P201.pn D q := fun z hz => ⟨hVD hz, fun e => hq (subset_closure (e ▸ hz))⟩
  have hg := conf_g P hWU hm (V' := V) fun z => ⟨fun h => ⟨h, hn h⟩, fun h => h.1⟩
  have hWb : IsBounded (points W) := by
    rw [isBounded_def]
    filter_upwards [P.inf'.eventually (isClosed_closure.isOpen_compl.mem_nhds hq)] with w h1 h2
    exact h1 (subset_closure ((hm w (hWU h2)).1 h2))
  have hVd := P201.bounded_disk hV (P.bD.subset hVD)
  have hWd := P201.bounded_disk hW hWb
  have hl := P38.gff_map_distPullback_const (P202.admissible_of_dirichlet hW)
    (P202.admissible_of_dirichlet hV) hg c
  refine ⟨distPullback hg, measurable_distPullback hg, hl, fun k => ?_,
    finish P hWU hm hV hW ha hb hab (measurable_distPullback hg) hl ?_⟩
  · unfold P201.rf
    rw [P38.restrict_distPullback P.hg hg hWU hn, restrict_twice hn (P201.pn_le D q)]
  · filter_upwards [P38.s43_twoValued_conformal_plane P201.U6_1a_new hWd hVd hg c a b ha hb hab]
      with k hk w hw
    exact ⟨by rw [hk.1]; exact P38.conformalPullLayer_mem_trace hg _ hw,
      (mean_congr hk.1.symm (fun n hn => (hk.2 n hn).symm) w).symm.trans
        (P38.conformalPullLayer_mean hg _ hw)⟩

theorem Gap1_of : CriticalFK.P736.Gap1 := by
  intro D U q f g P V W hVD hWU hV hW hqf hm c a b ha hb hab
  by_cases hq : q ∈ V
  · exact case_in P hVD hWU hV hW hq hm ha hb hab
  · refine case_out P hVD hWU hV hW (fun h => hqf ?_) hm ha hb hab
    rw [show frontier (points V) = closure (points V) \ points V from V.isOpen.frontier_eq]
    exact ⟨h, hq⟩

end CriticalFK.P1554
