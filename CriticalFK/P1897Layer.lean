import CriticalFK.P212Invariance
import CriticalFK.P227FanLayer
import CriticalFK.P227ChartLayer
import CriticalFK.P227NodesAll
import CriticalFK.P211Shift
import CriticalFK.P348Pair

/-! P1897: half layers and similarities. The half layer of the field moved by `w ↦ z + a w` and raised by k gaps is the moved
half layer with the labels raised by k gaps (from the uniqueness clause). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal Classical
namespace CriticalFK.P1897
open S10 P212

variable {z a : ℂ}

/-- The similarity. -/
def af (z a : ℂ) (w : ℂ) : ℂ := z + a * w

theorem af_cont (z a : ℂ) : Continuous (af z a) := by unfold af; fun_prop

/-- The similarity as a homeomorphism. -/
def afH (z : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft z)

theorem afH_apply (z : ℂ) (ha : a ≠ 0) (w : ℂ) : afH z ha w = af z a w := rfl

/-- The preimage of a window. -/
def bk (z a : ℂ) (D : Window) : Window := ⟨af z a ⁻¹' points D, D.isOpen.preimage (af_cont z a)⟩

theorem mem_bk {D : Window} {w : ℂ} : w ∈ points (bk z a D) ↔ af z a w ∈ points D := Iff.rfl

theorem bk_mono {D E : Window} (h : D ≤ E) : bk z a D ≤ bk z a E := fun _ hw => h hw

theorem bk_bij (z : ℂ) (ha : a ≠ 0) (D : Window) :
    IsConformalBijection (af z a) (bk z a D : Set ℂ) (D : Set ℂ) := by
  refine ⟨by unfold af; fun_prop, fun _ h => h, (afH z ha).injective.injOn, fun w hw => ?_⟩
  obtain ⟨u, rfl⟩ := (afH z ha).surjective w
  exact ⟨u, hw, rfl⟩

theorem bk_conf (z : ℂ) (ha : a ≠ 0) (D : Window) : MoT.Conf (af z a) (bk z a D) D := P227.bij_conf (bk_bij z ha D)

theorem pre_eq (z : ℂ) (ha : a ≠ 0) (S : Set ℂ) : af z a ⁻¹' S = (afH z ha).symm '' S :=
  ((afH z ha).symm.image_eq_preimage_symm S).symm

theorem conn_iff (z : ℂ) (ha : a ≠ 0) {S : Set ℂ} (h : IsConnected S) : IsConnected (af z a ⁻¹' S) := by
  rw [pre_eq z ha]; exact h.image _ (afH z ha).symm.continuous.continuousOn

theorem bdd_pre (z : ℂ) (ha : a ≠ 0) {S : Set ℂ} (h : Bornology.IsBounded S) : Bornology.IsBounded (af z a ⁻¹' S) := by
  have h1 := (h.isCompact_closure.image (afH z ha).symm.continuous).isBounded
  rw [pre_eq z ha]; exact h1.subset (image_mono subset_closure)

theorem bk_dirichlet (z : ℂ) (ha : a ≠ 0) {D : Window} (h : IsDirichletDomain D) : IsDirichletDomain (bk z a D) := by
  rcases h with h | h
  · obtain ⟨h1, h2, h3⟩ := P201.dirichlet_iff1.1 h
    exact Or.inl (P201.dirichlet_iff1.2 ⟨conn_iff z ha h1, bdd_pre z ha h2, conn_iff z ha h3⟩)
  · obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := P201.dirichlet_iff2.1 h
    refine Or.inr (P201.dirichlet_iff2.2 ⟨conn_iff z ha h1, ⟨bdd_pre z ha h2, conn_iff z ha h3⟩, ?_⟩)
    have h5 := h4.image (afH z ha).symm.injective
    rwa [← pre_eq z ha] at h5

/-- The moved layer. -/
def bkL (z a : ℂ) (D : Window) (A : Layer) : Layer :=
  ⟨⟨af z a ⁻¹' A.trace, A.closed.isClosed.preimage (af_cont z a)⟩, fun n => layerMean D A (af z a (rationalPoint n))⟩

theorem mem_bkL {D : Window} {A : Layer} {w : ℂ} : w ∈ (bkL z a D A).trace ↔ af z a w ∈ A.trace := Iff.rfl

theorem bk_off (D : Window) (A : Layer) : points (bk z a D) \ (bkL z a D A).trace = af z a ⁻¹' (points D \ A.trace) := rfl

theorem cell_bk (ha : a ≠ 0) {D : Window} {A : Layer} {n : ℕ} (hn : CellIndex (bk z a D) (bkL z a D A) n) :
    ∃ j, CellIndex D A j ∧ cell (bk z a D) (bkL z a D A) n = bk z a (cell D A j) ∧ (bkL z a D A).label n = A.label j := by
  have h1 : af z a (rationalPoint n) ∈ points D \ A.trace := hn.1
  obtain ⟨j, hj⟩ := P202.exists_cell (V := D) (A := A) h1
  have hi := P202.index_of_mem hj
  refine ⟨j, hi, TopologicalSpace.Opens.ext ?_, P202.layerMean_of_mem hj⟩
  show points (cell (bk z a D) (bkL z a D A) n) = af z a ⁻¹' points (cell D A j)
  have hj' := hj
  rw [P202.points_cell hi] at hj'
  rw [P202.points_cell hn, P202.points_cell hi, connectedComponentIn_eq hj', bk_off, pre_eq z ha, pre_eq z ha,
    Homeomorph.image_connectedComponentIn _ h1]
  congr 1
  exact ((afH z ha).symm_apply_apply _).symm

theorem mean_bk (ha : a ≠ 0) {D : Window} {A : Layer} {w : ℂ} (hw : w ∈ points (bk z a D)) :
    layerMean (bk z a D) (bkL z a D A) w = layerMean D A (af z a w) := by
  by_cases h : af z a w ∈ A.trace
  · rw [P223.mean_zero h, P223.mean_zero (mem_bkL.2 h)]
  · obtain ⟨n, hn⟩ := P202.exists_cell (V := bk z a D) (A := bkL z a D A) ⟨hw, fun h' => h h'⟩
    obtain ⟨j, hj, e1, e2⟩ := cell_bk ha (P202.index_of_mem hn)
    have h2 : af z a w ∈ points (cell D A j) := by rw [e1] at hn; exact hn
    rw [P202.layerMean_of_mem hn, P202.layerMean_of_mem h2, e2]

theorem lawC_bk (ha : a ≠ 0) {D : Window} {A : Layer} (φ : Test (bk z a D)) :
    lawC D (confPushTest (bk_bij z ha D) φ) A = lawC (bk z a D) φ (bkL z a D A) := by
  have h1 := integral_mul_confPushTest (bk_bij z ha D) φ (layerMean D A)
  have him : af z a '' (points (bk z a D) \ (bkL z a D A).trace) = points D \ A.trace := by
    rw [bk_off]; exact image_preimage_eq _ (afH z ha).surjective
  have h2 := Lib.N4_1.greenCov_subdomain_transport (bk_bij z ha D) (D := points (bk z a D) \ (bkL z a D A).trace)
    (E := points D \ A.trace) sdiff_subset (P202.off_open _ _) (P202.off_open _ _) him φ φ
  unfold lawC
  rw [h1, h2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ points (bk z a D)
  · show layerMean D A (af z a x) * φ x = _ * φ x
    rw [mean_bk ha hx]
  · show _ * φ x = _ * φ x
    rw [test_zero φ hx, mul_zero, mul_zero]

theorem good_bk (ha : a ≠ 0) {D : Window} {m b c : ℝ} {A : Layer} (h : GoodL D m b c A) :
    GoodL (bk z a D) m b c (bkL z a D A) := by
  have e0 : af z a = afH z ha := rfl
  refine ⟨P212.valid_of ?_ ?_, ?_, ?_, fun n hn => ?_⟩
  · show frontier (af z a ⁻¹' points D) ⊆ af z a ⁻¹' A.trace
    rw [e0, ← (afH z ha).preimage_frontier]; exact preimage_mono h.1.1
  · show af z a ⁻¹' A.trace ⊆ closure (af z a ⁻¹' points D)
    rw [e0, ← (afH z ha).preimage_closure]; exact preimage_mono h.1.2.1
  · show volume (af z a ⁻¹' (A.trace ∩ points D)) = 0
    rw [pre_eq z ha]
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h.2.1
    have : ((afH z ha).symm : ℂ → ℂ) = fun w => a⁻¹ * (-z + w) := rfl
    rw [this]
    have hd : Differentiable ℂ fun w : ℂ => a⁻¹ * (-z + w) := by fun_prop
    exact (hd.restrictScalars ℝ).differentiableOn
  · show IsConnected (af z a ⁻¹' (A.trace ∪ (points D)ᶜ))
    exact conn_iff z ha h.2.2.1
  · obtain ⟨j, hj, -, hl⟩ := cell_bk ha hn
    rw [hl]; exact h.2.2.2 j hj

theorem measurable_bkL (z a : ℂ) (D : Window) : Measurable (bkL z a D) := by
  refine measurable_layer_of (fun O hO => ?_) fun n => ?_
  · by_cases ha : a = 0
    · have e : {A : Layer | ((bkL z a D A).trace ∩ O).Nonempty} = if O.Nonempty then {A : Layer | z ∈ A.trace} else ∅ := by
        have e1 : ∀ w, af z a w = z := fun w => by unfold af; rw [ha, zero_mul, add_zero]
        ext A
        split_ifs with h
        · exact ⟨fun ⟨w, h1, _⟩ => by have := mem_bkL.1 h1; rwa [e1] at this, fun h1 => h.elim fun w hw => ⟨w, mem_bkL.2 (by rw [e1]; exact h1), hw⟩⟩
        · exact ⟨fun ⟨w, _, h1⟩ => (h ⟨w, h1⟩).elim, fun h => h.elim⟩
      rw [e]
      split_ifs
      · have := P202.measurable_layer_hit_closedBall z 0
        simp only [closedBall_zero] at this
        convert this using 1
        ext A; simp
      · exact MeasurableSet.empty
    · have e : {A : Layer | ((bkL z a D A).trace ∩ O).Nonempty} = {A : Layer | (A.trace ∩ afH z ha '' O).Nonempty} := by
        ext A
        exact ⟨fun ⟨w, h1, h2⟩ => ⟨_, h1, w, h2, rfl⟩, by rintro ⟨_, h1, w, h2, rfl⟩; exact ⟨w, h1, h2⟩⟩
      rw [e]
      exact P202.measurable_layer_hit ((afH z ha).isOpenMap _ hO)
  · have h2 := P202.measurable_layerMean
    generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
    have h : Measurable fun A : Layer => (((D, A), af z a (rationalPoint n)) : (Window × Layer) × ℂ) :=
      ((measurable_const (a := D)).prodMk measurable_id).prodMk measurable_const
    have e : (fun A : Layer => (bkL z a D A).label n) = fun A => g ((D, A), af z a (rationalPoint n)) := by
      rw [← hg]; rfl
    rw [e]
    exact h2.comp h

/-- The inverse similarity as a conformal bijection. -/
theorem fw_bij (z : ℂ) (ha : a ≠ 0) (D : Window) :
    IsConformalBijection (af (-z / a) a⁻¹) (D : Set ℂ) (bk z a D : Set ℂ) := by
  have e : ∀ w, af z a (af (-z / a) a⁻¹ w) = w := fun w => by unfold af; field_simp; ring
  have e' : ∀ w, af (-z / a) a⁻¹ (af z a w) = w := fun w => by unfold af; field_simp; ring
  refine ⟨by unfold af; fun_prop, fun w h => ?_, fun u _ v _ h => ?_, fun w hw => ⟨af z a w, hw, e' w⟩⟩
  · show af z a _ ∈ points D
    rw [e]; exact h
  · have := congrArg (af z a) h
    simpa only [e] using this

/-- The image of a two-valued map is a two-valued map. -/
theorem map_bk (z : ℂ) (ha : a ≠ 0) {D : Window} (hD : ZBAdmissible D) (hB : ZBAdmissible (bk z a D)) {m b c : ℝ}
    {F : Fld D → Layer} (hF : TwoValuedMap D m b c F) :
    TwoValuedMap (bk z a D) m b c fun k => bkL z a D (F (pull (fw_bij z ha D) k)) := by
  obtain ⟨h1, hc⟩ := map_spec hF
  have hG : Measurable fun k : Fld (bk z a D) => bkL z a D (F (pull (fw_bij z ha D) k)) :=
    (measurable_bkL z a D).comp (hF.1.comp (measurable_pull _))
  have hinv : ∀ T : Fld D, pull (fw_bij z ha D) (pull (bk_bij z ha D) T) = T :=
    pull_pull (fw_bij z ha D) (bk_bij z ha D) fun w _ => by unfold af; field_simp; ring
  refine map_of hB hG ?_ fun B hBm φ => ?_
  · filter_upwards [ae_pull (fw_bij z ha D) hB h1] with k hk using good_bk ha hk
  · have h := hc _ (measurable_bkL z a D hBm) (confPushTest (bk_bij z ha D) φ)
    have hch : ∀ (q : Fld (bk z a D) → ℂ) (E : Set (Fld (bk z a D))), MeasurableSet E →
        AEStronglyMeasurable q (gffLaw (bk z a D) fun _ => m) → ∫ T in E, q T ∂gffLaw (bk z a D) (fun _ => m) =
          ∫ T in pull (bk_bij z ha D) ⁻¹' E, q (pull (bk_bij z ha D) T) ∂gffLaw D (fun _ => m) :=
      fun q E hE hq => by
        conv_lhs => rw [← pull_law (bk_bij z ha D) hD m]
        exact setIntegral_map hE (by rwa [pull_law (bk_bij z ha D) hD m]) (measurable_pull _).aemeasurable
    have hpre : pull (bk_bij z ha D) ⁻¹' ((fun k => bkL z a D (F (pull (fw_bij z ha D) k))) ⁻¹' B) =
        F ⁻¹' (bkL z a D ⁻¹' B) := by
      ext T
      show bkL z a D (F (pull (fw_bij z ha D) (pull (bk_bij z ha D) T))) ∈ B ↔ _
      rw [hinv]; rfl
    rw [hch _ _ (hG hBm) (meas_char φ).aestronglyMeasurable,
      hch (fun T => lawC (bk z a D) φ (bkL z a D (F (pull (fw_bij z ha D) T)))) _
      (hG hBm) ((aesm_lawC _ φ).comp_measurable hG), hpre]
    simp_rw [hinv]
    refine h.trans (integral_congr_ae (ae_restrict_of_ae (ae_of_all _ fun T => ?_)))
    exact lawC_bk ha φ

/-- The moved field, raised by k gaps. -/
def mvF (z a : ℂ) (D : Window) (k : ℝ) (T : Fld D) : Fld (bk z a D) :=
  shift (MoT.S03F1.comp (bk z a D) (af z a) T) (k * heightGap)

theorem comp_pull (z : ℂ) (ha : a ≠ 0) (D : Window) (T : Fld D) :
    MoT.S03F1.comp (bk z a D) (af z a) T = pull (bk_bij z ha D) T := by
  rw [P227.pull_chg]
  unfold MoT.S03F1.comp MoT.chg
  rw [P227.corr_nil]

/-- The half layer of the moved field is the moved half layer. -/
def Same (z a : ℂ) (k : ℝ) : P227.NP := fun D m T =>
  (halfLayer (bk z a D) (m + k) (mvF z a D k T)).trace = (bkL z a D (halfLayer D m T)).trace ∧
    ∀ n, CellIndex (bk z a D) (bkL z a D (halfLayer D m T)) n →
      (bkL z a D (halfLayer D m T)).label n + k * heightGap = (halfLayer (bk z a D) (m + k) (mvF z a D k T)).label n

theorem same_null (h1 : U6_1a) (z : ℂ) (ha : a ≠ 0) (k : ℝ) : (Same z a k).Null := by
  intro D hD m
  have h0 := P202.heightGap_pos'
  have hB := bk_dirichlet z ha hD
  have aD := P202.admissible_of_dirichlet hD
  have aB := P202.admissible_of_dirichlet hB
  have hF := (h1.2.1 D hD (m * heightGap) heightGap heightGap h0 h0 (by linarith)).1
  have hM := P211.up_map aB (k * heightGap) (map_bk z ha aD aB hF)
  have hu := (h1.2.1 _ hB (m * heightGap + k * heightGap) heightGap heightGap h0 h0 (by linarith)).2 _ hM.2
  have h := ae_of_ae_map (measurable_id.prodMk hM.1).aemeasurable hu
  rw [← P211.gff_up aB, ← pull_law (bk_bij z ha D) aD] at h
  have h2 := ae_of_ae_map (measurable_pull _).aemeasurable (ae_of_ae_map (P211.meas_shift _).aemeasurable h)
  have hinv : ∀ T : Fld D, pull (fw_bij z ha D) (pull (bk_bij z ha D) T) = T :=
    pull_pull (fw_bij z ha D) (bk_bij z ha D) fun w _ => by unfold af; field_simp; ring
  filter_upwards [h2] with T hT
  simp only [id, P211.shift_back, hinv, ← add_mul] at hT
  unfold Same mvF
  rw [comp_pull z ha D T]
  exact ⟨hT.1.symm, hT.2⟩

theorem measurable_bk (z : ℂ) (ha : a ≠ 0) : Measurable (bk z a) := by
  rw [MoT.S05M2.measurable_window_iff]
  intro q r _
  have e : {D : Window | closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (bk z a D)} =
      {D : Window | afH z ha '' closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points D} := by
    ext D; exact (image_subset_iff (f := afH z ha) (t := points D)).symm
  rw [e]
  exact P201.meas_cpt ((isCompact_closedBall _ _).image (afH z ha).continuous)

theorem mvF_rest (z : ℂ) (ha : a ≠ 0) (k : ℝ) {D U : Window} (h : D ≤ U) (T : Fld U) :
    mvF z a D k (restrictField D T) = restrictField (bk z a D) (mvF z a U k T) := by
  unfold mvF
  rw [P02.restrictField_shift_general (bk_mono h), MoT.S03S2.comp_rest (bk_conf z ha D) h,
    P348.rest_comp (bk_conf z ha U) (bk_mono h)]

theorem same_meas (h1 : U6_1a) (z : ℂ) (ha : a ≠ 0) (k : ℝ) : (Same z a k).Meas := by
  intro U
  have hs := P214.famMeas_of h1
  have mle : MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U} := measurable_fst (Lib.N25_1.measurableSet_le_window U)
  let V : Window × ℝ × Fld U → Window := fun y => if y.1 ≤ U then y.1 else ⊥
  have mV : Measurable V := Measurable.ite mle measurable_fst measurable_const
  have hVU : ∀ y, V y ≤ U := fun y => by
    by_cases h : y.1 ≤ U
    · show (if _ then _ else _) ≤ U; rw [ite_eq_left h]; exact h
    · show (if _ then _ else _) ≤ U; rw [ite_eq_right h]; exact bot_le
  have mB : Measurable fun y => bk z a (V y) := (measurable_bk z ha).comp mV
  have mT : Measurable fun y : Window × ℝ × Fld U => mvF z a U k y.2.2 :=
    (P211.meas_shift _).comp ((MoT.S03F1.measurable_comp (bk_conf z ha U)).comp (measurable_snd.comp measurable_snd))
  have m1 := P214.meas_layer hs mB (d := fun y : Window × ℝ × Fld U => y.2.1 + k) (h := fun y => mvF z a U k y.2.2)
    ((measurable_fst.comp measurable_snd).add_const k) mT fun y => bk_mono (hVU y)
  have m0 := P214.meas_layer hs mV (d := fun y : Window × ℝ × Fld U => y.2.1) (h := fun y => y.2.2)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hVU
  have m2 : Measurable fun y : Window × ℝ × Fld U => bkL z a (V y) (halfLayer (V y) y.2.1 (restrictField (V y) y.2.2)) := by
    refine measurable_layer_of (fun O hO => ?_) fun n => ?_
    · exact ((measurable_bkL z a ⊤).comp m0) (P202.measurable_layer_hit hO)
    · have h2 := P202.measurable_layerMean
      generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
      have h := h2.comp ((mV.prodMk m0).prodMk (measurable_const (a := af z a (rationalPoint n))))
      convert h using 1
      rw [← hg]; rfl
  have m3 := P209.meas_trace_eq m1 m2
  have m4 : MeasurableSet {y : Window × ℝ × Fld U | ∀ n,
      CellIndex (bk z a (V y)) (bkL z a (V y) (halfLayer (V y) y.2.1 (restrictField (V y) y.2.2))) n →
        (bkL z a (V y) (halfLayer (V y) y.2.1 (restrictField (V y) y.2.2))).label n + k * heightGap =
          (halfLayer (bk z a (V y)) (y.2.1 + k) (restrictField (bk z a (V y)) (mvF z a U k y.2.2))).label n} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => P212.meas_imp ((mB.prodMk m2) (P202.measurableSet_cellIndex n))
      (measurableSet_eq_fun (((P202.measurable_label_apply n).comp m2).add_const _) ((P202.measurable_label_apply n).comp m1))
  convert mle.inter (m3.inter m4) using 1
  ext y
  by_cases h : y.1 ≤ U
  · have hV : V y = y.1 := ite_eq_left h
    show _ ∧ Same z a k y.1 y.2.1 (restrictField y.1 y.2.2) ↔ y.1 ≤ U ∧ _ ∧ ∀ n, _
    unfold Same
    rw [mvF_rest z ha k h]
    show _ ↔ _ ∧ (halfLayer (bk z a (V y)) _ _).trace = (bkL z a (V y) (halfLayer (V y) _ _)).trace ∧ _
    rw [hV]
  · exact ⟨fun hh => absurd hh.1 h, fun hh => absurd hh.1 h⟩

/-- The two readings of a layer which is the moved layer: the cells correspond, with labels raised by k gaps. -/
theorem same_cells {k : ℝ} (ha : a ≠ 0) {D : Window} {m : ℝ} {T : Fld D} (h : Same z a k D m T) :
    (∀ i, CellIndex (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k T)) i → ∃ j, CellIndex D (halfLayer D m T) j ∧
      cell (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k T)) i = bk z a (cell D (halfLayer D m T) j) ∧
      (halfLayer (bk z a D) (m + k) (mvF z a D k T)).label i = (halfLayer D m T).label j + k * heightGap) ∧
    ∀ j, CellIndex D (halfLayer D m T) j → ∃ i, CellIndex (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k T)) i ∧
      cell (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k T)) i = bk z a (cell D (halfLayer D m T) j) ∧
      (halfLayer (bk z a D) (m + k) (mvF z a D k T)).label i = (halfLayer D m T).label j + k * heightGap := by
  have key : ∀ i, CellIndex (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k T)) i → ∃ j, CellIndex D (halfLayer D m T) j ∧
      cell (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k T)) i = bk z a (cell D (halfLayer D m T) j) ∧
      (halfLayer (bk z a D) (m + k) (mvF z a D k T)).label i = (halfLayer D m T).label j + k * heightGap := fun i hi => by
    have h1 := P223.cell_congr (U := bk z a D) h.1 i
    have h2 := h1.1.1 hi
    obtain ⟨j, j1, j2, j3⟩ := cell_bk ha h2
    exact ⟨j, j1, h1.2.trans j2, by rw [← h.2 i h2, j3]⟩
  refine ⟨key, fun j hj => ?_⟩
  have hr : rationalPoint j ∈ points (cell D (halfLayer D m T) j) := by
    rw [P202.points_cell hj]; exact mem_connectedComponentIn hj.1
  have hw : af z a ((afH z ha).symm (rationalPoint j)) = rationalPoint j := (afH z ha).apply_symm_apply _
  obtain ⟨i, hi⟩ := P202.exists_cell (V := bk z a D) (A := halfLayer (bk z a D) (m + k) (mvF z a D k T))
    (z := (afH z ha).symm (rationalPoint j)) (by
      rw [h.1, bk_off]; show af z a ((afH z ha).symm (rationalPoint j)) ∈ points D \ (halfLayer D m T).trace; rw [hw]; exact hj.1)
  have hi' := P202.index_of_mem hi
  obtain ⟨j', j1, j2, j3⟩ := key i hi'
  rw [j2] at hi
  have hi2 : af z a ((afH z ha).symm (rationalPoint j)) ∈ points (cell D (halfLayer D m T) j') := hi
  rw [hw] at hi2
  obtain rfl := P202.cell_unique hi2 hr
  exact ⟨i, hi', j2, j3⟩

end CriticalFK.P1897
#print axioms CriticalFK.P1897.same_null
#print axioms CriticalFK.P1897.same_meas
#print axioms CriticalFK.P1897.same_cells
