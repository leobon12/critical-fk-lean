import CriticalFK.P38RecursiveLaw
import CriticalFK.P201Core
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N29_7TerminalLimit

/-! P1128: the scalar law of a fresh field in an addressed cell. The integral
identity itself is carried through the recursion of the nesting tree. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical
namespace CriticalFK.P1128
open S10 P38

/-- The difference of the two characters at one state. -/
def gap {U : Window} (φ : Test U) (p : Window × ℝ) (h : Fld U) : ℂ :=
  cis (h φ) - charGaussian (p.2 * ∫ z, φ z) (greenCov (points p.1) φ φ)

def nodeGap (U : Window) (s : List ℕ) (E : Set (Window × ℝ)) (φ : Test U)
    (c : ℝ) (h : Fld U) : ℂ :=
  if ActiveNode U c h s ∧ nodeState U c h s ∈ E ∧
      tsupport φ ⊆ points (nodeState U c h s).1
    then gap φ (nodeState U c h s) h else 0

/-- The start of the subtree in the cell `i` of the layer `x.1`. -/
def start (U : Window) (i : ℕ) (x : Layer × Fld U) : Window × ℝ × Fld U :=
  (cell U x.1 i, x.1.label i, x.2)

def jointGap (U : Window) (s : List ℕ) (i : ℕ) (E : Set (Window × ℝ)) (φ : Test U)
    (x : Layer × Fld U) : ℂ :=
  if CellIndex U x.1 i ∧ AmbientActive U (start U i x) s ∧
      ambientState U (start U i x) s ∈ E ∧
      tsupport φ ⊆ points (ambientState U (start U i x) s).1
    then gap φ (ambientState U (start U i x) s) x.2 else 0

theorem jointGap_graph (U : Window) (s : List ℕ) (i : ℕ) (E : Set (Window × ℝ))
    (φ : Test U) (c : ℝ) (h : Fld U) :
    jointGap U s i E φ (rootLayer U c h, h) = nodeGap U (s ++ [i]) E φ c h := by
  have hle : (start U i (rootLayer U c h, h)).1 ≤ U := P202.cell_le' _ _ _
  have hs : ambientState U (start U i (rootLayer U c h, h)) s = nodeState U c h (s ++ [i]) := by
    rw [ambientState_spec hle, nodeState_append, nodeState_singleton]
    rfl
  have ha : (CellIndex U (rootLayer U c h) i ∧
      AmbientActive U (start U i (rootLayer U c h, h)) s) ↔ ActiveNode U c h (s ++ [i]) := by
    rw [ambientActive_spec hle, activeNode_append, activeNode_singleton, nodeState_singleton]
    rfl
  unfold jointGap nodeGap
  rw [hs]
  exact if_congr (by rw [← and_assoc]; exact and_congr_left' ha) rfl rfl

theorem jointGap_fibre {U : Window} (s : List ℕ) (i : ℕ) (E : Set (Window × ℝ))
    (φ : Test U) (A : Layer) (k : Fld U) (hi : CellIndex U A i)
    (hφ : tsupport φ ⊆ points (cell U A i)) :
    jointGap U s i E φ (A, k) =
      nodeGap (cell U A i) s E (asTest (cell U A i) φ) (A.label i)
        (restrictField (cell U A i) k) := by
  have hle : (start U i (A, k)).1 ≤ U := P202.cell_le' _ _ _
  have he : (asTest (cell U A i) φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ hφ
  have hb : asTest U (asTest (cell U A i) φ : ℂ → ℝ) = φ := by
    rw [he]; exact Lib.N2_3.asTest_self φ
  have hr : restrictField (cell U A i) k (asTest (cell U A i) φ) = k φ := by
    rw [Lib.N2_3R.restrictField_apply (P202.cell_le' U A i), hb]
  have hs : ambientState U (start U i (A, k)) s = nodeState (cell U A i) (A.label i)
      (restrictField (cell U A i) k) s := ambientState_spec hle s
  have ha : AmbientActive U (start U i (A, k)) s ↔ ActiveNode (cell U A i) (A.label i)
      (restrictField (cell U A i) k) s := ambientActive_spec hle s
  unfold jointGap nodeGap gap
  rw [hs, he, hr]
  exact if_congr ⟨fun h => ⟨ha.1 h.2.1, h.2.2⟩, fun h => ⟨hi, ha.2 h.1, h.2⟩⟩ rfl rfl

theorem jointGap_zero {U : Window} (s : List ℕ) (i : ℕ) (E : Set (Window × ℝ))
    (φ : Test U) (A : Layer) (k : Fld U)
    (hn : ¬ (CellIndex U A i ∧ tsupport φ ⊆ points (cell U A i))) :
    jointGap U s i E φ (A, k) = 0 := by
  refine ite_eq_right fun hh => hn ⟨hh.1, hh.2.2.2.trans ?_⟩
  exact ambientState_le U (start U i (A, k)) s

theorem continuous_charGaussian : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
  unfold charGaussian; fun_prop

theorem indicator_ite {X : Type*} (S : Set X) (f : X → ℂ) (x : X) {p : Prop} [Decidable p]
    (hp : x ∈ S ↔ p) : S.indicator f x = if p then f x else 0 := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ite_eq_left (hp.1 hx)]
  · rw [indicator_of_notMem hx, ite_eq_right fun h => hx (hp.2 h)]

theorem measurableSet_support {U : Window} (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    MeasurableSet {W : Window | tsupport φ ⊆ points W} := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hU.subset φ.tsupport_subset)
  convert (Lib.N25_1.measurableSet_compact_diff_nonempty hK).compl using 1
  ext W
  simp only [mem_ofPred_eq, mem_compl_iff, not_nonempty_iff_eq_empty, sdiff_eq_empty]

/-- Composition with a measurable state inside the ambient window. -/
theorem aestronglyMeasurable_gap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {U : Window} (φ : Test U) {S : X → Window × ℝ} {H : X → Fld U}
    (hS : Measurable S) (hH : Measurable H) (hle : ∀ᵐ x ∂μ, (S x).1 ≤ U) :
    AEStronglyMeasurable (fun x => gap φ (S x) (H x)) μ := by
  have hw : ∀ᵐ W ∂μ.map (fun x => (S x).1), W ≤ U :=
    (ae_map_iff hS.fst.aemeasurable (Lib.N25_1.measurableSet_le_window U)).2 hle
  have hv := (Lib.N25_1.aemeasurable_greenCov_window hw φ).comp_measurable hS.fst
  have h1 : Measurable fun x => cis (H x φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp hH)
  exact (h1.aemeasurable.sub (continuous_charGaussian.measurable.comp_aemeasurable
    ((hS.snd.mul_const _).aemeasurable.prodMk hv))).aestronglyMeasurable

theorem norm_gap_le {U : Window} (hU : ZBAdmissible U) (φ : Test U) {p : Window × ℝ}
    (hp : p.1 ≤ U) (h : Fld U) : ‖gap φ p h‖ ≤ 2 := by
  have h1 : ‖cis (h φ)‖ ≤ 1 := (Lib.N27_1Fin.norm_cis_one _).le
  have h2 := P202.norm_charGaussian_le (p.2 * ∫ z, φ z)
    (Lib.N26_1Fin.greenCov_nonneg hU hp φ)
  exact (norm_sub_le _ _).trans (by linarith)

theorem measurable_start (U : Window) (i : ℕ) : Measurable (start U i) :=
  ((P202.measurable_cell i).comp (measurable_const.prodMk measurable_fst)).prodMk
    (((P202.measurable_label_apply i).comp measurable_fst).prodMk measurable_snd)

theorem aestronglyMeasurable_jointGap (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (s : List ℕ) (i : ℕ)
    {E : Set (Window × ℝ)} (hE : MeasurableSet E) (φ : Test U)
    (μ : Measure (Layer × Fld U)) :
    AEStronglyMeasurable (jointGap U s i E φ) μ := by
  have hs := (measurable_ambientState hF U s).comp (measurable_start U i)
  have hc : MeasurableSet {x : Layer × Fld U | CellIndex U x.1 i} :=
    (measurable_const.prodMk measurable_fst) (P202.measurableSet_cellIndex i)
  have hm := hc.inter ((measurable_start U i (measurableSet_ambientActive hF U s)).inter
    ((hs hE).inter (hs.fst (measurableSet_support hU φ))))
  exact (AEStronglyMeasurable.indicator (aestronglyMeasurable_gap μ φ hs measurable_snd
    (ae_of_all _ fun x => (ambientState_le U _ s).trans (P202.cell_le' _ _ _))) hm).congr
      (ae_of_all _ fun x => indicator_ite _ _ _ Iff.rfl)

theorem norm_jointGap_le {U : Window} (hU : ZBAdmissible U) (s : List ℕ) (i : ℕ)
    (E : Set (Window × ℝ)) (φ : Test U) (x : Layer × Fld U) :
    ‖jointGap U s i E φ x‖ ≤ 2 := by
  unfold jointGap
  split_ifs
  · exact norm_gap_le hU φ ((ambientState_le U _ s).trans (P202.cell_le' _ _ _)) _
  · simp

theorem aestronglyMeasurable_nodeGap (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (s : List ℕ)
    {E : Set (Window × ℝ)} (hE : MeasurableSet E) (φ : Test U) (c : ℝ)
    (μ : Measure (Fld U)) :
    AEStronglyMeasurable (nodeGap U s E φ c) μ := by
  have hp : Measurable (fun h : Fld U => (c, h)) := measurable_const.prodMk measurable_id
  have hs := (measurable_nodeState hF U s).comp hp
  have hm := (hp (measurableSet_activeNode hF U s)).inter
    ((hs hE).inter (hs.fst (measurableSet_support hU φ)))
  exact (AEStronglyMeasurable.indicator (aestronglyMeasurable_gap μ φ hs measurable_id
    (ae_of_all _ fun h => node_domain_subset_root U c h s)) hm).congr
      (ae_of_all _ fun h => indicator_ite _ _ _ Iff.rfl)

/-- **The scalar law in an addressed cell** of a fresh field. -/
theorem integral_nodeGap (hF : TwoValuedFamilySpec twoValuedFamily)
    {E : Set (Window × ℝ)} (hE : MeasurableSet E) (s : List ℕ) :
    ∀ U : Window, P25.BoundedDisk U → ∀ (c : ℝ) (φ : Test U),
      ∫ h, nodeGap U s E φ c h ∂gffLaw U (fun _ => c) = 0 := by
  induction s using List.reverseRecOn with
  | nil =>
    intro U hU c φ
    have hUa := P202.admissible_of_dirichlet (Or.inl hU)
    have := P201.gff_prob hU.2 c
    by_cases hc : (U, c) ∈ E
    · have he : nodeGap U [] E φ c = fun h => cis (h φ) -
          charGaussian (c * ∫ z, φ z) (greenCov (points U) φ φ) := by
        funext h
        exact ite_eq_left ⟨trivial, hc, φ.tsupport_subset⟩
      have hi : Integrable (fun h : Fld U => cis (h φ)) (gffLaw U (fun _ => c)) :=
        Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp
          (measurable_distOn_apply φ)).aestronglyMeasurable 1
          (ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le)
      rw [he, integral_sub hi (integrable_const _), P202.gff_char_const hUa c φ]
      simp
    · have he : nodeGap U [] E φ c = fun _ => 0 := by
        funext h
        exact ite_eq_right fun hh => hc hh.2.1
      rw [he, integral_zero]
  | append_singleton s i ih =>
    intro U hU c φ
    have hUa := P202.admissible_of_dirichlet (Or.inl hU)
    let P := (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))
    have hP := (rootLayer_map hF hU c).2
    have : IsProbabilityMeasure P := hP.1
    have hm := measurable_rootLayer hF U c
    have hsw : P.map Prod.swap =
        (gffLaw U (fun _ => c)).map (fun h => (rootLayer U c h, h)) :=
      Measure.map_map measurable_swap (measurable_id.prodMk hm)
    have hint : Integrable (jointGap U s i E φ) ((P.map Prod.snd) ⊗ₘ P202.fibre U P) := by
      have : IsProbabilityMeasure (P.map Prod.snd) :=
        (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
      exact Integrable.of_bound (aestronglyMeasurable_jointGap hF hU.2 s i hE φ _) 2
        (ae_of_all _ (norm_jointGap_le hUa s i E φ))
    have hfib : ∀ᵐ x ∂P, ∫ k, jointGap U s i E φ (x.2, k) ∂P202.fibre U P x.2 = 0 := by
      filter_upwards [hP.2.2.1, P202.fibre_cell hUa hP] with x hx hcell
      by_cases hi : CellIndex U x.2 i ∧ tsupport φ ⊆ points (cell U x.2 i)
      · have hV := boundedDisk_cell hU hx.1 hx.2.2.1 hi.1
        have hh := ih (cell U x.2 i) hV (x.2.label i) (asTest (cell U x.2 i) φ)
        rw [← hcell i hi.1, integral_map
          (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i)).aemeasurable
          (aestronglyMeasurable_nodeGap hF hV.2 s hE _ _ _)] at hh
        rw [← hh]
        exact integral_congr_ae (ae_of_all _ fun k => jointGap_fibre s i E φ x.2 k hi.1 hi.2)
      · rw [integral_congr_ae (ae_of_all _ fun k => jointGap_zero s i E φ x.2 k hi),
          integral_zero]
    have hfin : ∫ x, jointGap U s i E φ x ∂((P.map Prod.snd) ⊗ₘ P202.fibre U P) = 0 := by
      have hk : AEStronglyMeasurable
          (fun A : Layer => ∫ k, jointGap U s i E φ (A, k) ∂P202.fibre U P A)
          (P.map Prod.snd) := hint.1.integral_kernel_compProd
      rw [Measure.integral_compProd hint, integral_map measurable_snd.aemeasurable hk,
        integral_congr_ae hfib, integral_zero]
    have hg : Measurable (fun h : Fld U => (rootLayer U c h, h)) := hm.prodMk measurable_id
    rw [P202.fibre_joint, hsw, integral_map hg.aemeasurable
      (aestronglyMeasurable_jointGap hF hU.2 s i hE φ _)] at hfin
    rw [← hfin]
    exact integral_congr_ae (ae_of_all _ fun h => (jointGap_graph U s i E φ c h).symm)

end CriticalFK.P1128
