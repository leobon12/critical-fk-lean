import CriticalFK.P166Label
import CriticalFK.P166Countable
import CriticalFK.P202Dirichlet
import CriticalFK.S10Checks
import CriticalFK.S07StatementsContinuations

/-! The family of branches in one field: measurability, and its law read from the source. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08

lemma gff_prob (c : ℝ) : IsProbabilityMeasure (gffLaw dWin (fun _ => c)) :=
  IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
    (P202.admissible_of_dirichlet S10.round_isDirichletDomain)
    ((locallyIntegrable_const _).locallyIntegrableOn _)

lemma signed_prob (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    IsProbabilityMeasure (S07.signedInputLaw z c) := by
  have := K_prob hL (add_pos hz.1 hz.2)
  have := gff_prob c
  have hm : Measurable (Prod.map (mark (z.1 / (z.1 + z.2))) (id : Fld dWin → Fld dWin)) :=
    (P91.measurable_mark _).prodMap measurable_id
  rw [signed_eq]; infer_instance

lemma measurableSet_goodDisk (z : ℝ × ℝ) : MeasurableSet {d : S05.MarkedD | GoodDisk d z} := by
  have e : {d : S05.MarkedD | GoodDisk d z} = {d | S04.CircleLength d.1.1.2.2 (z.1 + z.2)} ∩
      ({d | d.1.2 ∈ S04.boundaryCircle} ∩
        {d | d.2 = S04.boundaryLabel d.1.1.2.2 d.1.2 (z.1 / (z.1 + z.2))}) := by
    ext d; exact ⟨fun h => ⟨h.length, h.source, h.target⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (measurable_fst.fst.snd.snd : Measurable fun d : S05.MarkedD => d.1.1.2.2)
      (P91.measurableSet_circleLength _)
  · exact measurable_fst.snd P91.measurableSet_circle
  · exact measurableSet_eq_fun measurable_snd
      (((P91.measurable_mark (z.1 / (z.1 + z.2))).snd).comp measurable_fst)

lemma good_input (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂S07.signedInputLaw z c, GoodDisk w.1 z := by
  have := K_prob hL (add_pos hz.1 hz.2)
  have := gff_prob c
  have hm : Measurable (Prod.map (mark (z.1 / (z.1 + z.2))) (id : Fld dWin → Fld dWin)) :=
    (P91.measurable_mark _).prodMap measurable_id
  rw [signed_eq]
  refine (ae_map_iff hm.aemeasurable ((measurableSet_goodDisk z).preimage measurable_fst)).2 ?_
  have h1 : ∀ᵐ p ∂((S05.K 2 (z.1 + z.2)).prod (gffLaw dWin fun _ => c)).map Prod.fst,
      GoodDisk (mark (z.1 / (z.1 + z.2)) p) z := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]; exact good_disk hL hz
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-! ### Measurability -/

lemma measurable_state_branch : Measurable fun s : S07.LaunchState => s.branch := by
  have h : Measurable fun s : S07.LaunchState => (s.branch, s.auxiliary, s.constant, s.intoAncestor) :=
    comap_measurable _
  exact h.fst

instance : IsProbabilityMeasure S07.freshUniforms := by
  unfold S07.freshUniforms
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  infer_instance

/-- **The branches towards finitely many labels are measurable in the disk and the field.** -/
theorem family_aemeasurable (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
    (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    AEMeasurable (fun w => familyPaths w.1.1 c w.2 u) (S07.signedInputLaw z c) := by
  have := signed_prob hL hz c
  refine aemeasurable_pi_iff.2 fun i => ?_
  let R : S07.LaunchProtocol := fun _ _ _ => (.root, u i)
  have hR : S07.AdmissibleProtocol R := fun n =>
    ⟨measurable_const, fun _ _ _ _ => ⟨(hu i).1, (hu i).2, trivial⟩⟩
  obtain ⟨h1, h2⟩ := (h57 z hz c).1 R hR
  have hm : Measurable fun F : S07.LaunchFamily => S07.branchPath (F 0).branch :=
    S07.measurable_branchPath.comp (measurable_state_branch.comp (measurable_pi_apply 0))
  obtain ⟨g, hg, hge⟩ := hm.comp_aemeasurable h1
  have h3 : ∀ᵐ w ∂(S07.signedInputLaw z c).prod S07.freshUniforms,
      familyPaths w.1.1.1 c w.1.2 u i = g w := by
    filter_upwards [h2, hge] with w a1 a2
    rw [← a2]
    have := a1 0
    change S07.launchFamily w.1.1 c w.1.2 w.2 R 0 = _ at this
    simp only [Function.comp_apply, this]
    rfl
  rw [← Measure.prod_swap] at h3
  have h4 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h3)
  obtain ⟨y, hy⟩ := h4.exists
  exact ⟨fun w => g (w, y), hg.comp (measurable_id.prodMk measurable_const), hy⟩

/-- Read from the source, the family of a list of requests. -/
lemma field_eq {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {k : ℕ} {q : Fin k → RealRequest}
    (hq : ValidRequests z q) {w : S05.MarkedD × Fld dWin} (D : GoodDisk w.1 z) :
    fieldFamily z q w = familyPaths w.1.1 0 w.2 fun i => position z (q i) := by
  funext i
  have := target_eq hz D (r := q i) fun a u h => hq i a u h
  change S07.branchPath (S07.branchInField
    (w.1.1, targetOf w.1.1.1.2.2 w.1.2 (z.1 + z.2) (q i)) 0 w.2) = _
  rw [this]; rfl

theorem fieldMeasurable_of (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
    (hL : S04.L4_4_limit) : FieldMeasurable := by
  intro k z hz q hq
  refine (family_aemeasurable h57 hL hz 0 (u := fun i => position z (q i))
    fun i => position_mem hz fun a u h => hq i a u h).congr ?_
  filter_upwards [good_input hL hz 0] with w D
  exact (field_eq hz hq D).symm

/-! ### Laws -/

/-- The law of a family of labels does not depend on the target of the marked disk. -/
theorem family_law (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
    (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    (S07.signedInputLaw z c).map (fun w => familyPaths w.1.1 c w.2 u) =
      familyLaw (z.1 + z.2) c u := by
  have := K_prob hL (add_pos hz.1 hz.2)
  have := gff_prob c
  have hm : Measurable (Prod.map (mark (z.1 / (z.1 + z.2))) (id : Fld dWin → Fld dWin)) :=
    (P91.measurable_mark _).prodMap measurable_id
  have h1 := family_aemeasurable h57 hL hz c hu
  rw [signed_eq] at h1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h1 hm.aemeasurable]
  rfl

theorem sameField_law (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
    (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {k : ℕ}
    {q : Fin k → RealRequest} (hq : ValidRequests z q) :
    sameFieldFamilyLaw z q = familyLaw (z.1 + z.2) 0 fun i => position z (q i) := by
  rw [← family_law h57 hL hz 0 fun i => position_mem hz fun a u h => hq i a u h, sameField_eq]
  refine Measure.map_congr ?_
  filter_upwards [good_input hL hz 0] with w D
  exact field_eq hz hq D

/-- The reference path is the path towards the label of the target. -/
lemma path_eq {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {w : S05.MarkedD × Fld dWin}
    (D : GoodDisk w.1 z) (c : ℝ) : S07.branchPath (S07.branchInField w.1 c w.2) =
      familyPaths (m := 1) w.1.1 c w.2 (fun _ => z.1 / (z.1 + z.2)) 0 := by
  unfold familyPaths S07.familyPaths S07.freshMarked
  rw [← D.target]

/-- **One path** towards a label, in terms of the reference path of another marked disk. -/
theorem path_law (h57 : ∀ z ∈ F04.positiveQuadrant, ∀ c, S07.CountableContinuation z c)
    (hL : S04.L4_4_limit) {z z' : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    (hz' : z' ∈ F04.positiveQuadrant) (hs : z'.1 + z'.2 = z.1 + z.2) (c : ℝ) :
    (S07.signedInputLaw z c).map (fun w =>
      S07.branchPath (S07.branchInField (S07.freshMarked w.1.1 (z'.1 / (z.1 + z.2))) c w.2)) =
    (S07.signedInputLaw z' c).map fun w => S07.branchPath (S07.branchInField w.1 c w.2) := by
  have hp : ∀ i : Fin 1, (fun _ : Fin 1 => z'.1 / (z'.1 + z'.2)) i ∈ Ioo (0 : ℝ) 1 := fun _ =>
    position_mem hz' (r := none) (by simp)
  have e0 : Measurable fun v : Fin 1 → S07.CornerPath => v 0 := measurable_pi_apply 0
  have h1 := family_law h57 hL hz c hp
  have h2 := family_law h57 hL hz' c hp
  have h3 := congrArg (Measure.map fun v : Fin 1 → S07.CornerPath => v 0)
    (h1.trans ((congrArg (fun l => familyLaw l c _) hs.symm).trans h2.symm))
  rw [AEMeasurable.map_map_of_aemeasurable e0.aemeasurable (family_aemeasurable h57 hL hz c hp),
    AEMeasurable.map_map_of_aemeasurable e0.aemeasurable (family_aemeasurable h57 hL hz' c hp)] at h3
  rw [← hs]
  refine h3.trans (Measure.map_congr ?_)
  filter_upwards [good_input hL hz' c] with w D
  exact (path_eq hz' D c).symm

end CriticalFK.P166
