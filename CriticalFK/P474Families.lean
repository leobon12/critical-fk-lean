import CriticalFK.P474Inputs

/-! Fixed target families from the one-branch cutting law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem measurable_fresh : Measurable fun p : S05.D × ℝ => freshMarked p.1 p.2 :=
  measurable_fst.prodMk (P91.measurable_label.comp
    (measurable_fst.fst.snd.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))

theorem measurable_mark (u : ℝ) : Measurable fun d : S05.D => freshMarked d u :=
  measurable_fresh.comp (measurable_id.prodMk measurable_const)

theorem measurable_remark (u : ℝ) :
    Measurable fun w : S05.MarkedD × Fld dWin => (freshMarked w.1.1 u, w.2) :=
  ((measurable_mark u).comp measurable_fst.fst).prodMk measurable_snd

theorem marked_fst (z : ℝ × ℝ) :
    (S05.J 2 z).map Prod.fst = S05.K 2 (z.1 + z.2) := by
  rw [S05.J, S04.prescribedTargetLaw, Measure.map_map measurable_fst
    (P91.measurable_mark _)]
  exact Measure.map_id

theorem remark_law {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c u : ℝ) :
    (signedInputLaw z c).map (fun w => (freshMarked w.1.1 u, w.2)) =
      ((S05.K 2 (z.1 + z.2)).map (fun d => freshMarked d u)).prod (S44.levelLaw c) := by
  have := marked_prob hz
  have := field_prob c
  have hm : Measurable fun d : S05.MarkedD => freshMarked d.1 u :=
    (measurable_mark u).comp measurable_fst
  change ((S05.J 2 z).prod (S44.levelLaw c)).map
    (Prod.map (fun d => freshMarked d.1 u) id) = _
  have he := Measure.map_map (μ := S05.J 2 z) (measurable_mark u) measurable_fst
  rw [marked_fst] at he
  rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  exact congrArg (fun ν => ν.prod (S44.levelLaw c)) he.symm

theorem prescribed_split {s : ℝ} (hs : 0 < s) (u : ℝ) :
    S05.J 2 (s * u, s * (1 - u)) = (S05.K 2 s).map (fun d => freshMarked d u) := by
  have e : S05.total (s * u, s * (1 - u)) = s := by unfold S05.total; ring
  rw [S05.J, e, mul_div_cancel_left₀ u hs.ne']
  rfl

theorem remark_split {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c u : ℝ) :
    (signedInputLaw z c).map (fun w => (freshMarked w.1.1 u, w.2)) =
      signedInputLaw ((z.1 + z.2) * u, (z.1 + z.2) * (1 - u)) c := by
  rw [remark_law hz, signedInputLaw, prescribed_split (add_pos hz.1 hz.2)]

theorem branch_aemeasurable (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    AEMeasurable (fun w : S05.MarkedD × Fld dWin => S44.branchInField w.1 c w.2)
      (signedInputLaw z c) := by
  have hr := (cuttingLaw h hz).1.1
  rw [← (ht.2.2 z hz c).2] at hr
  exact hr.comp_aemeasurable (ht.2.2 z hz c).1

theorem remark_aemeasurable (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    AEMeasurable (fun w : S05.MarkedD × Fld dWin =>
      S44.branchInField (freshMarked w.1.1 u) c w.2) (signedInputLaw z c) := by
  have hs := add_pos hz.1 hz.2
  have hz' : ((z.1 + z.2) * u, (z.1 + z.2) * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hm := branch_aemeasurable ht h hz' c
  rw [← remark_split hz c u] at hm
  exact hm.comp_aemeasurable (measurable_remark u).aemeasurable

theorem family_aemeasurable (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    AEMeasurable (fun w : S05.MarkedD × Fld dWin => S44.familyPaths w.1.1 c w.2 u)
      (signedInputLaw z c) :=
  aemeasurable_pi_iff.2 fun i =>
    measurable_branchPath.comp_aemeasurable (remark_aemeasurable ht h hz c (hu i))

theorem signed_from_root {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    signedInputLaw z c = ((S05.K 2 (z.1 + z.2)).prod (S44.levelLaw c)).map
      (Prod.map (fun d => freshMarked d (z.1 / (z.1 + z.2))) id) := by
  have := disk_prob (add_pos hz.1 hz.2)
  have := field_prob c
  rw [← Measure.map_prod_map _ _ (measurable_mark _) measurable_id, Measure.map_id]
  rfl

theorem family_law (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    (signedInputLaw z c).map (fun w => S44.familyPaths w.1.1 c w.2 u) =
      S44.familyLaw (z.1 + z.2) c u := by
  have hm := family_aemeasurable ht h hz c hu
  rw [signed_from_root hz] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm
    ((measurable_mark _).prodMap measurable_id).aemeasurable]
  rfl

theorem family_root_aemeasurable (ht : S44.Q13_transport) (h : S44.P5_3)
    {s : ℝ} (hs : 0 < s) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    AEMeasurable (fun w : S05.D × Fld dWin => S44.familyPaths w.1 c w.2 u)
      ((S05.K 2 s).prod (S44.levelLaw c)) := by
  have hz : (s / 2, s / 2) ∈ F04.positiveQuadrant := ⟨half_pos hs, half_pos hs⟩
  have hm := family_aemeasurable ht h hz c hu
  rw [signed_from_root hz] at hm
  have H := hm.comp_aemeasurable ((measurable_mark _).prodMap measurable_id).aemeasurable
  have e : s / 2 + s / 2 = s := add_halves s
  simpa only [e, Function.comp_def, Prod.map, freshMarked, id_eq] using H

theorem family_prob (ht : S44.Q13_transport) (h : S44.P5_3)
    {s : ℝ} (hs : 0 < s) (c : ℝ) {m : ℕ}
    {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (S44.familyLaw s c u) := by
  have := disk_prob hs
  have := field_prob c
  exact (Measure.isProbabilityMeasure_map_iff (family_root_aemeasurable ht h hs c hu)).2
    inferInstance

end CriticalFK.P474
