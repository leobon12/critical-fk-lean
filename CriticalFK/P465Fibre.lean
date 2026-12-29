import CriticalFK.P465Null
import CriticalFK.P201Core
import CriticalFK.P202Fibre
import CriticalFK.P205Density
import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N21_2PullRestrict

/-! P465: in a fibre of a revealed layer the fields of finitely many cells, read in charts, are independent free fields with the labels as
constants. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S10 S44
open SupercriticalConformalCovariance

theorem bd : Bornology.IsBounded (points dWin) := by rw [pts]; exact Metric.isBounded_ball

/-- The field in a chart depends on the field in the image only. -/
theorem pull_res {V : Window} (hV : V ≤ dWin) {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) (T : Fld dWin) :
    pullAdd dWin f (fun _ => 0) (restrictField V T) = pullAdd dWin f (fun _ => 0) T := by
  rw [← Lib.N21_2.pullAdd_id_restrict hV, Lib.N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hV continuousOn_const
    hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const]
  simp

theorem chart_law {V : Window} (hV : V ≤ dWin) {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) (ℓ : ℝ) :
    (gffLaw V (fun _ => ℓ)).map (pullAdd dWin f (fun _ => 0)) = levelLaw ℓ := by
  have h := Lib.N9_5Fin.pull_law (U := V) (V := dWin) (f := f) (m := fun _ => ℓ) (g := fun _ => 0)
    (InteractingSLE.GFF.zbAdmissible_mono hV (P201.adm bd)) (P201.adm bd) hf continuousOn_const continuousOn_const
  simpa using h

variable {a : Layer} {B : ℝ} {κ : Measure (Fld dWin)} [IsProbabilityMeasure κ]

theorem fibre_indep (hc : P201.Chars κ (fun z => P201.clip B (layerMean dWin a z)) (P201.off dWin a))
    {n : ℕ} {i : Fin n → ℕ} (hi : Function.Injective i) :
    iIndepFun (fun j (T : Fld dWin) => restrictField (P201.cel (P201.off dWin a) (i j)) T) κ := by
  have hli : LocallyIntegrableOn (fun z => P201.clip B (layerMean dWin a z)) (points dWin) := by
    have hm : Measurable fun z => P201.clip B (layerMean dWin a z) :=
      P201.clip_meas.comp (P201.meas_lm measurable_const measurable_const measurable_id)
    refine LocallyIntegrable.locallyIntegrableOn (fun z => ?_) _
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    refine Measure.integrableOn_of_bounded (M := |B|) measure_ball_lt_top.ne hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    show |max (-B) (min B _)| ≤ |B|
    rcases le_or_gt 0 B with h | h
    · exact (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans (le_abs_self B)
    · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), abs_neg]
  have hG : Lib.N37_4Fin.Gau (P201.off dWin a) κ id (regular dWin fun z => P201.clip B (layerMean dWin a z)) := by
    intro φ
    rw [Lib.N25_2.regular_apply hli]
    exact hc φ
  refine Lib.N37_4Fin.indep_parts (P201.adm bd) (P201.off_le dWin a) measurable_id hG _ (fun j => P201.cel_le _ _) (fun j => ?_)
    (fun j k hjk => ?_)
  · by_cases h : P201.idx (P201.off dWin a) (i j)
    · rw [P201.cel_idx h]
      exact P202.isOpen_sdiff_component (P201.off dWin a).isOpen _
    · have e : P201.cel (P201.off dWin a) (i j) = ⊥ := ite_eq_right h
      rw [e]
      simpa only [points, TopologicalSpace.Opens.coe_bot, sdiff_empty] using (P201.off dWin a).isOpen
  · refine disjoint_left.2 fun z h1 h2 => hjk (hi ?_)
    exact (P201.mem_cel.1 h1).2.1.symm.trans (P201.mem_cel.1 h2).2.1

/-- **The product formula in a fibre.** -/
theorem fibre_prod (hc : P201.Chars κ (fun z => P201.clip B (layerMean dWin a z)) (P201.off dWin a))
    {S : Finset ℕ} (hb : ∀ i ∈ S, |a.label i| ≤ B) {χ : ℕ → ℂ → ℂ}
    (hχ : ∀ i ∈ S, IsConformalBijection (χ i) (points dWin) (points (S10.cell dWin a i)))
    {Φ : ℕ → Fld dWin → ℝ≥0∞} (hΦ : ∀ i, Measurable (Φ i)) :
    ∫⁻ T, ∏ i ∈ S, Φ i (pullAdd dWin (χ i) (fun _ => 0) T) ∂κ = ∏ i ∈ S, ∫⁻ k, Φ i k ∂levelLaw (a.label i) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let V : ℕ → Window := fun i => P201.cel (P201.off dWin a) i
  have hV : ∀ i, V i ≤ dWin := fun i => (P201.cel_le _ _).trans (P201.off_le _ _)
  have hχ' : ∀ i ∈ S, IsConformalBijection (χ i) (points dWin) (points (V i)) := fun i hi => by
    have := hχ i hi; rwa [P201.cell_eq] at this
  have mp : ∀ i ∈ S, Measurable (pullAdd dWin (χ i) (fun _ => 0) : Fld (V i) → Fld dWin) := fun i hi =>
    P213.measurable_pullAdd (hχ' i hi).1 (hχ' i hi).2.injOn (hχ' i hi).2.mapsTo continuousOn_const
  have hI := fibre_indep hc (i := fun j => (e j : ℕ)) (Subtype.val_injective.comp e.injective)
  have hI' := hI.comp (fun j => Φ (e j) ∘ pullAdd dWin (χ (e j)) (fun _ => 0)) (fun j => (hΦ _).comp (mp _ (e j).2))
  have h1 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hI'
    (fun j => ((hΦ _).comp (mp _ (e j).2)).comp (P201.res_meas (hV _)))
  have e1 : ∀ (F : ℕ → ℝ≥0∞), ∏ i ∈ S, F i = ∏ j : Fin S.card, F (e j) := fun F => by
    rw [← Finset.prod_coe_sort S F]
    exact (Equiv.prod_comp e (fun i : S => F i)).symm
  simp only [e1]
  refine Eq.trans (lintegral_congr fun T => Finset.prod_congr rfl fun j _ => ?_) (h1.trans (Finset.prod_congr rfl fun j _ => ?_))
  · show _ = Φ (e j) (pullAdd dWin (χ (e j)) (fun _ => 0) (restrictField (V (e j)) T))
    rw [pull_res (hV _) (hχ' _ (e j).2)]
  · show ∫⁻ T, Φ (e j) (pullAdd dWin (χ (e j)) (fun _ => 0) (restrictField (V (e j)) T)) ∂κ = _
    rw [← lintegral_map (f := fun R : Fld (V (e j)) => Φ (e j) (pullAdd dWin (χ (e j)) (fun _ => 0) R))
      ((hΦ _).comp (mp _ (e j).2)) (P201.res_meas (hV _)),
      P201.fibre_cell bd hc (hb _ (e j).2) rfl, ← chart_law (hV _) (hχ' _ (e j).2), lintegral_map (hΦ _) (mp _ (e j).2)]

theorem measurable_level : Measurable fun c : ℝ => levelLaw c := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hm : Measurable fun p : ℝ × Fld dWin => shift p.2 p.1 := Lib.N25_2.measurable_shiftMap.comp measurable_swap
  have e : (fun c : ℝ => levelLaw c A) =
      fun c => gffLaw dWin (fun _ => 0) (Prod.mk c ⁻¹' ((fun p : ℝ × Fld dWin => shift p.2 p.1) ⁻¹' A)) :=
    funext fun c => P205.gffLaw_const (P201.adm bd) c hA
  rw [e]
  have : IsProbabilityMeasure (gffLaw dWin fun _ => 0) := P201.gff_prob bd 0
  exact measurable_measure_prodMk_left (hm hA)

end CriticalFK.P465
