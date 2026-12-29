import CriticalFK.P465Chart
import CriticalFK.P465Fibre
import IGBlueprint.Lib.N29_2ChartPullback

/-! P465: the product formula for the fields in finitely many cells of a revealed layer, on every event of the layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S10 S44
open SupercriticalConformalCovariance

/-- The names of `S` are cells. -/
def Has (S : Finset ℕ) (a : Layer) : Prop := ∀ i ∈ S, CellIndex dWin a i

theorem has_meas (S : Finset ℕ) : MeasurableSet {a | Has S a} := by
  have : {a | Has S a} = ⋂ i ∈ S, {a : Layer | P201.idx (P201.off dWin a) i} := by ext a; simp [Has, P201.cellIndex_iff]
  rw [this]
  exact S.measurableSet_biInter fun i _ => P201.meas_offU (P201.meas_idx i)

variable {c : ℝ} {χ : ℕ → Layer → ℂ → ℂ} {Φ : ℕ → Fld dWin → ℝ≥0∞} {S : Finset ℕ}

/-- The product of the functions of the fields in the cells. -/
def fld (S : Finset ℕ) (χ : ℕ → Layer → ℂ → ℂ) (Φ : ℕ → Fld dWin → ℝ≥0∞) (a : Layer) (T : Fld dWin) : ℝ≥0∞ :=
  if Has S a then ∏ i ∈ S, Φ i (pullAdd dWin (χ i a) (fun _ => 0) T) else 0

/-- The product of their means. -/
def mns (S : Finset ℕ) (Φ : ℕ → Fld dWin → ℝ≥0∞) (a : Layer) : ℝ≥0∞ :=
  if Has S a then ∏ i ∈ S, ∫⁻ k, Φ i k ∂levelLaw (a.label i) else 0

theorem fld_meas (h1 : ∀ i A, DifferentiableOn ℂ (χ i A) (points dWin) ∧ InjOn (χ i A) (points dWin) ∧
      MapsTo (χ i A) (points dWin) (points dWin)) (h2 : ∀ i, ∀ z ∈ points dWin, Measurable fun A => χ i A z)
    (hΦ : ∀ i, Measurable (Φ i)) : Measurable fun q : Layer × Fld dWin => fld S χ Φ q.1 q.2 := by
  refine Measurable.ite (measurable_fst (has_meas S)) ?_ measurable_const
  refine Finset.measurable_fun_prod _ fun i _ => (hΦ i).comp ?_
  exact (Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := dWin) (χ i) (fun _ _ => 0) (fun A => (h1 i A).1)
    (fun A => (h1 i A).2.1) (fun A => (h1 i A).2.2) (h2 i) (fun _ => continuousOn_const) (fun _ _ => measurable_const)).comp
    measurable_swap

theorem mean_meas {F : Fld dWin → ℝ≥0∞} (hF : Measurable F) : Measurable fun ℓ : ℝ => ∫⁻ k, F k ∂levelLaw ℓ :=
  (Measure.measurable_lintegral hF).comp measurable_level

theorem mns_meas (hΦ : ∀ i, Measurable (Φ i)) : Measurable (mns S Φ) :=
  Measurable.ite (has_meas S) (Finset.measurable_fun_prod _ fun i _ => (mean_meas (hΦ i)).comp (P201.meas_lab i)) measurable_const

/-- **The product formula at one stage.** -/
theorem stage_prod {S3 : Set ℝ} {B : ℝ} (hB : 0 ≤ B) (hS3 : ∀ s ∈ S3, |s| ≤ B) {A : Fld dWin → Layer}
    (hA : P201.IsRev dWin (levelLaw c) S3 A) {G : Set Layer} (aG : ∀ᵐ J ∂levelLaw c, A J ∈ G)
    (mG : MeasurableSet G)
    (h1 : ∀ i A, DifferentiableOn ℂ (χ i A) (points dWin) ∧ InjOn (χ i A) (points dWin) ∧
      MapsTo (χ i A) (points dWin) (points dWin)) (h2 : ∀ i, ∀ z ∈ points dWin, Measurable fun A => χ i A z)
    (h3 : ∀ i, ∀ a ∈ G, CellIndex dWin a i → IsConformalBijection (χ i a) (points dWin) (points (S10.cell dWin a i)))
    (hΦ : ∀ i, Measurable (Φ i)) {D : Set Layer} (hD : MeasurableSet D) :
    ∫⁻ J in A ⁻¹' D, fld S χ Φ (A J) J ∂levelLaw c = ∫⁻ J in A ⁻¹' D, mns S Φ (A J) ∂levelLaw c := by
  have hPr : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  obtain ⟨K, hK, hj, hch⟩ := P201.exists_kernel bd (P := levelLaw c) (h := fun J => J) (r := A) measurable_id hA.meas
    (P201.presc_layer (B := B) bd hB) (hA.idt hB hS3)
  have hPm : IsProbabilityMeasure ((levelLaw c).map A) := (Measure.isProbabilityMeasure_map_iff hA.meas.aemeasurable).2 hPr
  have mf := fld_meas (S := S) h1 h2 hΦ
  have mm : MeasurableSet {a : Layer | ∀ i ∈ S, CellIndex dWin a i → |a.label i| ≤ B} := by
    have : {a : Layer | ∀ i ∈ S, CellIndex dWin a i → |a.label i| ≤ B} =
        ⋂ i ∈ S, ({a : Layer | P201.idx (P201.off dWin a) i}ᶜ ∪ {a | |a.label i| ≤ B}) := by
      ext a; simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, P201.cellIndex_iff, imp_iff_not_or]
    rw [this]
    exact S.measurableSet_biInter fun i _ => (P201.meas_offU (P201.meas_idx i)).compl.union
      (measurableSet_le (P201.meas_lab i).abs measurable_const)
  have al : ∀ᵐ a ∂(levelLaw c).map A, a ∈ G ∧ ∀ i ∈ S, CellIndex dWin a i → |a.label i| ≤ B := by
    refine (ae_map_iff hA.meas.aemeasurable (mG.inter mm)).2 ?_
    filter_upwards [aG, hA.lab] with J e1 e2
    exact ⟨e1, fun i _ hi => hS3 _ (e2 i ((P201.cellIndex_iff _ _ _).1 hi))⟩
  have mj : Measurable fun J => (A J, J) := hA.meas.prodMk measurable_id
  calc ∫⁻ J in A ⁻¹' D, fld S χ Φ (A J) J ∂levelLaw c
      = ∫⁻ q in D ×ˢ univ, fld S χ Φ q.1 q.2 ∂(levelLaw c).map fun J => (A J, J) := by
        rw [setLIntegral_map (hD.prod MeasurableSet.univ) mf mj]
        refine setLIntegral_congr (Eventually.of_forall fun J => propext ?_)
        show A J ∈ D ↔ (A J, J) ∈ D ×ˢ (univ : Set (Fld dWin))
        simp
    _ = ∫⁻ a in D, ∫⁻ T, fld S χ Φ a T ∂K a ∂(levelLaw c).map A := by
        rw [hj, Measure.setLIntegral_compProd mf hD MeasurableSet.univ]
        simp only [Measure.restrict_univ]
    _ = ∫⁻ a in D, mns S Φ a ∂(levelLaw c).map A := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hch, al] with a e1 e2
        unfold fld mns
        by_cases h : Has S a
        · simp only [h, ite_true]
          exact fibre_prod e1 (fun i hi => e2.2 i hi (h i hi)) (fun i hi => h3 i a e2.1 (h i hi)) hΦ
        · simp only [h, ite_false, lintegral_zero]
    _ = _ := setLIntegral_map hD (mns_meas hΦ) hA.meas

end CriticalFK.P465
