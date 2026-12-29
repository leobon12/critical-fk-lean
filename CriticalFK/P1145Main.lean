import CriticalFK.P1145Geom

/-! The law of the field in the cells, the fillers, and the geometry gap of P1078. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1145
open S10 P201 P1078

variable {U : Window} {S : Set ℝ} {B : ℝ}

/-- In almost every fibre the part of the field in a cell is a free field with the mean of the label. -/
theorem fibre_adm (hU : LQGMetric.ZBAdmissible U) (hB : 0 ≤ B) (hS : ∀ s ∈ S, |s| ≤ B) {a : Layer}
    (ha : LayerData U S a) {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    (hc : Chars κ (fun z => clip B (layerMean U a z)) (off U a)) {n : ℕ} (hn : idx (off U a) n) :
    κ.map (restrictField (cel (off U a) n)) = gffLaw (cel (off U a) n) (fun _ => a.label n) := by
  have hcl : ∀ z, clip B (layerMean U a z) = layerMean U a z := fun z =>
    clip_eq (mean_abs hB (fun k hk => hS _ (ha.1 k hk)) z)
  refine P202.cell_law (A := a) (z := rationalPoint n) hU ((cel_le _ _).trans (off_le _ _)) ?_ ?_
    fun φ => ?_
  · rw [← cell_eq]; exact P202.points_cell ((cellIndex_iff _ _ _).2 hn)
  · intro z hz
    obtain ⟨h1, h2, -⟩ := mem_cel.1 (show z ∈ cel (off U a) n from hz)
    rw [layerMean_eq, ite_eq_left h1, h2]
  · have h := hc φ
    simp only [hcl] at h
    exact h

theorem layerData_ae (hU : IsDirichletDomain U) (hS : MeasurableSet S) {P : Measure (Fld U)}
    {A : Fld U → Layer} (hA : IsRev U P S A) (hb : ∀ᵐ h ∂P, Bornology.IsBounded (A h).trace) :
    ∀ᵐ a ∂P.map A, LayerData U S a := by
  rw [ae_map_iff hA.meas.aemeasurable (meas_layerData U hS)]
  filter_upwards [hA.reg, hA.lab, hb] with h h1 h2 h3
  refine ⟨h2, fun n hn => ?_⟩
  rw [← cell_eq]
  exact P202.dirichlet_cell hU h1.2.2.2 h3 ((cellIndex_iff _ _ _).2 hn)

/-- **Every filler is regular and bounded, and has the expected labels.** -/
theorem fine_ae (hF : S43.U6_1a) (hU : LQGMetric.ZBAdmissible U) (hB : 0 ≤ B)
    (hS : ∀ s ∈ S, |s| ≤ B) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 2 * heightGap ≤ α + β)
    {P : Measure (Fld U)} [IsProbabilityMeasure P] {A : Fld U → Layer} (hA : IsRev U P S A)
    (hd : ∀ᵐ a ∂P.map A, LayerData U S a) :
    ∀ᵐ h ∂P, ∀ n, Fine U α β n (A h) (FF U univ (HH α β) n (A h) h) := by
  rw [ae_all_iff]
  intro n
  have hH := filler ⟨hF.1, hF.2.1⟩ U hα hβ hαβ
  obtain ⟨K, hK, hj, hch⟩ := P1078.exists_kernel hU measurable_id hA.meas (layer_presc hB) (hA.idt hB hS)
  have hPr : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.meas.aemeasurable).2 inferInstance
  have mQ : MeasurableSet {q : Layer × Fld U | Fine U α β n q.1 (FF U univ (HH α β) n q.1 q.2)} :=
    (measurable_fst.prodMk (meas_FF MeasurableSet.univ hH n)) (meas_fine U α β n)
  have h1 : ∀ᵐ q ∂(P.map A) ⊗ₘ K, Fine U α β n q.1 (FF U univ (HH α β) n q.1 q.2) := by
    rw [Measure.ae_compProd_iff mQ]
    filter_upwards [hch, hd] with a h2 h3
    by_cases hs : idx (off U a) n
    · have hV := h3.2 n hs
      have hT := hF.1.1 _ hV (a.label n) α β hα hβ hαβ
      have h6 := tv_reveals hT
      have h7 := fibre_adm hU hB hS h3 h2 hs
      have hVU : cel (off U a) n ≤ U := (cel_le _ _).trans (off_le _ _)
      have h8 := h6.reg
      have h9 := h6.lab
      have h10 := ae_of_ae_map (measurable_id.prodMk hT.1).aemeasurable (P202.ae_bounded_trace hV hT.2)
      rw [← h7] at h8 h9 h10
      have mr := (res_meas hVU).aemeasurable (μ := K a)
      filter_upwards [ae_of_ae_map mr h8, ae_of_ae_map mr h9, ae_of_ae_map mr h10] with T g1 g2 g3 _
      have e : FF U univ (HH α β) n a T =
          HH α β (cel (off U a) n) (a.label n) (restrictField (cel (off U a) n) T) :=
        ite_eq_left (show SelAt U univ a n from ⟨hs, mem_univ _⟩)
      rw [e]
      exact ⟨⟨g1.1, g1.2.1, g1.2.2.1, ring_of hV g1 g3⟩, g3, g2⟩
    · exact ae_of_all _ fun T h => absurd h hs
  rw [← hj] at h1
  exact ae_of_ae_map (hA.meas.prodMk measurable_id).aemeasurable h1

theorem Fine.good {α β : ℝ} {n : ℕ} {a g : Layer} (h : Fine U α β n a g) :
    CellGood U univ α β n a g := fun hs => by
  obtain ⟨⟨h1, h2, h3, h4⟩, -, h5⟩ := h hs.1
  refine ⟨⟨h1, h2, h3, ?_⟩, h5⟩
  rw [← off_compl]; exact h4.1

/-- **The geometry of the filling**, for all Dirichlet domains. -/
theorem Gap3_of : CriticalFK.P1078.Gap3 := by
  intro hF U hU c B S hB hS hSm A hA hb
  letI := P202.prob_gff hU c
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) gap_pos
  have hd := layerData_ae hU hSm hA hb
  have hf := fine_ae hF (P202.admissible_of_dirichlet hU) hB hS hg hg (by linarith) hA hd
  refine ⟨hd, hf.mono fun h h1 n => (h1 n).good, ?_⟩
  filter_upwards [hf, hA.reg, hb] with h h1 h2 h3
  exact fill_bdd (x := recA U univ (HH (2 * heightGap) (2 * heightGap)) A h) hU
    ⟨h2, fun n hn hs => ((h1 n).good ⟨hn, hs⟩).1⟩ h3 fun n hn _ => (h1 n hn).2.1

#print axioms Gap3_of
end CriticalFK.P1145
