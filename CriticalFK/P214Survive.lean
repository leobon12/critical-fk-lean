import CriticalFK.P214StartMeas
import CriticalFK.P214Point
import CriticalFK.P214Area
import CriticalFK.P202Cells
import CriticalFK.S10StatementsField

/-! U6.2f from U6.1a: the first layer of the sweep is resampled, and in each cell the field is again free with the
constant mean of the label. The survival probability of a point is found by induction over the depth, for ALL
Dirichlet domains at once; no random window has to be put into a kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

theorem famMeas_of (h : U6_1a) : FamMeas := h.1.2

/-- The windows of the sweep: bounded and simply connected. -/
def Dom (E : Window) : Prop := IsDirichletDomain E ∧ Bornology.IsBounded (points E)

/-- The joint law of the field and its half-layer. -/
def joint (D : Window) (m : ℝ) : Measure (Fld D × Layer) :=
  (gffLaw D (fun _ => m * heightGap)).map fun h => (h, halfLayer D m h)

theorem half_map (h : U6_1a) {D : Window} (hD : IsDirichletDomain D) (m : ℝ) :
    Measurable (halfLayer D m) ∧ TwoValuedCoupling D (m * heightGap) heightGap heightGap (joint D m) :=
  h.1.1 D hD _ _ _ heightGap_pos heightGap_pos (by linarith)

variable {D : Window} {m : ℝ}

/-- **Disintegration over the layer.** -/
theorem disint (hF : Measurable (halfLayer D m)) [IsProbabilityMeasure (joint D m)] {S : Set (Layer × Fld D)}
    (hS : MeasurableSet S) : (gffLaw D (fun _ => m * heightGap)) {h | (halfLayer D m h, h) ∈ S} =
      ∫⁻ x, P202.fibre D (joint D m) x.2 (Prod.mk x.2 ⁻¹' S) ∂joint D m := by
  have hg : Measurable fun h : Fld D => (h, halfLayer D m h) := measurable_id.prodMk hF
  have h1 : (gffLaw D (fun _ => m * heightGap)) {h | (halfLayer D m h, h) ∈ S} = ((joint D m).map Prod.swap) S := by
    rw [Measure.map_apply measurable_swap hS]
    exact (Measure.map_apply hg (measurable_swap hS)).symm
  have : IsProbabilityMeasure ((joint D m).map (Prod.snd : Fld D × Layer → Layer)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  rw [h1, ← P202.fibre_joint, Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_snd]

/-- The rest of the sweep, given the first layer: a jointly measurable set. -/
def rest (c : ℝ) (D : Window) (n : ℕ) (z : ℂ) : Set (Layer × Fld D) :=
  {p | ∃ i, CellIndex D p.1 i ∧ Ok c (p.1.label i) ∧
    z ∈ act c (cell D p.1 i) (p.1.label i / heightGap) (restrictField (cell D p.1 i) p.2) n}

theorem measurable_cellAt (D : Window) (i : ℕ) : Measurable fun A : Layer => cell D A i := by
  have h2 := P202.measurable_cell i
  generalize hg : (fun p : Window × Layer => cell p.1 p.2 i) = g at h2
  have e : (fun A : Layer => cell D A i) = fun A => g (D, A) := by rw [← hg]
  rw [e]
  exact h2.comp (Measurable.prodMk (f := fun _ : Layer => D) (g := fun A : Layer => A) measurable_const measurable_id)

theorem measurableSet_indexAt (D : Window) (i : ℕ) : MeasurableSet {A : Layer | CellIndex D A i} := by
  have h2 := P202.measurableSet_cellIndex i
  exact (Measurable.prodMk (f := fun _ : Layer => D) (g := fun A : Layer => A) measurable_const measurable_id) h2

theorem measurableSet_ok (c : ℝ) (i : ℕ) : MeasurableSet {A : Layer | Ok c (A.label i)} := by
  have h : Measurable fun A : Layer => A.label i / heightGap := (P202.measurable_label_apply i).div_const _
  exact (h (measurableSet_singleton (c - 2))).compl.inter (h (measurableSet_singleton (c + 2))).compl

theorem measurableSet_rest (hs : FamMeas) (c : ℝ) (D : Window) (n : ℕ) (z : ℂ) : MeasurableSet (rest c D n z) := by
  have e : rest c D n z = ⋃ i, {p : Layer × Fld D | CellIndex D p.1 i ∧ Ok c (p.1.label i) ∧
      z ∈ act c (cell D p.1 i) (p.1.label i / heightGap) (restrictField (cell D p.1 i) p.2) n} := by
    ext p; simp only [mem_iUnion]; rfl
  rw [e]
  refine MeasurableSet.iUnion fun i => ?_
  have h1 := (measurable_fst : Measurable (Prod.fst : Layer × Fld D → Layer)) (measurableSet_indexAt D i)
  have h2 := (measurable_fst : Measurable (Prod.fst : Layer × Fld D → Layer)) (measurableSet_ok c i)
  have h3 := measurableSet_act (Ω := Layer × Fld D) (U := D) hs c (V := fun p => cell D p.1 i)
    (d := fun p => p.1.label i / heightGap) (h := fun p => p.2) (z := fun _ => z)
    ((measurable_cellAt D i).comp measurable_fst)
    (((P202.measurable_label_apply i).comp measurable_fst).div_const _) measurable_snd measurable_const
    (fun p => P202.cell_le' D p.1 i) n
  exact h1.inter (h2.inter h3)

/-- The survival probability of `z`. -/
def surv (c : ℝ) (n : ℕ) (D : Window) (m : ℝ) (z : ℂ) : ℝ≥0∞ :=
  (gffLaw D (fun _ => m * heightGap)) {h | z ∈ act c D m h n}

theorem measurableSet_surv (hs : FamMeas) (c : ℝ) (n : ℕ) (D : Window) (m : ℝ) (z : ℂ) :
    MeasurableSet {h : Fld D | z ∈ act c D m h n} := by
  have h := measurableSet_act (Ω := Fld D) (U := D) hs c (V := fun _ => D) (d := fun _ => m) (h := fun h => h)
    (z := fun _ => z) measurable_const measurable_const measurable_id measurable_const (fun _ => le_rfl) n
  simpa only [restrictField_self'] using h

/-- Survival after the first layer, in the fibre of the layer. -/
theorem fibre_rest [IsProbabilityMeasure (joint D m)] (h1 : U6_1a) (hD : Dom D) (c : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ points D) :
    ∀ᵐ x ∂joint D m, ∃ i, z ∈ points (cell D x.2 i) ∧ Dom (cell D x.2 i) ∧
      (x.2.label i = m * heightGap - heightGap ∨ x.2.label i = m * heightGap + heightGap) ∧
      P202.fibre D (joint D m) x.2 (Prod.mk x.2 ⁻¹' rest c D n z) =
        if Ok c (x.2.label i) then surv c n (cell D x.2 i) (x.2.label i / heightGap) z else 0 := by
  obtain ⟨hF, hP⟩ := half_map h1 hD.1 m
  have hU := P202.admissible_of_dirichlet hD.1
  have h0 : ∀ᵐ x ∂joint D m, z ∉ x.2.trace :=
    measure_eq_zero_iff_ae_notMem.1 (trace_null hU (P202.ne_univ_of_dirichlet hD.1) hP hz)
  filter_upwards [h0, hP.2.2.1, P202.fibre_cell hU hP] with x hx hv hf
  obtain ⟨i, hi⟩ := P202.exists_cell (V := D) (A := x.2) ⟨hz, hx⟩
  have hI := P202.index_of_mem hi
  refine ⟨i, hi, ⟨P202.dirichlet_cell hD.1 hv.2.2.1 (hD.2.closure.subset hv.1.2.1) hI,
    hD.2.subset (P202.cell_le' D x.2 i)⟩, hv.2.2.2 i hI, ?_⟩
  by_cases ho : Ok c (x.2.label i)
  · rw [ite_eq_left ho]
    have e : Prod.mk x.2 ⁻¹' rest c D n z = restrictField (cell D x.2 i) ⁻¹'
        {k : Fld (cell D x.2 i) | z ∈ act c (cell D x.2 i) (x.2.label i / heightGap) k n} := by
      ext h
      constructor
      · rintro ⟨j, -, -, hj⟩
        obtain rfl : j = i := P202.cell_unique (act_subset _ _ _ _ _ hj) hi
        exact hj
      · exact fun hh => ⟨i, hI, ho, hh⟩
    have hr : Measurable (restrictField (U := D) (cell D x.2 i)) :=
      Lib.N2_3R.measurable_restrictField (P202.cell_le' D x.2 i)
    rw [e, ← Measure.map_apply hr (measurableSet_surv (famMeas_of h1) c n _ _ z), hf i hI]
    unfold surv
    rw [div_mul_cancel₀ _ heightGap_pos.ne']
  · rw [ite_eq_right ho]
    have e : Prod.mk x.2 ⁻¹' rest c D n z = ∅ := by
      refine eq_empty_of_forall_notMem fun h => ?_
      rintro ⟨j, -, hoj, hj⟩
      obtain rfl : j = i := P202.cell_unique (act_subset _ _ _ _ _ hj) hi
      exact ho hoj
    rw [e, measure_empty]

/-- **One step.** -/
theorem surv_succ (h1 : U6_1a) (hD : Dom D) (c : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ points D) {p q : ℝ≥0∞}
    (hp : ∀ E : Window, Dom E → z ∈ points E →
      (if Ok c ((m + 1) * heightGap) then surv c n E (m + 1) z else 0) = p)
    (hq : ∀ E : Window, Dom E → z ∈ points E →
      (if Ok c ((m - 1) * heightGap) then surv c n E (m - 1) z else 0) = q) :
    surv c (n + 1) D m z = (1 / 2) * p + (1 / 2) * q := by
  obtain ⟨hF, hP⟩ := half_map h1 hD.1 m
  have hprob : IsProbabilityMeasure (joint D m) := hP.1
  have e : {h : Fld D | z ∈ act c D m h (n + 1)} = {h | (halfLayer D m h, h) ∈ rest c D n z} := by
    ext h; exact mem_act_succ c D m h n z
  obtain ⟨hA, hB⟩ := half_half heightGap_pos (P202.admissible_of_dirichlet hD.1) (P202.ne_univ_of_dirichlet hD.1) hP hz
  have hY : Measurable fun x : Fld D × Layer => layerMean D x.2 z := (measurable_mean_at D z).comp measurable_snd
  set A := {x : Fld D × Layer | layerMean D x.2 z = m * heightGap + heightGap}
  set B := {x : Fld D × Layer | layerMean D x.2 z = m * heightGap - heightGap}
  have hAm : MeasurableSet A := hY (measurableSet_singleton _)
  have hBm : MeasurableSet B := hY (measurableSet_singleton _)
  have h2 : ∀ᵐ x ∂joint D m, P202.fibre D (joint D m) x.2 (Prod.mk x.2 ⁻¹' rest c D n z) =
      A.indicator (fun _ => p) x + B.indicator (fun _ => q) x := by
    filter_upwards [fibre_rest h1 hD c n hz] with x ⟨i, hi, hE, hl, hf⟩
    have hy := P202.layerMean_of_mem hi
    rw [hf]
    rcases hl with hl | hl
    · have hxB : x ∈ B := hy.trans hl
      have hxA : x ∉ A := fun h => by
        have h3 : layerMean D x.2 z = m * heightGap + heightGap := h
        have h4 := heightGap_pos
        rw [hy, hl] at h3; linarith
      have e1 : x.2.label i = (m - 1) * heightGap := by rw [hl]; ring
      rw [indicator_of_mem hxB, indicator_of_notMem hxA, zero_add, ← hq _ hE hi, e1,
        mul_div_cancel_right₀ _ heightGap_pos.ne']
    · have hxA : x ∈ A := hy.trans hl
      have hxB : x ∉ B := fun h => by
        have h3 : layerMean D x.2 z = m * heightGap - heightGap := h
        have h4 := heightGap_pos
        rw [hy, hl] at h3; linarith
      have e1 : x.2.label i = (m + 1) * heightGap := by rw [hl]; ring
      rw [indicator_of_mem hxA, indicator_of_notMem hxB, add_zero, ← hp _ hE hi, e1,
        mul_div_cancel_right₀ _ heightGap_pos.ne']
  unfold surv
  rw [e, disint hF (measurableSet_rest (famMeas_of h1) c D n z), lintegral_congr_ae h2,
    lintegral_add_left (measurable_const.indicator hAm), lintegral_indicator_const hAm, lintegral_indicator_const hBm,
    hA, hB, mul_comm p, mul_comm q]

theorem ok_iff (c l : ℝ) : Ok c (l * heightGap) ↔ l ≠ c - 2 ∧ l ≠ c + 2 := by
  unfold Ok; rw [mul_div_cancel_right₀ _ heightGap_pos.ne']

theorem surv_zero (h1 : U6_1a) (hD : Dom D) (c : ℝ) {z : ℂ} (hz : z ∈ points D) : surv c 0 D m z = 1 := by
  have : IsProbabilityMeasure (gffLaw D fun _ => m * heightGap) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet hD.1) _
  unfold surv
  have e : {h : Fld D | z ∈ act c D m h 0} = univ := by
    ext h; exact ⟨fun _ => mem_univ _, fun _ => by show z ∈ act c D m h 0; rw [act_zero]; exact hz⟩
  rw [e, measure_univ]

theorem surv_pairs (h1 : U6_1a) (c : ℝ) (z : ℂ) (k : ℕ) :
    (∀ E : Window, Dom E → z ∈ points E → surv c (2 * k) E c z = (1 / 2) ^ k) ∧
    (∀ E : Window, Dom E → z ∈ points E → surv c (2 * k + 1) E (c + 1) z = (1 / 2) ^ (k + 1)) ∧
    (∀ E : Window, Dom E → z ∈ points E → surv c (2 * k + 1) E (c - 1) z = (1 / 2) ^ (k + 1)) := by
  -- the odd clauses follow from the even one
  have odd : ∀ k : ℕ, (∀ E : Window, Dom E → z ∈ points E → surv c (2 * k) E c z = (1 / 2) ^ k) →
      (∀ E : Window, Dom E → z ∈ points E → surv c (2 * k + 1) E (c + 1) z = (1 / 2) ^ (k + 1)) ∧
      (∀ E : Window, Dom E → z ∈ points E → surv c (2 * k + 1) E (c - 1) z = (1 / 2) ^ (k + 1)) := by
    intro k hk
    have o0 : Ok c (c * heightGap) := (ok_iff c c).2 ⟨by linarith, by linarith⟩
    constructor
    · intro E hE hz
      rw [surv_succ h1 hE c (2 * k) hz (p := 0) (q := (1 / 2) ^ k) (fun F _ _ => ite_eq_right fun h => ?_) fun F hF hzF => ?_]
      · rw [mul_zero, zero_add, pow_succ']
      · exact ((ok_iff c _).1 h).2 (by ring)
      · rw [show c + 1 - 1 = c by ring, ite_eq_left o0]; exact hk F hF hzF
    · intro E hE hz
      rw [surv_succ h1 hE c (2 * k) hz (p := (1 / 2) ^ k) (q := 0) (fun F hF hzF => ?_) (fun F _ _ => ite_eq_right fun h => ?_)]
      · rw [mul_zero, add_zero, pow_succ']
      · rw [show c - 1 + 1 = c by ring, ite_eq_left o0]; exact hk F hF hzF
      · exact ((ok_iff c _).1 h).1 (by ring)
  induction k with
  | zero =>
    have h0 : ∀ E : Window, Dom E → z ∈ points E → surv c (2 * 0) E c z = (1 / 2) ^ 0 :=
      fun E hE hz => by rw [pow_zero]; exact surv_zero h1 hE c hz
    exact ⟨h0, odd 0 h0⟩
  | succ k ih =>
    have h0 : ∀ E : Window, Dom E → z ∈ points E → surv c (2 * (k + 1)) E c z = (1 / 2) ^ (k + 1) := by
      intro E hE hz
      have o1 : Ok c ((c + 1) * heightGap) := (ok_iff c _).2 ⟨by linarith, by linarith⟩
      have o2 : Ok c ((c - 1) * heightGap) := (ok_iff c _).2 ⟨by linarith, by linarith⟩
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, surv_succ h1 hE c (2 * k + 1) hz (p := (1 / 2) ^ (k + 1))
        (q := (1 / 2) ^ (k + 1)) (fun F hF hzF => by rw [ite_eq_left o1]; exact ih.2.1 F hF hzF)
        fun F hF hzF => by rw [ite_eq_left o2]; exact ih.2.2 F hF hzF]
      rw [← add_mul, ENNReal.add_halves, one_mul]
    exact ⟨h0, odd (k + 1) h0⟩

theorem dirichlet_of_jordan {U : Window} (hU : IsJordanWindow U) : Dom U := by
  obtain ⟨⟨f, hf, -⟩, hb⟩ := hU
  exact ⟨Or.inl ⟨⟨f, hf.1⟩, hb⟩, hb⟩

/-- **U6.2f**, from the existence of the two-valued sets (first conjunct of U6.1a) alone. -/
theorem U6_2f_of (h1 : S10.U6_1a) : S10.U6_2f := by
  refine U6_2f_iff_pairedSurvival.2 fun U hU c => ⟨fun n => ?_, fun z hz k => ?_⟩
  · have h := measurableSet_act (Ω := Fld U × ℂ) (U := U) (famMeas_of h1) c (V := fun _ => U) (d := fun _ => c)
      (h := fun x => x.1) (z := fun x => x.2) measurable_const measurable_const measurable_fst measurable_snd
      (fun _ => le_rfl) n
    simpa only [restrictField_self', activeAreaSet_eq] using h
  · simp only [activeAreaSet_eq]
    exact (surv_pairs h1 c z k).1 U (dirichlet_of_jordan hU) hz

end CriticalFK.P214

#print axioms CriticalFK.P214.U6_2f_of
