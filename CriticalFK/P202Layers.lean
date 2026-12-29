import CriticalFK.P202Infinity
import CriticalFK.P202CarpetMeas

/-! P202: the probability that the carpet of `n` full layers comes near a point, by induction over the layers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal

namespace CriticalFK.P202
open S10

theorem heightGap_pos' : 0 < heightGap := by unfold heightGap; positivity

/-- The two-valued set of the carpet. -/
abbrev tv (V : Window) (c : ℝ) : Fld V → Layer := twoValued V c (2 * heightGap) (2 * heightGap)

/-- The joint law of the field and the set. -/
def pairLaw (V : Window) (c : ℝ) : Measure (Fld V × Layer) :=
  (gffLaw V fun _ => c).map fun h => (h, tv V c h)

theorem tv_map (h1 : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedMap V c (2 * heightGap) (2 * heightGap) (tv V c) := by
  have h := heightGap_pos'
  exact h1.1.1 V hV c _ _ (by linarith) (by linarith) (by linarith)

theorem pair_coupling (h1 : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    TwoValuedCoupling V c (2 * heightGap) (2 * heightGap) (pairLaw V c) := (tv_map h1 hV c).2

/-- The facts about almost every set. -/
def Good (V : Window) (c : ℝ) (Q : Measure (Fld V)) (A : Layer) : Prop :=
  A.trace ⊆ closure (points V) ∧ (∀ i, CellIndex V A i → IsDirichletDomain (cell V A i)) ∧
    ∀ i, CellIndex V A i → FieldIn Q (cell V A i) (A.label i)

section
variable (h1 : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ)
include h1 hV

theorem measurable_tv : Measurable (tv V c) := (tv_map h1 hV c).1

theorem measurable_pair : Measurable fun h : Fld V => (h, tv V c h) := measurable_id.prodMk (measurable_tv h1 hV c)

theorem ae_good [IsProbabilityMeasure (pairLaw V c)] :
    ∀ᵐ x ∂pairLaw V c, Good V c (fibre V (pairLaw V c) x.2) x.2 := by
  have hP := pair_coupling h1 hV c
  filter_upwards [hP.2.2.1, ae_bounded_trace hV hP, fibre_cell (admissible_of_dirichlet hV) hP] with x hx hb hf
  exact ⟨hx.1.2.1, fun i hi => dirichlet_cell hV hx.2.2.1 hb hi, hf⟩

theorem joint_apply [IsProbabilityMeasure (pairLaw V c)] {E : Set (Layer × Fld V)} (hE : MeasurableSet E) :
    (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E} =
      ∫⁻ x, fibre V (pairLaw V c) x.2 (Prod.mk x.2 ⁻¹' E) ∂pairLaw V c := by
  have hm := measurable_pair h1 hV c
  have e1 : (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E} = ((pairLaw V c).map Prod.swap) E := by
    rw [Measure.map_apply measurable_swap hE, pairLaw, Measure.map_apply hm (measurable_swap hE)]
    rfl
  rw [e1, ← fibre_joint, Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_snd]

/-- An event which has small probability in almost every fibre. -/
theorem fibre_le [IsProbabilityMeasure (pairLaw V c)] {E : Set (Layer × Fld V)} (hE : MeasurableSet E) {b : ℝ≥0∞}
    (hb : ∀ A : Layer, Good V c (fibre V (pairLaw V c) A) A → fibre V (pairLaw V c) A (Prod.mk A ⁻¹' E) ≤ b) :
    (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E} ≤ b := by
  rw [joint_apply h1 hV c hE]
  refine (lintegral_mono_ae (g := fun _ => b) ?_).trans (by simp)
  filter_upwards [ae_good h1 hV c] with x hx using hb _ hx

theorem prob_pair : IsProbabilityMeasure (pairLaw V c) := (pair_coupling h1 hV c).1
end

/-- The carpet of the cell `i`. -/
def sub (n : ℕ) (V : Window) (A : Layer) (h : Fld V) (i : ℕ) : Set ℂ :=
  fullCarpet n (cell V A i) (A.label i) (restrictField (cell V A i) h)

theorem meas_sub_hit (h1 : U6_1a) (n : ℕ) (V : Window) (i : ℕ) {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {q : Layer × Fld V | (sub n V q.1 q.2 i ∩ O).Nonempty} := by
  have hc : Measurable fun q : Layer × Fld V => cell V q.1 i :=
    (measurable_cell i).comp ((measurable_const (a := V)).prodMk measurable_fst)
  have hm : Measurable fun q : Layer × Fld V => ((cell V q.1 i, q.1.label i, q.2) : Window × ℝ × Fld V) :=
    hc.prodMk (((measurable_label_apply i).comp measurable_fst).prodMk measurable_snd)
  convert hm (meas_carpet h1.1 V hO n) using 1
  ext q
  exact ⟨fun h => ⟨cell_le' _ _ _, h⟩, fun h => h.2⟩

theorem meas_index (V : Window) (i : ℕ) : MeasurableSet {q : Layer × Fld V | CellIndex V q.1 i} :=
  ((measurable_const (a := V)).prodMk measurable_fst) (measurableSet_cellIndex i)

/-- The carpet of a cell in the fibre. -/
theorem sub_prob (h1 : U6_1a) (n : ℕ) {V : Window} {c : ℝ} {Q : Measure (Fld V)} {A : Layer} (hG : Good V c Q A) {i : ℕ}
    (hi : CellIndex V A i) {O : Set ℂ} (hO : IsOpen O) :
    Q {h | (sub n V A h i ∩ O).Nonempty} =
      (gffLaw (cell V A i) fun _ => A.label i) {k | (fullCarpet n (cell V A i) (A.label i) k ∩ O).Nonempty} := by
  have h2 := hG.2.2 i hi
  unfold FieldIn at h2
  rw [← h2, Measure.map_apply (Lib.N2_3R.measurable_restrictField (cell_le' V A i)) (meas_carpet_at h1.1 _ _ hO n)]
  rfl

theorem hit_split {n : ℕ} {V : Window} {c : ℝ} {h : Fld V} {O : Set ℂ} (hO : IsOpen O) :
    (fullCarpet (n + 1) V c h ∩ O).Nonempty ↔ ((tv V c h).trace ∩ O).Nonempty ∨
      ∃ i, CellIndex V (tv V c h) i ∧ (sub n V (tv V c h) h i ∩ O).Nonempty := carpet_succ_hit hO rfl

/-- **The carpet stays in the closed domain.** -/
theorem carpet_outside (h1 : U6_1a) (n : ℕ) : ∀ {V : Window}, IsDirichletDomain V → ∀ (c : ℝ) {O : Set ℂ}, IsOpen O →
    Disjoint O (points V) → (gffLaw V fun _ => c) {h | (fullCarpet n V c h ∩ O).Nonempty} = 0 := by
  induction n with
  | zero =>
    intro V hV c O hO hd
    have : {h : Fld V | (fullCarpet 0 V c h ∩ O).Nonempty} = ∅ := by
      refine eq_empty_of_forall_notMem fun h => ?_
      rintro ⟨z, hz, hzO⟩
      exact (hd.closure_right hO).le_bot ⟨hzO, frontier_subset_closure hz⟩
    rw [this, measure_empty]
  | succ n ih =>
    intro V hV c O hO hd
    have := prob_pair h1 hV c
    have hz : ∀ (E : Set (Layer × Fld V)), MeasurableSet E →
        (∀ A : Layer, Good V c (fibre V (pairLaw V c) A) A → fibre V (pairLaw V c) A (Prod.mk A ⁻¹' E) ≤ 0) →
        (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E} = 0 := fun E hE hb =>
      le_antisymm (fibre_le h1 hV c hE hb) zero_le
    have e1 := hz {q | (q.1.trace ∩ O).Nonempty} (measurable_fst (measurable_layer_hit hO)) fun A hA => by
      have : ¬ (A.trace ∩ O).Nonempty := fun ⟨z, hz, hzO⟩ => (hd.closure_right hO).le_bot ⟨hzO, hA.1 hz⟩
      refine le_of_eq (measure_mono_null (t := ∅) (fun h hh => this hh) measure_empty)
    have e2 : ∀ i, (gffLaw V fun _ => c) {h | (tv V c h, h) ∈
        {q : Layer × Fld V | CellIndex V q.1 i ∧ (sub n V q.1 q.2 i ∩ O).Nonempty}} = 0 := fun i =>
      hz _ ((meas_index V i).inter (meas_sub_hit h1 n V i hO)) fun A hA => by
        by_cases hi : CellIndex V A i
        · refine (measure_mono (fun h hh => hh.2)).trans (le_of_eq ((sub_prob h1 n hA hi hO).trans ?_))
          exact ih (hA.2.1 i hi) _ hO (hd.mono_right (cell_le' V A i))
        · exact le_of_eq (measure_mono_null (t := ∅) (fun h hh => hi hh.1) measure_empty)
    refine measure_mono_null (fun h hh => ?_) (measure_union_null e1 (measure_iUnion_null e2))
    rcases (hit_split hO).1 hh with h | ⟨i, h2⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨i, h2⟩)

/-- The estimate for one point. -/
def Bound (n : ℕ) (C α : ℝ) : Prop := ∀ {V : Window}, IsDirichletDomain V → ∀ (c : ℝ) {z : ℂ} {δ R : ℝ}, 0 < δ → δ ≤ R →
  closedBall z R ⊆ points V →
    (gffLaw V fun _ => c) {h | (fullCarpet n V c h ∩ ball z δ).Nonempty} ≤ ENNReal.ofReal (C * (δ / R) ^ α)

theorem prob_gff {V : Window} (hV : IsDirichletDomain V) (c : ℝ) : IsProbabilityMeasure (gffLaw V fun _ => c) :=
  isProbability_gff (admissible_of_dirichlet hV) c

/-- The first layer. -/
theorem first_bound (h1 : U6_1a) : ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ {V : Window}, IsDirichletDomain V → ∀ (c : ℝ) {z : ℂ}
    {ρ R : ℝ}, 0 < ρ → ρ ≤ R → closedBall z R ⊆ points V →
      (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} ≤ ENNReal.ofReal (C * (ρ / R) ^ β) := by
  set m : ℝ := 2 * heightGap with hm
  have hm0 : 0 < m := by have := heightGap_pos'; positivity
  set β : ℝ := 1 / (128 * m ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  set K : ℝ := 2 * Real.exp (upC / (2 * m ^ 2)) with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ Real.exp (upC / (2 * m ^ 2)) := Real.one_le_exp (div_nonneg upC_nonneg (by positivity))
    linarith
  refine ⟨K * 8 ^ β, β, by positivity, hβ0, fun {V} hV c z ρ R hρ hR hB => ?_⟩
  have hR0 : 0 < R := hρ.trans_le hR
  have hprob := prob_gff hV c
  have e : K * 8 ^ β * (ρ / R) ^ β = K * (8 * ρ / R) ^ β := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity), mul_div_assoc]
  rw [e]
  by_cases h8 : 8 * ρ < R
  · have hP := pair_coupling h1 hV c
    have hprob2 := hP.1
    have h2 := coupling_hit_le (admissible_of_dirichlet hV) hm0 (abs_of_pos hm0).le (abs_of_pos hm0).le hP
      (z := z) (r := 2 * ρ) (R := R) (by positivity) (by linarith) hB (ne_univ_of_dirichlet hV)
    have hmeas : MeasurableSet {x : Fld V × Layer | (x.2.trace ∩ ball z ρ).Nonempty} :=
      measurable_snd (measurable_layer_hit isOpen_ball)
    rw [show 2 * ρ / 2 = ρ by ring] at h2
    have h3 : (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} =
        pairLaw V c {x : Fld V × Layer | (x.2.trace ∩ ball z ρ).Nonempty} := by
      rw [pairLaw, Measure.map_apply (measurable_pair h1 hV c) hmeas]; rfl
    rw [h3, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
    rw [hK, Real.rpow_def_of_pos (by positivity), show 4 * (2 * ρ) = 8 * ρ by ring,
      show 8 * ρ / R = (R / (8 * ρ))⁻¹ by rw [inv_div], Real.log_inv, hβ]
    congr 2
    ring
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow ?_ hβ0.le))
    rw [le_div_iff₀ hR0]; linarith

end CriticalFK.P202
