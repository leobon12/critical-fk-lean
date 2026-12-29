import CriticalFK.P202Layers

/-! P202: the induction step, and the power bound for the carpet of any number of full layers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal

namespace CriticalFK.P202
open S10

theorem ball_sub_cell {V : Window} {A : Layer} {z w : ℂ} {ρ : ℝ} (hB : ball z ρ ⊆ points V)
    (hA : ¬ (A.trace ∩ ball z ρ).Nonempty) {i : ℕ} (hw : w ∈ ball z ρ) (hwi : w ∈ points (cell V A i)) :
    ball z ρ ⊆ points (cell V A i) := by
  have hi := index_of_mem hwi
  rw [points_cell hi] at hwi ⊢
  rw [connectedComponentIn_eq hwi]
  exact (convex_ball z ρ).isPreconnected.subset_connectedComponentIn hw fun u hu =>
    ⟨hB hu, fun h => hA ⟨u, h, hu⟩⟩

theorem meas_mem_cell (V : Window) (i : ℕ) (z : ℂ) : MeasurableSet {q : Layer × Fld V | z ∈ points (cell V q.1 i)} := by
  have h : Measurable fun q : Layer × Fld V => (((V, q.1), z) : (Window × Layer) × ℂ) :=
    (((measurable_const (a := V)).prodMk measurable_fst)).prodMk measurable_const
  exact h (measurableSet_mem_cell i)

theorem step_measure (h1 : U6_1a) {n : ℕ} {C α : ℝ} (ih : Bound n C α)
    {V : Window} (hV : IsDirichletDomain V) (c : ℝ) {z : ℂ} {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ / 2)
    (hB : ball z ρ ⊆ points V) :
    (gffLaw V fun _ => c) {h | (fullCarpet (n + 1) V c h ∩ ball z δ).Nonempty} ≤
      (gffLaw V fun _ => c) {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} +
        ENNReal.ofReal (C * (δ / (ρ / 2)) ^ α) := by
  have := prob_pair h1 hV c
  have hρ : 0 < ρ := by linarith
  let T : Set (Layer × Fld V) := {q | (q.1.trace ∩ ball z ρ).Nonempty}
  have hT : MeasurableSet T := measurable_fst (measurable_layer_hit isOpen_ball)
  let S : ℕ → Set (Layer × Fld V) := fun i =>
    {q | CellIndex V q.1 i} ∩ {q | (sub n V q.1 q.2 i ∩ ball z δ).Nonempty}
  have hS : ∀ i, MeasurableSet (S i) := fun i => (meas_index V i).inter (meas_sub_hit h1 n V i isOpen_ball)
  let I : ℕ → Set (Layer × Fld V) := fun i => {q | z ∈ points (cell V q.1 i)}
  have hI : ∀ i, MeasurableSet (I i) := fun i => meas_mem_cell V i z
  let E2 : Set (Layer × Fld V) := ⋃ i, (S i ∩ Tᶜ) ∩ (I i)ᶜ
  let E3 : Set (Layer × Fld V) := ⋃ i, (S i ∩ Tᶜ) ∩ I i
  have hE2 : MeasurableSet E2 := MeasurableSet.iUnion fun i => ((hS i).inter hT.compl).inter (hI i).compl
  have hE3 : MeasurableSet E3 := MeasurableSet.iUnion fun i => ((hS i).inter hT.compl).inter (hI i)
  have b2 : (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E2} ≤ 0 := fibre_le h1 hV c hE2 fun A hA => by
    rw [show Prod.mk A ⁻¹' E2 = ⋃ i, Prod.mk A ⁻¹' ((S i ∩ Tᶜ) ∩ (I i)ᶜ) from preimage_iUnion]
    refine le_of_eq (measure_iUnion_null fun i => ?_)
    by_cases h : CellIndex V A i ∧ ¬ (A.trace ∩ ball z ρ).Nonempty ∧ z ∉ points (cell V A i)
    · refine measure_mono_null (fun h hh => hh.1.1.2) ((sub_prob h1 n hA h.1 isOpen_ball).trans ?_)
      refine carpet_outside h1 n (hA.2.1 i h.1) _ isOpen_ball (Set.disjoint_left.2 fun w hw hwi => h.2.2 ?_)
      exact ball_sub_cell hB h.2.1 (ball_subset_ball (by linarith) hw) hwi (mem_ball_self hρ)
    · refine measure_mono_null (t := ∅) (fun f hh => h ⟨hh.1.1.1, hh.1.2, hh.2⟩) measure_empty
  have b3 : (gffLaw V fun _ => c) {h | (tv V c h, h) ∈ E3} ≤ ENNReal.ofReal (C * (δ / (ρ / 2)) ^ α) :=
    fibre_le h1 hV c hE3 fun A hA => by
      by_cases h : ¬ (A.trace ∩ ball z ρ).Nonempty ∧ ∃ i, z ∈ points (cell V A i)
      · obtain ⟨h0, i, hi⟩ := h
        have hix := index_of_mem hi
        have hsub : Prod.mk A ⁻¹' E3 ⊆ {f | (sub n V A f i ∩ ball z δ).Nonempty} := fun f hf => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hf : (A, f) ∈ E3)
          have : j = i := cell_unique hj.2 hi
          exact this ▸ hj.1.1.2
        refine (measure_mono hsub).trans ?_
        rw [sub_prob h1 n hA hix isOpen_ball]
        refine ih (hA.2.1 i hix) _ hδ hδρ ?_
        exact (closedBall_subset_ball (by linarith)).trans (ball_sub_cell hB h0 (mem_ball_self hρ) hi)
      · refine (le_of_eq (measure_mono_null (t := ∅) (fun f hf => ?_) measure_empty)).trans zero_le
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hf : (A, f) ∈ E3)
        exact h ⟨hj.1.2, j, hj.2⟩
  have hcover : {h | (fullCarpet (n + 1) V c h ∩ ball z δ).Nonempty} ⊆
      {h | ((tv V c h).trace ∩ ball z ρ).Nonempty} ∪ ({h | (tv V c h, h) ∈ E2} ∪ {h | (tv V c h, h) ∈ E3}) := by
    intro h hh
    by_cases hA : ((tv V c h).trace ∩ ball z ρ).Nonempty
    · exact Or.inl hA
    · right
      rcases (hit_split isOpen_ball).1 hh with ⟨w, hw, hwb⟩ | ⟨i, hi, h2⟩
      · exact absurd ⟨w, hw, ball_subset_ball (by linarith) hwb⟩ hA
      · by_cases hz : z ∈ points (cell V (tv V c h) i)
        · exact Or.inr (mem_iUnion.2 ⟨i, ⟨⟨hi, h2⟩, hA⟩, hz⟩)
        · exact Or.inl (mem_iUnion.2 ⟨i, ⟨⟨hi, h2⟩, hA⟩, hz⟩)
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_union_le _ _).trans ?_
  calc _ ≤ 0 + ENNReal.ofReal (C * (δ / (ρ / 2)) ^ α) := add_le_add b2 b3
    _ = _ := zero_add _

theorem rpow_sqrt {x a : ℝ} (hx : 0 ≤ x) : (Real.sqrt x) ^ a = x ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; ring

/-- **The power bound for `n` layers.** -/
theorem exists_bound (h1 : U6_1a) (n : ℕ) : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ Bound n C α := by
  induction n with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, fun {V} hV c z δ R hδ hR hB => ?_⟩
    have hd : Disjoint (ball z δ) (points V)ᶜ :=
      disjoint_compl_right_iff_subset.2 ((ball_subset_closedBall.trans (closedBall_subset_closedBall hR)).trans hB)
    have : {h : Fld V | (fullCarpet 0 V c h ∩ ball z δ).Nonempty} = ∅ := by
      refine eq_empty_of_forall_notMem fun h => ?_
      rintro ⟨w, hw, hwb⟩
      have hw' : w ∈ frontier (points V) := hw
      rw [(show IsOpen (points V) from V.isOpen).frontier_eq] at hw'
      exact hd.le_bot ⟨hwb, hw'.2⟩
    rw [this, measure_empty]
    exact zero_le
  | succ n ih =>
    obtain ⟨C, α, hC, hα, hb⟩ := ih
    obtain ⟨C₁, β, hC₁, hβ, hf⟩ := first_bound h1
    set γ := min α β / 2 with hγ
    have hγ0 : 0 < γ := half_pos (lt_min hα hβ)
    refine ⟨C₁ + C * 2 ^ α + 4 ^ γ, γ, by positivity, hγ0, fun {V} hV c z δ R hδ hR hB => ?_⟩
    have hR0 : 0 < R := hδ.trans_le hR
    set x := δ / R with hx
    have hx0 : 0 < x := div_pos hδ hR0
    have hx1 : x ≤ 1 := (div_le_one hR0).2 hR
    have hprob := prob_gff hV c
    by_cases h4 : R < 4 * δ
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : 1 ≤ 4 ^ γ * x ^ γ := by
        rw [← Real.mul_rpow (by norm_num) hx0.le]
        refine Real.one_le_rpow ?_ hγ0.le
        rw [hx, ← mul_div_assoc, le_div_iff₀ hR0]; linarith
      refine h5.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _))
      have : 0 ≤ C * 2 ^ α := by positivity
      linarith
    · push Not at h4
      set s := Real.sqrt x with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 hx0
      have hss : s * s = x := Real.mul_self_sqrt hx0.le
      have hs2 : s ≤ 1 / 2 := by
        have : x ≤ 1 / 4 := by rw [hx, div_le_iff₀ hR0]; linarith
        nlinarith
      have hδe : δ = s * s * R := by rw [hss, hx]; field_simp
      have hδρ : δ ≤ s * R / 2 := by rw [hδe]; nlinarith [mul_pos hs0 hR0]
      have hρR : s * R ≤ R := by nlinarith
      have hB' : ball z (s * R) ⊆ points V :=
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hρR)).trans hB
      refine (step_measure h1 hb hV c hδ hδρ hB').trans ?_
      refine (add_le_add (hf hV c (mul_pos hs0 hR0) hρR hB) le_rfl).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : s * R / R = s := by field_simp
      have e2 : δ / (s * R / 2) = 2 * s := by rw [hδe]; field_simp
      rw [e1, e2, Real.mul_rpow (by norm_num) hs0.le, hs, rpow_sqrt hx0.le, rpow_sqrt hx0.le]
      have i1 : x ^ (β / 2) ≤ x ^ γ :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by rw [hγ]; linarith [min_le_right α β])
      have i2 : x ^ (α / 2) ≤ x ^ γ :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by rw [hγ]; linarith [min_le_left α β])
      have i3 : 0 ≤ (4 : ℝ) ^ γ * x ^ γ := by positivity
      have i4 : C₁ * x ^ (β / 2) ≤ C₁ * x ^ γ := mul_le_mul_of_nonneg_left i1 hC₁.le
      have i5 : C * 2 ^ α * x ^ (α / 2) ≤ C * 2 ^ α * x ^ γ := mul_le_mul_of_nonneg_left i2 (by positivity)
      calc C₁ * x ^ (β / 2) + C * (2 ^ α * x ^ (α / 2)) = C₁ * x ^ (β / 2) + C * 2 ^ α * x ^ (α / 2) := by ring
        _ ≤ (C₁ + C * 2 ^ α + 4 ^ γ) * x ^ γ := by nlinarith

end CriticalFK.P202
