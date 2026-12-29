import CriticalFK.P88Class

/-! P88, part I: two boundary measures without atoms, which agree through a real Möbius
map on all small intervals away from its poles, have the same image on the circle. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

variable {a b c d : ℝ}

/-- The regular points. -/
def okSet (a b c d : ℝ) : Set ℝ := {x | x ≠ 0 ∧ c * x + d ≠ 0 ∧ a * x + b ≠ 0}

theorem open_ok : IsOpen (okSet a b c d) :=
  (isOpen_ne_fun continuous_id continuous_const).inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const))

theorem cayley_ne_one (x : ℝ) : S04.cayley x ≠ 1 := fun h => by
  have h0 : (x:ℂ) + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  unfold S04.cayley at h
  rw [div_eq_one_iff_eq h0] at h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The regular points of the matrix are regular for the automorphism. -/
theorem reg_of_ok (hdet : a * d - b * c = 1) {x : ℝ} (hx : x ∈ okSet a b c d) : Reg (ofMat hdet) x := by
  have h := ofMat_edge hdet hx.2.1
  refine ⟨by rw [h]; exact cayley_ne_one _, ?_⟩
  rw [h, ← cayley_zero, ← Complex.ofReal_zero]
  exact fun e => div_ne_zero hx.2.2 hx.2.1 (cayley_inj e)

theorem zero_line {ν : Measure ℝ} (hν : ∀ x, ν {x} = 0) {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) : ν {x | p * x + q = 0} = 0 := by
  by_cases hp : p = 0
  · have : {x : ℝ | p * x + q = 0} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hp, zero_mul, zero_add]
      exact h.resolve_left (not_not.2 hp)
    rw [this, measure_empty]
  · refine measure_mono_null (fun x hx => ?_) (hν (-q / p))
    have hx : p * x + q = 0 := hx
    rw [mem_singleton_iff, eq_div_iff hp]; linarith

theorem same_image (hdet : a * d - b * c = 1) {ν ν' : Measure ℝ} (h0 : ∀ x, ν {x} = 0) (h0' : ∀ x, ν' {x} = 0)
    (h : ∀ p q : ℚ, Ioo (p:ℝ) q ⊆ okSet a b c d → ∀ B ⊆ Ioo (p:ℝ) q, MeasurableSet B →
      ν' B = ν ((fun x => (a * x + b) / (c * x + d)) '' B)) :
    ν'.map (fun x : ℝ => autMap (ofMat hdet) (S04.cayley x)) = ν.map fun x : ℝ => S04.cayley x := by
  let φ : ℝ → ℝ := fun x => (a * x + b) / (c * x + d)
  let ψ : ℝ → ℝ := fun y => (d * y - b) / (-c * y + a)
  have mψ : Measurable ψ := by fun_prop
  have mD : MeasurableSet (okSet a b c d) := open_ok.measurableSet
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have hdb : d ≠ 0 ∨ -b ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, neg_eq_zero.1 h.2] at hdet; simp at hdet
  -- the inverse on the regular points
  have h1 : ∀ x ∈ okSet a b c d, ψ (φ x) = x := fun x hx => by
    have hq := hx.2.1
    have e1 : d * φ x - b = x / (c * x + d) := by
      show d * ((a * x + b) / (c * x + d)) - b = _
      rw [← mul_div_assoc, div_sub' hq]; congr 1; linear_combination x * hdet
    have e2 : -c * φ x + a = 1 / (c * x + d) := by
      show -c * ((a * x + b) / (c * x + d)) + a = _
      rw [← mul_div_assoc, div_add' _ _ _ hq]; congr 1; linear_combination hdet
    show (d * φ x - b) / (-c * φ x + a) = x
    rw [e1, e2, div_div_div_cancel_right₀ hq, div_one]
  have h2 : ∀ y, -c * y + a ≠ 0 → φ (ψ y) = y ∧ c * ψ y + d ≠ 0 ∧ a * ψ y + b = y / (-c * y + a) := fun y hy => by
    have e1 : a * ψ y + b = y / (-c * y + a) := by
      show a * ((d * y - b) / (-c * y + a)) + b = _
      rw [← mul_div_assoc, div_add' _ _ _ hy]; congr 1; linear_combination y * hdet
    have e2 : c * ψ y + d = 1 / (-c * y + a) := by
      show c * ((d * y - b) / (-c * y + a)) + d = _
      rw [← mul_div_assoc, div_add' _ _ _ hy]; congr 1; linear_combination hdet
    refine ⟨?_, by rw [e2]; exact one_div_ne_zero hy, e1⟩
    show (a * ψ y + b) / (c * ψ y + d) = y
    rw [e1, e2, div_div_div_cancel_right₀ hy, div_one]
  have h3 : ∀ B ⊆ okSet a b c d, ψ ⁻¹' B = φ '' B := fun B hB => by
    ext y
    constructor
    · intro hy
      have hy0 : -c * y + a ≠ 0 := fun h0 => (hB hy).1 (by show (d * y - b) / (-c * y + a) = 0; rw [h0, div_zero])
      exact ⟨ψ y, hy, (h2 y hy0).1⟩
    · rintro ⟨x, hx, rfl⟩
      show ψ (φ x) ∈ B
      rw [h1 x (hB hx)]; exact hx
  -- the two measures agree on the regular points
  have h4 : ν'.restrict (okSet a b c d) = (ν.map ψ).restrict (okSet a b c d) := by
    let ι := {r : ℚ × ℚ // Ioo (r.1:ℝ) r.2 ⊆ okSet a b c d}
    have hU : okSet a b c d = ⋃ i : ι, Ioo (i.1.1:ℝ) i.1.2 := by
      refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun i => i.2)
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 open_ok x hx
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
      refine mem_iUnion.2 ⟨⟨(p, q), fun z hz => hb ?_⟩, hp2, hq1⟩
      rw [Real.ball_eq_Ioo]; exact ⟨hp1.trans hz.1, hz.2.trans hq2⟩
    rw [hU, Measure.restrict_iUnion_congr]
    intro i
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.map_apply mψ (hA.inter measurableSet_Ioo),
      h3 _ (inter_subset_right.trans i.2)]
    exact h i.1.1 i.1.2 i.2 _ inter_subset_right (hA.inter measurableSet_Ioo)
  have h5 : ν' (okSet a b c d)ᶜ = 0 := by
    refine measure_mono_null (t := {0} ∪ ({x | c * x + d = 0} ∪ {x | a * x + b = 0})) (fun x hx => ?_)
      (measure_union_null (h0' 0) (measure_union_null (zero_line h0' hcd) (zero_line h0' hab)))
    by_contra hn
    simp only [mem_union, not_or] at hn
    exact hx ⟨hn.1, hn.2.1, hn.2.2⟩
  have h6 : ν (φ '' okSet a b c d)ᶜ = 0 := by
    refine measure_mono_null (t := {0} ∪ ({x | -c * x + a = 0} ∪ {x | d * x + -b = 0})) (fun y hy => ?_)
      (measure_union_null (h0 0) (measure_union_null (zero_line h0 (by rw [neg_ne_zero]; exact hac.symm)) (zero_line h0 hdb)))
    by_contra hn
    simp only [mem_union, not_or] at hn
    have hy1 : -c * y + a ≠ 0 := hn.2.1
    have hy2 : d * y - b ≠ 0 := by rw [sub_eq_add_neg]; exact hn.2.2
    obtain ⟨e1, e2, e3⟩ := h2 y hy1
    exact hy ⟨ψ y, ⟨div_ne_zero hy2 hy1, e2, by rw [e3]; exact div_ne_zero hn.1 hy1⟩, e1⟩
  have mf : Measurable fun x : ℝ => autMap (ofMat hdet) (S04.cayley x) := (measurable_autMap _).comp measurable_circleMap
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply mf hA, Measure.map_apply measurable_circleMap hA]
  set T := (fun x : ℝ => autMap (ofMat hdet) (S04.cayley x)) ⁻¹' A
  have mT : MeasurableSet T := mf hA
  calc ν' T = ν' (T ∩ okSet a b c d) := (measure_inter_conull h5).symm
    _ = ν (φ '' (T ∩ okSet a b c d)) := by
        have h7 := congrArg (fun μ : Measure ℝ => μ T) h4
        simp only [Measure.restrict_apply mT] at h7
        rw [h7, Measure.map_apply mψ (mT.inter mD), h3 _ inter_subset_right]
    _ = ν ((fun x : ℝ => S04.cayley x) ⁻¹' A ∩ φ '' okSet a b c d) := by
        congr 1
        have key : ∀ x ∈ okSet a b c d, autMap (ofMat hdet) (S04.cayley x) = S04.cayley (φ x) := fun x hx => ofMat_edge hdet hx.2.1
        ext y
        constructor
        · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
          refine ⟨?_, x, hxD, rfl⟩
          show S04.cayley (φ x) ∈ A
          rw [← key x hxD]; exact hx
        · rintro ⟨hy, x, hxD, rfl⟩
          refine ⟨x, ⟨?_, hxD⟩, rfl⟩
          show autMap (ofMat hdet) (S04.cayley x) ∈ A
          rw [key x hxD]; exact hy
    _ = ν ((fun x : ℝ => S04.cayley x) ⁻¹' A) := measure_inter_conull h6

end CriticalFK.P88
