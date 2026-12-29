import CriticalFK.P723Collar
import CriticalFK.P626PlanDefs

/-! P723 (3): covariance of the length in every collar of a field on the punctured disk
whose length is regular for two opposite cuts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Real

namespace CriticalFK.P723
open S49 P603 P626

theorem meas_pre {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set X} (hS : MeasurableSet S) {f : X → ℂ} (hf : ContinuousOn f S) {A : Set ℂ}
    (hA : MeasurableSet A) : MeasurableSet (f ⁻¹' A ∩ S) := by
  have hm := (hf.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hS) hA
  have he : f ⁻¹' A ∩ S = (S.piecewise f fun _ => 0) ⁻¹' A ∩ S := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [he]
  exact hm.inter hS

/-- The physical length of a set, read on the angles. -/
theorem circle_apply {r : ℝ} (h : Fld (ringWin r)) {f : ℂ → ℂ}
    (hf : ContinuousOn f S04.boundaryCircle) {A : Set ℂ} (hA : MeasurableSet A) :
    ((circleLen 2 h).map f) A = ENNReal.ofReal (S04.boundaryScale 2) *
      S04.boundaryCritical (slab r) Jc (chg 2 (slab r) E h) {x : ℝ | x ∈ Jc ∧ f (E x) ∈ A} := by
  let μ := S04.boundaryCritical (slab r) Jc (chg 2 (slab r) E h)
  have me : Measurable fun x : ℝ => E x := (continuous_E.comp Complex.continuous_ofReal).measurable
  have hl : circleLen 2 h = ENNReal.ofReal (S04.boundaryScale 2) • μ.map (fun x : ℝ => E x) := by
    unfold circleLen S04.boundaryInitial
    rw [ite_eq_left rfl]
    rfl
  have h0 : μ Jcᶜ = 0 := (P62.Boundary.selected_local Jc P291.sq (chg 2 (slab r) E h)).1
  rw [Measure.map_apply_of_aemeasurable
    (P625.aem_supported P88.meas_circle (P625.length_supported h) hf) hA,
    ← measure_inter_conull (P625.length_supported h), hl, Measure.smul_apply,
    Measure.map_apply me (meas_pre P88.meas_circle hf hA), smul_eq_mul, ← measure_inter_conull h0]
  congr 2
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩, hJ⟩; exact ⟨hJ, hx⟩
  · rintro ⟨hJ, hx⟩; exact ⟨⟨hx, norm_Er x⟩, hJ⟩

variable {s : ℝ} {χ : ℂ → ℂ} {ρ : ℂ}

theorem logChart_real (H : P613.Collar s χ) (hρ : ‖ρ‖ = 1) (x : ℝ) :
    E (logEdge χ ρ x : ℂ) = turned χ ρ x := by
  have h := Complex.norm_mul_exp_arg_mul_I (turned χ ρ x)
  rw [turned_norm H hρ x, Complex.ofReal_one, one_mul] at h
  rw [E, mul_comm]
  exact h

theorem collar_piece (H : P613.Collar s χ) (hχ : χ '' S04.boundaryCircle = S04.boundaryCircle)
    (hρ : ‖ρ‖ = 1) {k : PField} (hg : BoundaryGood (chg 2 pWin (fun z => ρ * z) k))
    (hG : BoundaryGood (chg 2 (ringWin s) χ k)) {A : Set ℂ} (hA : MeasurableSet A)
    (h1 : -ρ ∉ A) (h2 : χ (-1) ∉ A) :
    ((circleLen 2 (chg 2 (ringWin s) χ k)).map χ) A =
      ((circleLen 2 (chg 2 pWin (fun z => ρ * z) k)).map fun z => ρ * z) A := by
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.1 (by rw [hρ]; norm_num)
  rw [circle_apply _ (H.cont.mono subset_union_right) hA,
    circle_apply _ (by fun_prop) hA]
  congr 1
  set B : Set ℝ := {x : ℝ | x ∈ Jc ∧ χ (E x) ∈ A}
  have hB : B ⊆ pieceJ χ ρ := fun x hx => ⟨hx.1, fun he => h1 (by
    have : χ (E x) = -ρ := by
      have he' := (div_eq_iff hρ0).1 he
      rw [he']; ring
    exact this ▸ hx.2)⟩
  have hBm : MeasurableSet B := by
    have hc : Continuous fun x : ℝ => χ (E x) := by
      have := turned_real (ρ := 1) H
      simpa only [turned, div_one] using this
    exact isOpen_Ioo.measurableSet.inter (hc.measurable hA)
  have hsub : pieceW H ρ ≤ slab s := fun z hz => hz.1
  have hl := P291.crit_eq (piece_open H) (P62.Boundary.limit_restrict hsub (piece_flat H hρ)
    (fun x hx => hx.1) (P291.CG.spec isOpen_Ioo hG) (P291.CG.event hG))
  have hB' : S04.boundaryCritical (slab s) Jc (chg 2 (slab s) E (chg 2 (ringWin s) χ k)) B =
      S04.boundaryCritical (pieceW H ρ) (pieceJ χ ρ)
        (restrictField (pieceW H ρ) (stripF s χ k)) B := by
    rw [stripF, hl, Measure.restrict_eq_self _ hB]
    rfl
  rw [hB', ← piece_field H hρ k]
  refine ((P291.cg_chart P603.flat_J hg (piece_chart H hρ)).2 B hB hBm).trans ?_
  change S04.boundaryCritical (slab 0) Jc _ _ = S04.boundaryCritical (slab 0) Jc _ _
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((piece_chart H hρ).2.2 x (hB hx)).1, ?_⟩
    rw [logChart_real H hρ, turned, mul_div_cancel₀ _ hρ0]
    exact hx.2
  · rintro ⟨hy, hyA⟩
    have hm : ρ * E y ∈ S04.boundaryCircle := by
      change ‖ρ * E y‖ = 1
      rw [norm_mul, hρ, norm_Er, one_mul]
    rw [← hχ] at hm
    obtain ⟨w, hw, he⟩ := hm
    have hw1 : w ≠ -1 := fun h => h2 (by rw [← h, he]; exact hyA)
    have hw' : w ∈ (fun x : ℝ => E x) '' Jc := by rw [P625.angle_image]; exact ⟨hw, hw1⟩
    obtain ⟨x, hx, rfl⟩ := hw'
    refine ⟨x, ⟨hx, by change χ (E x) ∈ A; rw [he]; exact hyA⟩, ?_⟩
    have ht : turned χ ρ x = E y := by
      change χ (E x) / ρ = E y
      rw [he, mul_div_cancel_left₀ _ hρ0]
    have hj : logEdge χ ρ x ∈ Jc := ((piece_chart H hρ).2.2 x ⟨hx, by
      rw [ht]; exact (P625.angle_mem hy).2⟩).1
    have hh := E_inj (z := (logEdge χ ρ x : ℂ)) (v := (y : ℂ))
      (by simpa using abs_lt.2 hj) (by simpa using abs_lt.2 hy)
      ((logChart_real H hρ x).trans ht)
    exact Complex.ofReal_injective hh

/-- **The length in a collar** of a field which is regular for the cuts at -1 and at 1. -/
theorem collar_length (H : P613.Collar s χ) (hχ : χ '' S04.boundaryCircle = S04.boundaryCircle)
    {k : PField} (h1 : RegularLength (chg 2 pWin (fun z => (1 : ℂ) * z) k))
    (h2 : RegularLength (chg 2 pWin (fun z => (-1 : ℂ) * z) k)) :
    (circleLen 2 (chg 2 (ringWin s) χ k)).map χ = circleLen 2 k := by
  have hG := collar_good H h1.1 h2.1
  have hid : chg 2 pWin (fun z => (1 : ℂ) * z) k = k := by
    have : (fun z : ℂ => (1 : ℂ) * z) = id := by funext z; simp
    rw [this]; exact chg_id 2 k
  have hidm : (circleLen 2 (chg 2 pWin (fun z => (1 : ℂ) * z) k)).map (fun z : ℂ => 1 * z) =
      circleLen 2 k := by
    rw [hid]; simp only [one_mul]; exact Measure.map_id'
  have a1 (z : ℂ) : circleLen 2 k {z} = 0 := by
    have := h1.2.2.2.2.2.1 z
    rwa [hid] at this
  set M := (circleLen 2 (chg 2 (ringWin s) χ k)).map χ
  have m1 : M {χ (-1)} = 0 := by
    change ((circleLen 2 (chg 2 (ringWin s) χ k)).map χ) _ = 0
    rw [circle_apply _ (H.cont.mono subset_union_right) (measurableSet_singleton _)]
    have he : {x : ℝ | x ∈ Jc ∧ χ (E x) ∈ ({χ (-1)} : Set ℂ)} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx he
      exact (P625.angle_mem hx).2 (H.inj (Or.inr (norm_Er x))
        (Or.inr (show ‖(-1 : ℂ)‖ = 1 by simp)) he)
    rw [he, measure_empty, mul_zero]
  have m2 : M {-1} = 0 := by
    by_cases hc : χ (-1) = -1
    · rw [← hc]; exact m1
    · change ((circleLen 2 (chg 2 (ringWin s) χ k)).map χ) _ = 0
      rw [collar_piece H hχ (ρ := -1) (by simp) h2.1 hG (measurableSet_singleton _)
        (by norm_num) hc, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      have he : (fun z : ℂ => -1 * z) ⁻¹' {-1} = {1} := by
        ext z; simp
      rw [he]
      exact h2.2.2.2.2.2.1 1
  have hS : M ({-1, χ (-1)} : Set ℂ) = 0 := by
    rw [insert_eq]; exact measure_union_null m2 m1
  have hS' : circleLen 2 k ({-1, χ (-1)} : Set ℂ) = 0 := by
    rw [insert_eq]; exact measure_union_null (a1 _) (a1 _)
  ext A hA
  rw [← measure_sdiff_null hS, ← measure_sdiff_null (μ := circleLen 2 k) hS']
  have hAm : MeasurableSet (A \ ({-1, χ (-1)} : Set ℂ)) := hA.diff (by measurability)
  have hh := collar_piece H hχ (ρ := 1) (by simp) h1.1 hG hAm (fun h => h.2 (Or.inl rfl))
    (fun h => h.2 (Or.inr rfl))
  rw [hidm] at hh
  exact hh

end CriticalFK.P723
#print axioms CriticalFK.P723.collar_length
