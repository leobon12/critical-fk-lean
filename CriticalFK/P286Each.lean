import CriticalFK.P286Law

/-! P286, 28: what holds almost surely for all beads holds for almost every bead (the property need not be measurable). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

/-- A null rectangle. -/
theorem ae_right {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [SFinite ν] {q : A → Prop} {p : B → Prop}
    (hq : μ {a | q a} ≠ 0) (h : ∀ᵐ x ∂μ.prod ν, q x.1 → p x.2) : ∀ᵐ b ∂ν, p b := by
  have h1 : μ.prod ν ({a | q a} ×ˢ {b | ¬ p b}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    exact fun h2 => hx.2 (h2 hx.1)
  rw [Measure.prod_prod] at h1
  exact ae_iff.2 ((mul_eq_zero.1 h1).resolve_left hq)

variable {X Y : Type} [MeasurableSpace X] [Inhabited X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]

/-- The first point of each block. -/
theorem each_block (μ : Measure X) [SFinite μ] (κ : Measure Y) [IsProbabilityMeasure κ] {p : X × Y → Prop}
    (h : ∀ᵐ x ∂(poissonSeq μ).prod (Measure.infinitePi fun _ : ℕ => κ), ∀ i y, x.1 i = some y → p (y, x.2 i)) (k : ℕ) :
    ∀ᵐ q ∂(sfiniteSeq μ k).prod κ, p q := by
  by_cases h0 : sfiniteSeq μ k univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  have hf : sfiniteSeq μ k univ ≠ ⊤ := measure_ne_top _ _
  let i := Nat.pair k 0
  have e1 : (poissonSeq μ).prod (Measure.infinitePi fun _ : ℕ => κ) =
      ((poissonSample μ).prod (Measure.infinitePi fun _ : ℕ => κ)).map (Prod.map samplePoints id) := by
    rw [← Measure.map_prod_map _ _ measurable_samplePoints measurable_id, Measure.map_id]; rfl
  rw [e1] at h
  have h1 := ae_of_ae_map (measurable_samplePoints.prodMap measurable_id).aemeasurable h
  let D : PoissonSample X × (ℕ → Y) → (ℕ × X) × Y := Prod.map (fun ω => ((ω k).1, (ω k).2 0)) fun c => c i
  have mD₁ : Measurable fun ω : PoissonSample X => ((ω k).1, (ω k).2 0) :=
    (measurable_pi_apply k).fst.prodMk ((measurable_pi_apply 0).comp (measurable_pi_apply k).snd)
  have mD : Measurable D := mD₁.prodMap (measurable_pi_apply i)
  have h2 : ∀ᵐ x ∂(poissonSample μ).prod (Measure.infinitePi fun _ : ℕ => κ), 0 < (D x).1.1 → p ((D x).1.2, (D x).2) := by
    filter_upwards [h1] with x hx hN
    refine hx i _ ?_
    show samplePoints x.1 (Nat.pair k 0) = _
    unfold samplePoints
    simp only [Nat.unpair_pair]
    exact ite_eq_left hN
  have h3 := P284.ae_push' (p := fun y : (ℕ × X) × Y => 0 < y.1.1 → p (y.1.2, y.2)) mD h2
  let π := poissonMeasure (sfiniteSeq μ k univ).toNNReal
  have e2 : ((poissonSample μ).prod (Measure.infinitePi fun _ : ℕ => κ)).map D = (π.prod (prb (sfiniteSeq μ k))).prod κ := by
    rw [← Measure.map_prod_map _ _ mD₁ (measurable_pi_apply i), Measure.infinitePi_map_eval]
    congr 1
    have e3 : (fun ω : PoissonSample X => ((ω k).1, (ω k).2 0)) = (Prod.map id fun f : ℕ → X => f 0) ∘ fun ω => ω k := rfl
    rw [e3, ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply 0)) (measurable_pi_apply k)]
    unfold poissonSample
    rw [Measure.infinitePi_map_eval, ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, Measure.infinitePi_map_eval]
  rw [e2] at h3
  have h4 : ∀ᵐ y ∂π.prod ((prb (sfiniteSeq μ k)).prod κ), 0 < y.1 → p y.2 := by
    have := P284.ae_push' (p := fun y : ℕ × X × Y => 0 < y.1 → p y.2) (MeasurableEquiv.prodAssoc (α := ℕ) (β := X) (γ := Y)).measurable h3
    rwa [Measure.prodAssoc_prod] at this
  have h5 : π {n | 0 < n} ≠ 0 := fun h => by
    have h6 : 0 < π.real {(1 : ℕ)} := poissonMeasure_real_singleton_pos (1 : ℕ) (ENNReal.toNNReal_pos h0 hf)
    have h7 : π {(1 : ℕ)} = 0 := measure_mono_null (fun n hn => by rw [mem_singleton_iff.1 hn]; exact Nat.one_pos) h
    rw [measureReal_def, h7] at h6
    exact lt_irrefl _ h6
  have h8 := ae_right h5 h4
  have e4 : prb (sfiniteSeq μ k) = (sfiniteSeq μ k univ)⁻¹ • sfiniteSeq μ k := ite_eq_right (not_or.2 ⟨h0, hf⟩)
  rw [e4, Measure.prod_smul_left] at h8
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hf)).1 h8

/-- **All marks.** -/
theorem each (ν : Measure X) [SigmaFinite ν] (κ : Measure Y) [IsProbabilityMeasure κ] {p : X × Y → Prop}
    (h : ∀ᵐ x ∂(poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)).prod (Measure.infinitePi fun _ : ℕ => κ),
      ∀ i l y, x.1 i = some (l, y) → p (y, x.2 i)) : ∀ᵐ q ∂ν.prod κ, p q := by
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod ν
  have h1 : ∀ k, ∀ᵐ q ∂(sfiniteSeq μ k).prod κ, p (q.1.2, q.2) :=
    each_block μ κ (p := fun q => p (q.1.2, q.2)) (h.mono fun x hx i y hy => hx i y.1 y.2 hy)
  have h2 : ∀ᵐ q ∂μ.prod κ, p (q.1.2, q.2) := by
    rw [← sum_sfiniteSeq μ, Measure.prod_sum_left]
    exact Measure.ae_sum_iff.2 h1
  have h3 := P284.ae_push' (p := fun y : ℝ × X × Y => True → p y.2) (MeasurableEquiv.prodAssoc (α := ℝ) (β := X) (γ := Y)).measurable
    (h2.mono fun q hq _ => hq)
  rw [Measure.prodAssoc_prod] at h3
  refine ae_right (q := fun _ => True) ?_ h3
  simp

end CriticalFK.P286
