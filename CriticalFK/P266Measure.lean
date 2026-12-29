import CriticalFK.ST4Finite
import CriticalFK.P191AreaMarks
import CriticalFK.P191FiniteNonempty
import CriticalFK.P70
import CriticalFK.P84Region

/-! P266: the measure clauses of the finite setup. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P266
open ST1

/-! The number of loops does not depend on the labels. -/

theorem component_card {α β : Type} [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableEq α] [DecidableEq β]
    (e : G ≃g H) : Fintype.card G.ConnectedComponent = Fintype.card H.ConnectedComponent :=
  Fintype.card_congr e.connectedComponentEquiv

def relationIso {α β : Type} {r : α → α → Prop} {s : β → β → Prop} (p : α ≃ β)
    (h : ∀ a b, r a b ↔ s (p a) (p b)) : relationGraph r ≃g relationGraph s where
  toEquiv := p
  map_rel_iff' := by
    intro a b
    change (p a ≠ p b ∧ (s (p a) (p b) ∨ s (p b) (p a))) ↔ (a ≠ b ∧ (r a b ∨ r b a))
    rw [← h, ← h, p.injective.ne_iff]

theorem k_perm {n : ℕ+} {σ τ : Rotation n} {A B : Finset (Edge n)} (p : Equiv.Perm (Dart n))
    (he : ∀ d, p (edgeFlip n d) = edgeFlip n (p d)) (hv : ∀ d, p (σ d) = τ (p d))
    (ha : ∀ d, d.1 ∈ A ↔ (p d).1 ∈ B) : k σ A = k τ B := by
  apply component_card
  apply relationIso p
  intro a b
  rw [← hv, ← he, p.injective.eq_iff, p.injective.eq_iff, ← ha]

theorem ell_isom {n : ℕ+} {x y : Decorated n} (h : Isom x y) :
    ell x.1.val x.2 = ell y.1.val y.2 := by
  obtain ⟨p, -, he, hv, ha⟩ := h
  unfold ell
  rw [k_perm p he hv ha, k_perm (σ := faceRotation x.1.val) (τ := faceRotation y.1.val)
    (A := dualEdges x.2) (B := dualEdges y.2) p he ?_ ?_]
  · intro d
    have hs : ∀ d, p (x.1.val.symm d) = y.1.val.symm (p d) := by
      intro d
      apply y.1.val.injective
      rw [← hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [faceRotation, Equiv.Perm.mul_apply, hs, he]
  · intro d
    simp only [dualEdges, Finset.mem_compl, ha]

theorem classWeight_mk {n : ℕ+} (x : Decorated n) :
    FiniteModel.classWeight (Quotient.mk (mapSetoid n) x) = 2 ^ ell x.1.val x.2 := by
  unfold FiniteModel.classWeight weight representative
  rw [ell_isom (Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid n) x)))]

theorem partition_ne_zero (n : ℕ+) : FiniteModel.partitionFunction n ≠ 0 := by
  have x : F n := Quotient.mk (mapSetoid n) (⟨P191.starRotation n, P191.star_planar n⟩, ∅)
  have h1 : 0 < FiniteModel.classWeight x := by
    unfold FiniteModel.classWeight weight; positivity
  exact (h1.trans_le (Finset.single_le_sum (f := FiniteModel.classWeight) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x))).ne'

/-! The area of a flag. -/

theorem corner_line_null (i : Fin 3) : triangleArea {p | barycentric p i = 0} = 0 := by
  have hs : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have key : ∀ (a b c : ℝ), (a ≠ 0 ∨ b ≠ 0) →
      (∀ p : Triangle, barycentric p i = 0 → a * (triangleCoordinate p).re + b * (triangleCoordinate p).im = c) →
      triangleArea {p | barycentric p i = 0} = 0 := by
    intro a b c hab h
    have h0 : (volume : Measure ℂ) (triangleCoordinate '' {p | barycentric p i = 0}) = 0 :=
      measure_mono_null (t := {z | a * z.re + b * z.im = c}) ?_ (P84.line_null a b c hab)
    · rw [P84.triangleArea_apply, h0, mul_zero]
    rintro _ ⟨p, hp, rfl⟩
    exact h p hp
  fin_cases i
  · refine key 1 ((Real.sqrt 3 / 2)⁻¹ / 2) 1 (Or.inl one_ne_zero) fun p hp => ?_
    have hp' : 1 - p.val.1 - p.val.2 = 0 := hp
    rw [P84.coordinate_re, P84.coordinate_im]
    field_simp
    linarith
  · refine key 1 (-(Real.sqrt 3 / 2)⁻¹ / 2) 0 (Or.inl one_ne_zero) fun p hp => ?_
    have hp' : p.val.1 = 0 := hp
    rw [P84.coordinate_re, P84.coordinate_im, hp']
    field_simp
    ring
  · refine key 0 1 0 (Or.inr one_ne_zero) fun p hp => ?_
    have hp' : p.val.2 = 0 := hp
    rw [P84.coordinate_re, P84.coordinate_im, hp']
    ring

theorem inclusion_interior {n : ℕ+} {σ : Rotation n} {t u : ST1.Flag n} {p q : Triangle}
    (h : flagInclusion σ t p = flagInclusion σ u q) (hp : ∀ i, barycentric p i ≠ 0) : t = u := by
  have h1 : ∀ x y : ST1.Flag n × Triangle, Relation.EqvGen (FlagGluing σ) x y →
      x.2 = y.2 ∧ ((∀ i, barycentric x.2 i ≠ 0) → x.1 = y.1) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨rfl, fun h => (h i hi).elim⟩
    | refl x => exact ⟨rfl, fun _ => rfl⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1 ▸ h)).symm⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1 ▸ h))⟩
  exact (h1 _ _ (Quotient.exact h)).2 hp

theorem area_flag {n : ℕ+} (σ : Rotation n) (t : ST1.Flag n) :
    ST1.area σ (range (flagInclusion σ t)) = (4 * (n : ℝ≥0∞))⁻¹ := by
  have := P70.flagSphere_t2 σ
  rw [P84.area_apply σ (isCompact_range (P84.inclusion_continuous σ t)).measurableSet,
    Finset.sum_eq_single t]
  · rw [preimage_range, measure_univ, mul_one]
  · intro u _ hu
    refine measure_mono_null (t := ⋃ i : Fin 3, {p | barycentric p i = 0}) ?_
      (measure_iUnion_null corner_line_null)
    rintro p ⟨q, hq⟩
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hn
    exact hu (inclusion_interior hq.symm hn)
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem markMeasure_map {n : ℕ+} (σ : Rotation n) :
    (markMeasure σ).map Subtype.val = markProduct σ := by
  have hm := P191.markTriple_measurableSet σ
  have he : MeasurableEmbedding (Subtype.val : MarkTriple σ → Fin 3 → FlagSphere σ) :=
    MeasurableEmbedding.subtype_coe hm
  refine (he.map_comap (markProduct σ)).trans ?_
  apply Measure.restrict_eq_self_of_ae_mem
  exact (P191.markProduct_distinct σ).mono fun p hp => ⟨⟨p, hp⟩, rfl⟩

/-! The sample law. -/

theorem measurable_sigmaMk {n : ℕ+} (c : F n) : Measurable
    (fun x : MarkTriple (representative c).1.val => (⟨c, x⟩ : ST4.Sample n)) :=
  fun s hs => by
    have h : MeasurableSet[⨅ c, MeasurableSpace.map (Sigma.mk c) inferInstance] s := hs
    rw [MeasurableSpace.measurableSet_iInf] at h
    exact h c

theorem weights_sum (n : ℕ+) : ∑ c : F n,
    ((FiniteModel.classWeight c : ℝ≥0∞) / FiniteModel.partitionFunction n) = 1 := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast partition_ne_zero n) (ENNReal.natCast_ne_top _)

theorem sampleMeasure_probability (n : ℕ+) : IsProbabilityMeasure (ST4.sampleMeasure n) := by
  constructor
  unfold ST4.sampleMeasure
  rw [Measure.finsetSum_apply, ← weights_sum n]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_sigmaMk c) MeasurableSet.univ, preimage_univ,
    measure_univ, smul_eq_mul, mul_one]

theorem measurable_class {n : ℕ+} : Measurable (Sigma.fst : ST4.Sample n → F n) := by
  intro s _
  change MeasurableSet[⨅ c, MeasurableSpace.map (Sigma.mk c) inferInstance] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro c
  change MeasurableSet {_x : MarkTriple (representative c).1.val | c ∈ s}
  exact MeasurableSet.const _

theorem sampleMeasure_fst (n : ℕ+) :
    (ST4.sampleMeasure n).map Sigma.fst = FiniteModel.finiteModelMeasure n := by
  ext s hs
  rw [Measure.map_apply measurable_class hs]
  unfold ST4.sampleMeasure FiniteModel.finiteModelMeasure
  rw [Measure.finsetSum_apply, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply (measurable_sigmaMk c) (measurable_class hs),
    Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, ← mul_assoc,
    mul_comm (FiniteModel.partitionFunction n : ℝ≥0∞)⁻¹]
  congr 1
  by_cases h : c ∈ s
  · rw [indicator_of_mem h, Pi.one_apply]
    convert measure_univ (μ := markMeasure (representative c).1.val)
    ext x; exact iff_of_true h trivial
  · rw [indicator_of_notMem h]
    convert measure_empty (μ := markMeasure (representative c).1.val)
    ext x; exact iff_of_false h id

theorem finiteModel_atom (n : ℕ+) (s : Decorated n) :
    FiniteModel.finiteModelMeasure n {Quotient.mk (mapSetoid n) s} =
      (2 : ℝ≥0∞) ^ ell s.1.val s.2 / FiniteModel.partitionFunction n := by
  unfold FiniteModel.finiteModelMeasure
  rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_single (Quotient.mk (mapSetoid n) s)]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, smul_eq_mul, mul_one,
      classWeight_mk, div_eq_mul_inv, mul_comm]
    push_cast; rfl
  · intro c _ hc
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_notMem (by simpa using hc), smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem FiniteMeasureFacts_holds : ST4.FiniteMeasureFacts :=
  ⟨fun _ M => ⟨inferInstance, area_flag M.val, fun x => measure_singleton x, markMeasure_map M.val,
      inferInstance⟩,
    fun n => ⟨sampleMeasure_probability n, sampleMeasure_fst n⟩, finiteModel_atom⟩

#print axioms FiniteMeasureFacts_holds
end CriticalFK.P266
