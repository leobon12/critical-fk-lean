import CriticalFK.P192Cutoffs
import CriticalFK.P192Count

/-! P192: the qualifying marks of the limiting sphere, read measurably. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

/-- Qualifying loops, with a Borel version `L` of the length. -/
def limEvent (L : ST2.State × Loop → ℝ) (a b δ : ℝ) : Set (SphereSample × Loop) :=
  {q | a ≤ L (q.1.1.1, q.2) ∧ L (q.1.1.1, q.2) ≤ b ∧
    δ < S08.sideArea (q.1.1.1, q.2, false) ∧ δ < S08.sideArea (q.1.1.1, q.2, true)}

def limSet (L : ST2.State × Loop → ℝ) (a b δ : ℝ) : Set SphereMarked :=
  {z | (z.1, z.2.1) ∈ limEvent L a b δ}

def limWindow (L : ST2.State × Loop → ℝ) (a b : ℝ) : Set SphereMarked :=
  {z | a ≤ L (z.1.1.1, z.2.1) ∧ L (z.1.1.1, z.2.1) ≤ b}

variable {L : ST2.State × Loop → ℝ}

theorem measurableSet_limEvent (hL : Measurable L) (a b δ : ℝ) :
    MeasurableSet (limEvent L a b δ) := by
  have h1 : Measurable (fun q : SphereSample × Loop => L (q.1.1.1, q.2)) := hL.comp (by fun_prop)
  have h2 (s : Bool) : Measurable (fun q : SphereSample × Loop => S08.sideArea (q.1.1.1, q.2, s)) :=
    P170.measurable_sideArea.comp (by fun_prop)
  exact (measurableSet_le measurable_const h1).inter ((measurableSet_le h1 measurable_const).inter
    ((measurableSet_lt measurable_const (h2 false)).inter (measurableSet_lt measurable_const (h2 true))))

theorem measurableSet_limSet (hL : Measurable L) (a b δ : ℝ) : MeasurableSet (limSet L a b δ) :=
  (show Measurable (fun z : SphereMarked => (z.1, z.2.1)) by fun_prop) (measurableSet_limEvent hL a b δ)

theorem measurableSet_limWindow (hL : Measurable L) (a b : ℝ) : MeasurableSet (limWindow L a b) := by
  have h1 : Measurable (fun z : SphereMarked => L (z.1.1.1, z.2.1)) := hL.comp (by fun_prop)
  exact (measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)

theorem limSet_subset (L : ST2.State × Loop → ℝ) (a b δ : ℝ) : limSet L a b δ ⊆ limWindow L a b :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem mem_limEvent {y : SphereSample} {η : Loop} {a b δ : ℝ} (hδ : 0 < δ)
    (h : intrinsicLength y.1.1 η = L (y.1.1, η)) :
    (y, η) ∈ limEvent L a b δ ↔ LimitOk y.1.1 a b δ η := by
  have e (s : Bool) : δ < S08.sideArea (y.1.1, η, s) ↔
      ENNReal.ofReal δ < (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain η s) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hδ.le (measure_ne_top _ _)).symm
  change (_ ≤ L (y.1.1, η) ∧ L (y.1.1, η) ≤ b ∧ _ ∧ _) ↔ _
  rw [← h, e, e]
  rfl

/-- The number of marks is the number of qualifying loops. -/
theorem limMark_limSet (hL : Measurable L) {y : SphereSample} {a b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i : Occurrence y.1.2, intrinsicLength y.1.1 (occurrenceLoop i) = L (y.1.1, occurrenceLoop i))
    (hf : (limitLoops y a b δ).Finite) :
    limMark y (limSet L a b δ) = ((limitLoops y a b δ).ncard : ℝ≥0∞) := by
  have hT := measurableSet_limEvent hL a b δ
  have e : {i : Occurrence y.1.2 | occurrenceLoop i ∈ {η | (y, η) ∈ limEvent L a b δ}} =
      limitLoops y a b δ := by
    ext i; exact mem_limEvent hδ (h i)
  change limMark y {z | (z.1, z.2.1) ∈ limEvent L a b δ} = _
  have hm : MeasurableSet {η | (y, η) ∈ limEvent L a b δ} := measurable_prodMk_left hT
  rw [limMark_apply y hT, counting_apply hm (by rw [e]; exact hf), e]

/-- Finitely many qualifying loops: count stability for a constant sequence. -/
theorem limitLoops_finite {y : SphereSample} (hy : GoodSphere y) {a b δ : ℝ} (ha : 0 < a)
    (hab : a < b) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hav : ∀ i : Occurrence y.1.2, Avoids y.1.1 a b δ (occurrenceLoop i)) :
    (limitLoops y a b δ).Finite := by
  have hprob : IsProbabilityMeasure (y.1.1.2 : Measure ST3.Sphere) := inferInstance
  refine (QualifyingCountConvergence_of (fun _ => (y.1.1.2 : Measure ST3.Sphere))
    (y.1.1.2 : Measure ST3.Sphere) (fun _ => y.1.2) y.1.2
    (fun _ => intrinsicLength y.1.1) (intrinsicLength y.1.1) (fun _ => hprob) hprob
    ⟨fun _ => inferInstance, inferInstance, fun f _ _ => tendsto_const_nhds⟩ hy.no_atoms ?_
    (fun _ i => (hy.loops i).1) (fun i => ⟨(hy.loops i).1.1, (hy.loops i).1.2, (hy.loops i).2⟩)
    a b δ ha hab hδ hδ1 hav).1
  intro ε hε
  refine .of_forall fun _ => ⟨⟨univ, univ, Equiv.refl _⟩, ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    fun i => ?_⟩
  · change dLoop (occurrenceLoop i.val) (occurrenceLoop i.val) ≤ ε
    rw [show dLoop (occurrenceLoop i.val) (occurrenceLoop i.val) = 0 from
      dist_self (α := Loop) _]
    exact hε.le
  · exact absurd (mem_univ i) hi
  · exact absurd (mem_univ i) hi
  · simpa using hε

/-- Almost sure facts used for the limiting sphere. -/
structure Facts (L : ST2.State × Loop → ℝ) (a b δ : ℕ → ℝ) (y : SphereSample) : Prop where
  good : GoodSphere y
  loop : Nonempty (Occurrence y.1.2)
  area : ∀ i : Occurrence y.1.2, ∀ s,
    0 < (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) s)
  length : ∀ i : Occurrence y.1.2,
    intrinsicLength y.1.1 (occurrenceLoop i) = L (y.1.1, occurrenceLoop i)
  length_pos : ∀ i : Occurrence y.1.2, 0 < intrinsicLength y.1.1 (occurrenceLoop i)
  avoids : ∀ m, ∀ i : Occurrence y.1.2, Avoids y.1.1 (a m) (b m) (δ m) (occurrenceLoop i)

theorem Facts.finite {a b δ : ℕ → ℝ} {y : SphereSample} (h : Facts L a b δ y)
    (hc : Cutoffs a b δ) (m : ℕ) : (limitLoops y (a m) (b m) (δ m)).Finite :=
  limitLoops_finite h.good (hc.a_pos m) (hc.lt m) (hc.δ_pos m) (hc.δ_lt m) (h.avoids m)

theorem Facts.count {a b δ : ℕ → ℝ} {y : SphereSample} (h : Facts L a b δ y)
    (hc : Cutoffs a b δ) (hL : Measurable L) (m : ℕ) :
    limMark y (limSet L (a m) (b m) (δ m)) = ((limitLoops y (a m) (b m) (δ m)).ncard : ℝ≥0∞) :=
  limMark_limSet hL (hc.δ_pos m) h.length (h.finite hc m)

/-- The windows exhaust all loops. -/
theorem Facts.eventually {a b δ : ℕ → ℝ} {y : SphereSample} (h : Facts L a b δ y)
    (hc : Cutoffs a b δ) (i : Occurrence y.1.2) :
    ∀ᶠ m in atTop, i ∈ limitLoops y (a m) (b m) (δ m) := by
  have hδ : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hc.δ_lim
    rw [ENNReal.ofReal_zero] at h
    exact h
  filter_upwards [hc.a_lim.eventually_lt_const (h.length_pos i),
    hc.b_lim.eventually_ge_atTop (intrinsicLength y.1.1 (occurrenceLoop i)),
    hδ.eventually_lt_const (h.area i false), hδ.eventually_lt_const (h.area i true)] with m h1 h2 h3 h4
  exact ⟨h1.le, h2, h3, h4⟩

theorem facts_ae (h1 : CriticalFK.S02.T1_1) (h2 : CriticalFK.S08.P5_9)
    (h3 : CriticalFK.S09.IntrinsicLengthCorrect) {a b δ : ℕ → ℝ} (hc : Cutoffs a b δ)
    (hL : ∀ᵐ y ∂sphereSamplingLaw, ∀ i : Occurrence y.1.2,
      intrinsicLength y.1.1 (occurrenceLoop i) = L (y.1.1, occurrenceLoop i)) :
    ∀ᵐ y ∂sphereSamplingLaw, Facts L a b δ y := by
  filter_upwards [goodSphere_ae h1 h2, hL, h3.2.2.2, hc.avoids] with y h4 h5 h6 h7
  exact ⟨h4.1, h4.2.1, h4.2.2, h5, h6, h7⟩

#print axioms facts_ae
end CriticalFK.P192
