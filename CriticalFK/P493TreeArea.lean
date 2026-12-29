import CriticalFK.P493OutsideArea
import CriticalFK.P493Exterior
import CriticalFK.P308Terminals

/-! The exact continuum outside-area identity for the strengthened open interface. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

def selectedSize (v : S07.CornerPath) (j : Option ℕ) : ℝ :=
  ∑' n, if j = some n then S07.jumpSize v n else 0

theorem selectedSize_none (v : S07.CornerPath) : selectedSize v none = 0 := by
  simp [selectedSize]

theorem selectedSize_some (v : S07.CornerPath) (j : ℕ) :
    selectedSize v (some j) = S07.jumpSize v j := by
  unfold selectedSize
  rw [tsum_eq_single j]
  · simp
  · intro n hn
    simp [Ne.symm hn]

theorem measurable_selectedSize {X : Type*} [MeasurableSpace X]
    {v : X → S07.CornerPath} {j : X → Option ℕ}
    (hv : Measurable v) (hj : Measurable j) :
    Measurable fun x => selectedSize (v x) (j x) :=
  Measurable.tsum fun n => Measurable.ite (hj (measurableSet_singleton _))
    ((P156.measurable_jumpSize n).comp hv) measurable_const

theorem area_exterior {S : StepData} (h : StepGeometry S)
    (hk : ∀ n, RegularDisk (S.kids n)) {v : S07.CornerPath} (hv : S.path = v)
    (y : ℕ → LoopDisk) (Z : LoopDisk) (j : Option ℕ)
    (hy : ∀ n, j ≠ some n → S.kids n = y n)
    (hZ : ∀ n, j = some n → S.kids n = Z) :
    S.disk.totalArea = outsideArea v y j + selectedSize v j ^ 2 * Z.totalArea := by
  have he : outsideArea S.path S.kids j = outsideArea v y j := by
    unfold outsideArea
    rw [hv, outsideMass_congr hy]
  cases j with
  | none =>
    rw [selectedSize_none, zero_pow (by omega), zero_mul, add_zero, ← he]
    unfold LoopDisk.totalArea outsideArea outsideMass
    simp only [reduceCtorEq, ite_false]
    rw [area_split_jumps h hk]
  | some j =>
    rw [selectedSize_some, ← he, ← hv, ← hZ j rfl]
    exact area_split_outside h hk j

theorem tree_area_geometry {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}
    (hT : IsDiskTree T) :
    ∀ᵐ ω ∂T.law, StepGeometry (T.step ω) ∧ ∀ j, RegularDisk (T.disk (T.shift j ω)) := by
  have hm (j : ℕ) : ∀ᵐ ω ∂T.law, RegularDisk (T.disk (T.shift j ω)) := by
    apply ae_of_ae_map (μ := T.law) (p := fun ω => RegularDisk (T.disk ω))
      (hT.2.2.2.1 j).aemeasurable
    rw [shift_law hT j]
    exact hT.2.2.2.2.2.2.2.mono fun _ h => h.1
  exact hT.2.2.2.2.2.2.2.and (ae_all_iff.mpr hm)

theorem exists_finite_filling (p : ℕ) : ∃ C : FDisk, C.1.1 = p := by
  haveI : IsProbabilityMeasure (S03.criticalDisk p) := P308.criticalDisk_probability p
  haveI : Nonempty (S03.Disk p) := nonempty_of_isProbabilityMeasure (S03.criticalDisk p)
  exact ⟨(⟨p, Classical.choice inferInstance⟩, fun _ _ => 0), rfl⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem open_area_functions {O : OpenStep Ω} {T : TreeSpace Ω} (hT : IsDiskTree T)
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hp : Measurable pick)
    (hpick : ∀ v j, pick v = some j → (S07.jumpEnumeration v j).isSome)
    (hO : O.Valid T d pick k) (hE : OpenExterior O T pick k) :
    ∃ s a : O.Out → ℝ, Measurable s ∧ Measurable a ∧
      (∀ o, 0 ≤ s o ∧ 0 ≤ a o) ∧
      ∀ᵐ z ∂O.law.prod T.law,
        s z.1 = selectedSize (T.path (O.tree z.1 z.2))
          (pick (T.path (O.tree z.1 z.2))) ∧
        (T.disk (O.tree z.1 z.2)).totalArea = a z.1 + s z.1 ^ 2 * (T.disk z.2).totalArea := by
  obtain ⟨-, v, ξ, hv, hξ, he⟩ := hE
  let s := fun o => selectedSize (v o) (pick (v o))
  let a := fun o => outsideArea (v o) (fun j => T.disk (ξ o j)) (pick (v o))
  refine ⟨s, a, measurable_selectedSize hv (hp.comp hv),
    measurable_outsideArea hv (fun j => hT.2.1.comp (hξ j)) (hp.comp hv), ?_, ?_⟩
  · intro o
    refine ⟨tsum_nonneg fun n => ?_, ENNReal.toReal_nonneg⟩
    split_ifs
    · unfold S07.jumpSize
      split <;> positivity
    · exact le_rfl
  · have hg : ∀ᵐ z ∂O.law.prod T.law, StepGeometry (T.step (O.tree z.1 z.2)) ∧
        ∀ j, RegularDisk (T.disk (T.shift j (O.tree z.1 z.2))) := by
      apply ae_of_ae_map (μ := O.law.prod T.law)
        (p := fun ω => StepGeometry (T.step ω) ∧ ∀ j, RegularDisk (T.disk (T.shift j ω)))
        hO.2.2.2.2.1.aemeasurable
      rw [hO.2.2.2.2.2.2.1]
      exact tree_area_geometry hT
    filter_upwards [he, hg, hO.2.2.2.2.2.2.2] with z hz hg hz'
    refine ⟨by dsimp [s]; rw [hz.1], ?_⟩
    choose C hC using fun n => exists_finite_filling (O.per n z.1)
    obtain ⟨L, -, -, -, hL⟩ := hz' C hC
    apply area_exterior hg.1 hg.2 hz.1 (fun j => T.disk (ξ z.1 j)) (T.disk z.2) (pick (v z.1))
    · intro j hj
      exact congrArg T.disk (hz.2 j hj)
    · intro j hj
      have hj' : pick (T.path (O.tree z.1 z.2)) = some j := by rw [hz.1]; exact hj
      have hs := hg.1.2.2.2.2.2.2.2.2.1 j (hpick _ _ hj')
      have hh := hL j hs
      rw [if_pos hj'] at hh
      exact congrArg T.disk hh.1

#print axioms open_area_functions
end CriticalFK.P493
