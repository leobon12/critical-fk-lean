import CriticalFK.P863Count
import CriticalFK.P38BoundaryMeas

/-! P863: the good rational parameter intervals of a loop, and their measurability. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P863
open ST3

local instance : MeasurableSpace ParametrizedLoop := borel _
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩

/-- The arc of the loop over a parameter interval, in the plane. -/
def piece (η : ParametrizedLoop) (a b : ℝ) : Set ℂ :=
  pt ⁻¹' (η '' ((fun t : ℝ => (t : LoopCircle)) '' Icc a b))

/-- The loop in the plane, as a function on the line. -/
def vv (η : ParametrizedLoop) (t : ℝ) : ℂ := value (η (t : LoopCircle))

/-- A good parameter interval: short, off the pole, of area zero, with the count. -/
def OK (η : ParametrizedLoop) (a b : ℚ) : Prop :=
  (a < b ∧ b < a + 1) ∧ MapsTo η ((fun t : ℝ => (t : LoopCircle)) '' Icc (a : ℝ) b) {pole}ᶜ ∧
    volume (piece η a b) = 0 ∧ RC (vv η) a b

/-- The parameters which lie in no good interval. -/
def Bad : Set (ParametrizedLoop × ℝ) :=
  {p | ¬ ∃ a b : ℚ, (a : ℝ) < p.2 ∧ p.2 < b ∧ OK p.1 a b}

theorem isCompact_param (a b : ℝ) : IsCompact ((fun t : ℝ => (t : LoopCircle)) '' Icc a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' 1)

theorem measurable_area (a b : ℝ) :
    Measurable fun η : ParametrizedLoop => volume (piece η a b) := by
  let J := (fun t : ℝ => (t : LoopCircle)) '' Icc a b
  let S : Set (ParametrizedLoop × ℂ) := {p | p.2 ∈ piece p.1 a b}
  have hS : IsClosed S := by
    let E : Set ((ParametrizedLoop × ℂ) × LoopCircle) := {q | q.2 ∈ J ∧ q.1.1 q.2 = pt q.1.2}
    have hE : IsClosed E := ((isCompact_param a b).isClosed.preimage continuous_snd).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd))
        (OnePoint.continuous_coe.comp continuous_fst.snd))
    convert isClosedMap_fst_of_compactSpace _ hE using 1
    ext p
    constructor
    · rintro ⟨s, hs, he⟩
      exact ⟨(p, s), ⟨hs, he⟩, rfl⟩
    · rintro ⟨q, ⟨hs, he⟩, rfl⟩
      exact ⟨q.2, hs, he⟩
  exact measurable_measure_prodMk_left hS.measurableSet

theorem measurable_vv (t : ℝ) : Measurable fun η : ParametrizedLoop => vv η t :=
  Lib.N34_4.OfChordMeas.measurable_value.comp
    (continuous_eval_const (t : LoopCircle)).borel_measurable

theorem measurable_rc (a b : ℚ) : Measurable fun η : ParametrizedLoop => RC (vv η) a b := by
  have h2 : ∀ (D p q : ℚ), Measurable fun η : ParametrizedLoop =>
      (D : ℝ) ≤ dist (vv η p) (vv η q) := fun D p q =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const
      ((measurable_vv p).dist (measurable_vv q)))
  unfold RC
  exact Measurable.exists fun p => Measurable.exists fun C => Measurable.exists fun n₀ =>
    Measurable.and measurable_const (Measurable.forall fun N => Measurable.forall fun u =>
      Measurable.forall fun D => Measurable.imp measurable_const (Measurable.imp measurable_const
        (Measurable.imp measurable_const (Measurable.imp
          (Measurable.forall fun i => h2 D _ _) measurable_const))))

theorem measurableSet_ok (a b : ℚ) : MeasurableSet {η : ParametrizedLoop | OK η a b} := by
  have h1 : IsOpen {η : ParametrizedLoop |
      MapsTo η ((fun t : ℝ => (t : LoopCircle)) '' Icc (a : ℝ) b) {pole}ᶜ} :=
    ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_param a b) isClosed_singleton.isOpen_compl
  exact (MeasurableSet.const _).inter (h1.measurableSet.inter
    ((measurable_area a b (measurableSet_singleton 0)).inter
      (measurableSet_setOfPred.2 (measurable_rc a b))))

theorem measurableSet_bad : MeasurableSet Bad := by
  have he : Bad = (⋃ a : ℚ, ⋃ b : ℚ,
      {η : ParametrizedLoop | OK η a b} ×ˢ Ioo (a : ℝ) b)ᶜ := by
    ext p
    simp only [Bad, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_prod, mem_Ioo]
    exact not_congr (exists_congr fun a => exists_congr fun b => by tauto)
  rw [he]
  exact (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    (measurableSet_ok a b).prod measurableSet_Ioo).compl

theorem isClosed_bad (η : ParametrizedLoop) : IsClosed {t | (η, t) ∈ Bad} := by
  have he : {t | (η, t) ∈ Bad} = (⋃ a : ℚ, ⋃ b : ℚ, ⋃ _ : OK η a b, Ioo (a : ℝ) b)ᶜ := by
    ext t
    simp only [Bad, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_Ioo, exists_prop]
    exact not_congr (exists_congr fun a => exists_congr fun b => by tauto)
  rw [he]
  exact (isOpen_iUnion fun a => isOpen_iUnion fun b => isOpen_iUnion fun _ => isOpen_Ioo).isClosed_compl

end CriticalFK.P863
